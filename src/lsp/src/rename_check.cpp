#include "cppl/lsp/rename_check.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/lsp/compile_thread.hpp"
#include "cppl/lsp/editor_view.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/rename.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

namespace cppl::lsp {

namespace {

// Where a name starts: its document, line and character.
using Place = std::tuple<std::string, std::uint32_t, std::uint32_t>;

// What each place a unit writes a name at names, in the order Clang met them: a
// place the projection repeats in several declarations names one thing in each.
using Names = std::map<Place, std::vector<std::string>>;

// One unit as Clang read it.
struct Reading {
    std::vector<std::string> errors;
    Names names;
};

std::optional<Reading> read(const RewrittenFile& file, const std::string& text, const std::vector<OpenBuffer>& open,
                            const std::string& driver) {
    EditorView::Options options;
    options.driver = driver;
    options.arguments = file.arguments;
    options.once = true;
    EditorView view;
    if (!view.refresh(OpenBuffer{file.uri, file.path, &text}, open, options)) {
        return std::nullopt;
    }
    Reading reading;
    reading.errors = view.errors();
    for (EditorView::Named& named : view.all_mentions()) {
        const Location& at = named.mention.location;
        reading.names[Place{at.uri, at.range.start.line, at.range.start.character}].push_back(std::move(named.usr));
    }
    return reading;
}

// Where each place of a rewritten file moves to: past every edit before it on
// its line. A name is written on one line, so no edit moves another line.
class Moves {
  public:
    Moves(const std::vector<RewrittenFile>& files, std::string_view name) {
        for (const RewrittenFile& file : files) {
            for (const TextEdit& edit : file.edits) {
                const std::int64_t before = static_cast<std::int64_t>(edit.range.end.character) -
                                            static_cast<std::int64_t>(edit.range.start.character);
                // An identifier a rename writes is ASCII (refuse_identifier).
                edits_[{file.uri, edit.range.start.line}].emplace_back(edit.range.start.character,
                                                                       static_cast<std::int64_t>(name.size()) - before);
            }
        }
    }

    [[nodiscard]] Place moved(const Place& place) const {
        const auto& [uri, line, character] = place;
        const auto on_line = edits_.find({uri, line});
        if (on_line == edits_.end()) {
            return place;
        }
        std::int64_t after = character;
        for (const auto& [start, longer] : on_line->second) {
            if (start < character) {
                after += longer;
            }
        }
        return Place{uri, line, static_cast<std::uint32_t>(std::max<std::int64_t>(after, 0))};
    }

  private:
    std::map<std::pair<std::string, std::uint32_t>, std::vector<std::pair<std::uint32_t, std::int64_t>>> edits_;
};

std::string written_at(const Place& place) {
    const auto& [uri, line, character] = place;
    return uri + ":" + std::to_string(line + 1) + ":" + std::to_string(character + 1);
}

// The first place whose name would mean something else, or nothing when none
// would: the places must be the same, and the things they name must pair off.
std::optional<Place> changed(const Names& before, const Names& after, const Moves& moves) {
    std::map<std::string, std::string> becomes;
    std::map<std::string, std::string> was;
    std::set<Place> met;
    for (const auto& [place, things] : before) {
        const Place moved = moves.moved(place);
        met.insert(moved);
        const auto found = after.find(moved);
        if (found == after.end() || found->second.size() != things.size()) {
            return place;
        }
        for (std::size_t each = 0; each < things.size(); ++each) {
            const std::string& old_thing = things[each];
            const std::string& new_thing = found->second[each];
            if (becomes.try_emplace(old_thing, new_thing).first->second != new_thing ||
                was.try_emplace(new_thing, old_thing).first->second != old_thing) {
                return place;
            }
        }
    }
    for (const auto& [place, things] : after) {
        if (!met.contains(place)) {
            return place;
        }
    }
    return std::nullopt;
}

std::optional<std::string> file_changes(const RewrittenFile& file, const std::string& rewritten,
                                        const std::vector<OpenBuffer>& open_before,
                                        const std::vector<OpenBuffer>& open_after, const std::string& driver,
                                        const Moves& moves, std::string_view name) {
    const std::string renaming = "renaming to '" + std::string(name) + "' ";
    const std::optional<Reading> before = read(file, file.text, open_before, driver);
    const std::optional<Reading> after = before.has_value() ? read(file, rewritten, open_after, driver) : std::nullopt;
    if (!after.has_value()) {
        return renaming + "could not be checked: Clang could not parse " + file.path;
    }
    if (after->errors.size() > before->errors.size()) {
        const auto fresh = std::ranges::find_if(after->errors, [&](const std::string& error) {
            return std::ranges::find(before->errors, error) == before->errors.end();
        });
        return renaming + "would break " + file.path + ": " +
               (fresh != after->errors.end() ? *fresh : after->errors.back());
    }
    if (const std::optional<Place> place = changed(before->names, after->names, moves)) {
        return renaming + "would change what is named at " + written_at(*place);
    }
    return std::nullopt;
}

// A name a proof statement writes: one it binds or the evidence it uses.
struct ProofName {
    std::string_view name;
    std::size_t offset = 0;
};

void collect(const std::vector<frontend::ProofStatement>& statements, std::vector<ProofName>& names) {
    for (const frontend::ProofStatement& statement : statements) {
        if (!statement.reference.empty() && statement.reference_span.length != 0) {
            names.push_back(ProofName{statement.reference, statement.reference_span.offset});
        }
        if (!statement.evidence.empty() && statement.evidence_span.length != 0) {
            names.push_back(ProofName{statement.evidence, statement.evidence_span.offset});
        }
        for (const frontend::ProofArm& arm : statement.arms) {
            collect(arm.statements, names);
        }
        collect(statement.body, names);
    }
}

// Whether `names` holds one the rename rewrites beside another that already is
// `name`.
bool mixed(const std::vector<ProofName>& names, const std::set<std::size_t>& rewritten, std::string_view name) {
    const auto renamed = [&](const ProofName& each) {
        return rewritten.contains(each.offset);
    };
    return std::ranges::any_of(names, renamed) &&
           std::ranges::any_of(names, [&](const ProofName& each) { return each.name == name && !renamed(each); });
}

} // namespace

std::optional<std::string> changes_names(const std::vector<RewrittenFile>& files, const std::vector<OpenBuffer>& open,
                                         const std::string& driver, std::string_view name) {
    std::vector<std::string> rewritten;
    rewritten.reserve(files.size());
    for (const RewrittenFile& file : files) {
        rewritten.push_back(apply_edits(file.text, file.edits));
    }
    // Each unit reads every rewritten file as it would be, open or not, and
    // every other open buffer as the editor holds it.
    std::vector<OpenBuffer> open_before;
    std::vector<OpenBuffer> open_after;
    for (std::size_t index = 0; index < files.size(); ++index) {
        open_before.push_back(OpenBuffer{files[index].uri, files[index].path, &files[index].text});
        open_after.push_back(OpenBuffer{files[index].uri, files[index].path, &rewritten[index]});
    }
    for (const OpenBuffer& buffer : open) {
        if (std::ranges::none_of(files, [&](const RewrittenFile& file) { return file.uri == buffer.uri; })) {
            open_before.push_back(buffer);
            open_after.push_back(buffer);
        }
    }

    // Several at once, as the workspace index reads them, each with units of
    // its own. The answer is the first file's that has one, whichever is read
    // first.
    const Moves moves(files, name);
    std::vector<std::optional<std::string>> found(files.size());
    std::atomic<std::size_t> next = 0;
    const auto work = [&] {
        for (std::size_t at = next++; at < files.size(); at = next++) {
            found[at] = file_changes(files[at], rewritten[at], open_before, open_after, driver, moves, name);
        }
    };
    const std::size_t readers = std::max<std::size_t>(1, std::thread::hardware_concurrency() / 2);
    const std::size_t helpers = std::max<std::size_t>(1, std::min(readers, files.size())) - 1;
    std::vector<CompileThread> workers;
    workers.reserve(helpers);
    for (std::size_t helper = 0; helper < helpers; ++helper) {
        workers.emplace_back(work);
    }
    work();
    for (CompileThread& worker : workers) {
        worker.join();
    }
    for (std::optional<std::string>& why : found) {
        if (why.has_value()) {
            return std::move(why);
        }
    }
    return std::nullopt;
}

std::optional<std::string> mixes_proof_names(const std::string& path, const std::string& text,
                                             const std::vector<TextEdit>& edits, std::string_view name) {
    const frontend::TokenStream stream = frontend::lex(text, path);
    diagnostics::Engine engine;
    const frontend::Syntax syntax = frontend::recognize(stream, engine, frontend::RecognitionMode::Edit);
    const PositionMapper mapper(text);
    std::set<std::size_t> rewritten;
    for (const TextEdit& edit : edits) {
        rewritten.insert(mapper.position_to_byte_offset(edit.range.start));
    }

    std::vector<ProofName> declared;
    declared.reserve(syntax.laws.size());
    for (const frontend::LawDeclaration& law : syntax.laws) {
        declared.push_back(ProofName{law.name, law.name_span.offset});
    }
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        if (!proof.inline_law.has_value()) {
            declared.push_back(ProofName{proof.name, proof.name_span.offset});
        }
    }
    if (mixed(declared, rewritten, name)) {
        return "'" + std::string(name) + "' is already a Law or a proof in " + path;
    }
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        std::vector<ProofName> names;
        collect(proof.statements, names);
        if (mixed(names, rewritten, name)) {
            return "'" + std::string(name) + "' is already a name the proof '" + proof.name + "' uses in " + path;
        }
    }
    return std::nullopt;
}

} // namespace cppl::lsp
