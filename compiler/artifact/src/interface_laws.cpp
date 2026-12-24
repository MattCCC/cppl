#include "interface_laws.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"
#include "interface_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <expected>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {

// The bytes of evidence one line carries. Escaped, each is at most three, so a
// whole piece is within the bound on a line.
constexpr std::size_t kPieceBytes = std::size_t{16} << 10U;
static_assert((3 * kPieceBytes) + 16 <= kMaxLineBytes);

// SPEC: SCHEMA-100
std::string no_room(std::string_view law) {
    return "there is no room for the law '" + displayed(law) + "': " + law_bounds();
}

// The lines `key <name>` of `names`, each once and in order, or nothing where
// one of them is empty.
std::optional<std::vector<std::string>> name_lines(std::string_view key, const std::vector<std::string>& names) {
    std::vector<std::string> lines;
    lines.reserve(names.size());
    for (const std::string& name : names) {
        if (name.empty()) {
            return std::nullopt;
        }
        lines.push_back(std::string(key) + " " + detail::encode(name) + "\n");
    }
    std::ranges::sort(lines);
    const auto repeated = std::ranges::unique(lines);
    lines.erase(repeated.begin(), repeated.end());
    return lines;
}

// The names of laws that stand after all the laws: the key of their lines, what
// these laws are and how many of them an interface names.
struct NameList {
    std::string_view key;
    std::string_view are;
    std::size_t most;
    std::vector<std::string> Interface::* names;
};
constexpr std::array kNameLists{
    NameList{"omits", "left out", kMaxOmittedLaws, &Interface::omitted},
    NameList{"own", "of a source file", kMaxOwnLaws, &Interface::own},
};

std::string too_many(const NameList& list) {
    return "more than " + std::to_string(list.most) + " laws are " + std::string(list.are);
}

// The names in the lines of `key` that follow, at most `room` of them. `what`
// they are and that there are more is for the refusal.
std::expected<std::vector<std::string>, ParseError> take_names(detail::Parser& parser, std::string_view key,
                                                               std::size_t room, std::string_view what,
                                                               const std::string& more) {
    std::vector<std::string> names;
    std::string_view previous;
    while (true) {
        const auto line = parser.take_if(key, 1);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            return names;
        }
        const detail::Line& named = **line;
        if (names.size() == room) {
            return detail::malformed(more, named);
        }
        if (auto ordered = detail::in_order(previous, named, what); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = named.text;
        auto name = detail::text_field(named, 1);
        if (!name) {
            return std::unexpected(name.error());
        }
        names.push_back(std::move(*name));
    }
}

} // namespace

std::string law_bounds() {
    return "an interface records at most " + std::to_string(kMaxLaws) + " claims of laws, with at most " +
           std::to_string(kMaxLawEvidenceBytes) + " bytes of evidence in all (SPEC.md SCHEMA-100)";
}

bool claim_of(const LawRecord& record, std::string_view name) {
    return record.name == name || std::ranges::contains(record.aliases, name);
}

bool record_laws(std::vector<LawRecord>& laws, const std::vector<NamedLaw>& group) {
    const std::size_t before = laws.size();
    std::size_t held = 0;
    std::size_t names = 0;
    for (const LawRecord& known : laws) {
        held += known.evidence.size();
        names += 1 + known.aliases.size();
    }
    // The records that got another name here, which each has as its last one.
    std::vector<std::size_t> named;
    for (const auto& [law, name] : group) {
        const auto known = std::ranges::find(laws, law->statement, &LawRecord::statement);
        const auto place = static_cast<std::size_t>(std::distance(laws.begin(), known));
        const bool added = known == laws.end();
        const bool another = added ? law->name != name : !claim_of(*known, name);
        held += added ? law->evidence.size() : 0;
        names += (added ? 1U : 0U) + (another ? 1U : 0U);
        if ((added && law->evidence.empty()) || names > kMaxLaws || held > kMaxLawEvidenceBytes) {
            for (const std::size_t record : named) {
                laws[record].aliases.pop_back();
            }
            laws.resize(before);
            return false;
        }
        if (added) {
            laws.push_back({law->statement, law->name, law->evidence});
        }
        if (another) {
            laws[place].aliases.emplace_back(name);
            named.push_back(place);
        }
    }
    return true;
}

namespace detail {

std::expected<std::string, std::string> laws_text(const Interface& recorded) {
    std::vector<std::pair<std::string, const LawRecord*>> laws;
    laws.reserve(recorded.laws.size());
    std::size_t held = 0;
    std::size_t names = 0;
    for (const LawRecord& law : recorded.laws) {
        if (law.name.empty() || law.evidence.empty()) {
            return std::unexpected(std::string("a law has no name or no evidence"));
        }
        held += law.evidence.size();
        names += 1 + law.aliases.size();
        if (names > kMaxLaws || held > kMaxLawEvidenceBytes) {
            return std::unexpected(no_room(law.name));
        }
        laws.emplace_back(law.statement.to_hex(), &law);
    }
    std::ranges::sort(laws);

    std::string text;
    std::string_view previous;
    for (const auto& [statement, law] : laws) {
        if (statement == previous) {
            return std::unexpected("the law '" + law->name + "' is recorded twice");
        }
        previous = statement;
        text += "law " + statement + " " + encode(law->name) + "\n";
        const auto aliases = name_lines("also", law->aliases);
        if (!aliases || std::ranges::contains(law->aliases, law->name)) {
            return std::unexpected("the law '" + law->name + "' has a second name that is empty or its own");
        }
        for (const std::string& line : *aliases) {
            text += line;
        }
        const std::string_view evidence = law->evidence;
        for (std::size_t start = 0; start < evidence.size(); start += kPieceBytes) {
            text += "evidence " + encode(evidence.substr(start, kPieceBytes)) + "\n";
        }
    }

    for (const NameList& list : kNameLists) {
        const auto lines = name_lines(list.key, recorded.*list.names);
        if (!lines) {
            return std::unexpected("a law " + std::string(list.are) + " has no name");
        }
        if (lines->size() > list.most) {
            return std::unexpected(too_many(list));
        }
        for (const std::string& line : *lines) {
            text += line;
        }
    }
    return text;
}

std::expected<void, ParseError> parse_laws(Parser& parser, Interface& recorded) {
    std::string_view previous;
    std::size_t held = 0;
    std::size_t names = 0;
    while (true) {
        auto line = parser.take_if("law", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& opening = **line;
        // Ordered by statement, so no law is recorded twice.
        if (!previous.empty() && !(previous < opening.fields[1])) {
            return malformed("laws are not in canonical order, or one is recorded twice", opening);
        }
        previous = opening.fields[1];
        const auto statement = digest_field(opening, 1);
        if (!statement) {
            return std::unexpected(statement.error());
        }
        auto name = text_field(opening, 2);
        if (!name) {
            return std::unexpected(name.error());
        }
        if (names == kMaxLaws) {
            return malformed(no_room(*name), opening);
        }
        ++names;
        LawRecord law{*statement, std::move(*name), {}};
        auto aliases = take_names(parser, "also", kMaxLaws - names, "the names of a law", no_room(law.name));
        if (!aliases) {
            return std::unexpected(aliases.error());
        }
        if (std::ranges::contains(*aliases, law.name)) {
            return malformed("a law has its own name a second time", opening);
        }
        names += aliases->size();
        law.aliases = std::move(*aliases);
        bool ended = false;
        while (true) {
            const auto piece = parser.take_if("evidence", 1);
            if (!piece) {
                return std::unexpected(piece.error());
            }
            if (!piece->has_value()) {
                break;
            }
            const Line& piece_line = **piece;
            const auto text = text_field(piece_line, 1);
            if (!text) {
                return std::unexpected(text.error());
            }
            if (ended || text->size() > kPieceBytes) {
                return malformed("a law's evidence is not split as an interface splits it", piece_line);
            }
            ended = text->size() < kPieceBytes;
            held += text->size();
            if (held > kMaxLawEvidenceBytes) {
                return malformed(no_room(law.name), piece_line);
            }
            law.evidence += *text;
        }
        if (law.evidence.empty()) {
            return malformed("a law is recorded with no evidence", opening);
        }
        recorded.laws.push_back(std::move(law));
    }

    for (const NameList& list : kNameLists) {
        auto listed = take_names(parser, list.key, list.most, "laws " + std::string(list.are), too_many(list));
        if (!listed) {
            return std::unexpected(listed.error());
        }
        recorded.*list.names = std::move(*listed);
    }
    return {};
}

} // namespace detail

} // namespace cppl::artifact
