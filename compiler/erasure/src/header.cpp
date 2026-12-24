#include "cppl/erasure/header.hpp"

#include "boundaries.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/frontend/unmeasured_loops.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::erasure {

namespace {

using frontend::Token;
using frontend::TokenKind;
using frontend::TokenStream;

constexpr std::size_t kUnmapped = static_cast<std::size_t>(-1);

// The words that begin a C++L construct: a declaration's specifier or clause,
// a Law, a proof, a refinement's predicate, a validation, a claim that a path
// cannot occur and a case split (SPEC.md 3, ERASE-002). Each is also an
// ordinary identifier wherever it begins no construct, so only a reading tells
// which it is (SPEC.md TU-008).
constexpr auto kConstructWords = std::to_array<std::string_view>(
    {"law", "proof", "proves", "trusted", "type", "verified", "pure", "unsafe", "ghost", "expects", "ensures",
     "invariant", "decreases", "where", "validate", "contradiction", "cases", "decompose"});

void refuse(diagnostics::Engine& engine, source::SourceLocation location, std::string message, std::string note) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = diagnostics::Category::UnsupportedSemantics;
    diagnostic.location = std::move(location);
    diagnostic.message = std::move(message);
    if (!note.empty()) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), diagnostic.location});
    }
    engine.report(std::move(diagnostic));
}

bool begins_construct(const Token& token) {
    return token.is(TokenKind::Identifier) && std::ranges::find(kConstructWords, token.text) != kConstructWords.end();
}

// Whether `tokens[index]` is an `@` written against a domain's name.
bool writes_domain(const std::vector<Token>& tokens, std::size_t index) {
    return index + 1 < tokens.size() && tokens[index].is_punctuator("@") &&
           tokens[index + 1].is(TokenKind::Identifier) && tokens[index].span.end() == tokens[index + 1].span.offset &&
           frontend::domain_name(tokens[index + 1].text);
}

// The header as written, line by line, lines counted from 1 as Clang counts
// them: which lines are directives, a directive's continuation lines included,
// and the tokens written on every other line.
class WrittenHeader {
  public:
    WrittenHeader(std::string_view text, std::string_view path)
        : text_(text),
          path_(path),
          stream_(frontend::lex(text, path)) {
        starts_ = {0, 0}; // no line 0
        for (std::size_t offset = 0; offset < text.size(); ++offset) {
            if (text[offset] == '\n') {
                starts_.push_back(offset + 1);
            }
        }
        directive_.assign(starts_.size(), false);
        for (const frontend::Directive& directive : stream_.directives()) {
            std::uint32_t line = line_of(directive.span.offset);
            directive_[line] = true;
            // The lexer already accounted for line splicing, including
            // horizontal whitespace between a backslash and a newline.
            const auto last = line_of(directive.span.end());
            while (line < last)
                directive_[++line] = true;
        }
        const std::vector<Token>& tokens = stream_.tokens();
        for (std::size_t index = 0; index < tokens.size(); ++index) {
            if (tokens[index].is(TokenKind::EndOfFile)) {
                continue;
            }
            const std::uint32_t line = line_of(tokens[index].span.offset);
            if (!directive_[line]) {
                lines_[line].push_back(index);
            }
        }
    }

    [[nodiscard]] std::string_view text() const noexcept {
        return text_;
    }
    [[nodiscard]] const TokenStream& stream() const noexcept {
        return stream_;
    }
    // Every line that is not a directive and writes a token, with its tokens.
    [[nodiscard]] const std::map<std::uint32_t, std::vector<std::size_t>>& lines() const noexcept {
        return lines_;
    }
    [[nodiscard]] const std::vector<std::size_t>* tokens_on(std::uint32_t line) const {
        const auto found = lines_.find(line);
        return found == lines_.end() ? nullptr : &found->second;
    }

    [[nodiscard]] std::uint32_t line_of(std::size_t offset) const {
        const auto after = std::upper_bound(starts_.begin() + 1, starts_.end(), offset);
        return static_cast<std::uint32_t>(after - starts_.begin() - 1);
    }
    [[nodiscard]] bool directive(std::uint32_t line) const {
        return line < directive_.size() && directive_[line];
    }
    [[nodiscard]] std::size_t start(std::uint32_t line) const {
        return starts_[line];
    }
    // Just past the line's newline, or the end of the text.
    [[nodiscard]] std::size_t end(std::uint32_t line) const {
        return line + 1 < starts_.size() ? starts_[line + 1] : text_.size();
    }

    [[nodiscard]] source::SourceLocation location(std::size_t offset) const {
        const std::uint32_t line = line_of(offset);
        return source::SourceLocation{std::string(path_), line, static_cast<std::uint32_t>(offset - starts_[line] + 1)};
    }

  private:
    std::string_view text_;
    std::string_view path_;
    TokenStream stream_;
    std::vector<std::size_t> starts_;
    std::vector<bool> directive_;
    std::map<std::uint32_t, std::vector<std::size_t>> lines_;
};

// One reading of the header: what CPPL recognizes in it, which lines of the
// header it reads, and which written token each token it reads there is.
struct Reading {
    std::string_view mode;
    TokenStream stream;
    frontend::Syntax syntax;
    std::optional<std::uint32_t> header;                     // the header's file, among the stream's
    std::map<std::uint32_t, std::vector<std::size_t>> lines; // each line of the header read, with its tokens
    std::vector<std::size_t> written;                        // per token, the written token, or kUnmapped
};

Reading read(const HeaderReading& given, std::string_view path, diagnostics::Engine& engine) {
    Reading reading{given.mode, frontend::lex(given.preprocessed, path, given.dialect), {}, std::nullopt, {}, {}};
    reading.syntax = frontend::recognize(reading.stream, engine);
    if (!engine.has_errors() && !detail::checked_boundaries(reading.stream, reading.syntax)) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category = diagnostics::Category::Internal;
        diagnostic.location = source::SourceLocation{std::string(path), 1, 1};
        diagnostic.message = "header erasure boundaries disagree with the tokens in this reading";
        engine.report(std::move(diagnostic));
        return reading;
    }
    const std::vector<std::string>& files = reading.stream.files();
    for (std::size_t index = 0; index < files.size(); ++index) {
        if (files[index] == path) {
            reading.header = static_cast<std::uint32_t>(index);
            break;
        }
    }
    const std::vector<Token>& tokens = reading.stream.tokens();
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (reading.header.has_value() && !tokens[index].is(TokenKind::EndOfFile) &&
            tokens[index].file == *reading.header) {
            reading.lines[tokens[index].line].push_back(index);
        }
    }
    return reading;
}

// Where a line the reading reads spells what the written line spells, from
// its start or from its end, each token read there is the written one at the
// same place. A macro's expansion spells neither, and stays unmapped.
void map_written(Reading& reading, const WrittenHeader& written) {
    const std::vector<Token>& tokens = reading.stream.tokens();
    const std::vector<Token>& words = written.stream().tokens();
    reading.written.assign(tokens.size(), kUnmapped);
    for (const auto& [line, read] : reading.lines) {
        const std::vector<std::size_t>* spelled = written.tokens_on(line);
        if (spelled == nullptr) {
            continue;
        }
        std::size_t front = 0;
        while (front < read.size() && front < spelled->size() &&
               tokens[read[front]].text == words[(*spelled)[front]].text) {
            reading.written[read[front]] = (*spelled)[front];
            ++front;
        }
        std::size_t back = 0;
        while (front + back < read.size() && front + back < spelled->size() &&
               tokens[read[read.size() - 1 - back]].text == words[(*spelled)[spelled->size() - 1 - back]].text) {
            reading.written[read[read.size() - 1 - back]] = (*spelled)[spelled->size() - 1 - back];
            ++back;
        }
    }
}

// The tokens of `tokens` that begin inside `span`, as indices [first, last).
std::pair<std::size_t, std::size_t> tokens_within(const std::vector<Token>& tokens, source::ByteSpan span) {
    const auto first =
        std::ranges::lower_bound(tokens, span.offset, {}, [](const Token& token) { return token.span.offset; });
    auto last = first;
    while (last != tokens.end() && !last->is(TokenKind::EndOfFile) && last->span.offset < span.end()) {
        ++last;
    }
    return {static_cast<std::size_t>(first - tokens.begin()), static_cast<std::size_t>(last - tokens.begin())};
}

// The first token of the header's own inside `span`, if any.
std::optional<std::size_t> own_token(const Reading& reading, source::ByteSpan span) {
    const std::vector<Token>& tokens = reading.stream.tokens();
    const auto [first, last] = tokens_within(tokens, span);
    for (std::size_t index = first; index < last; ++index) {
        if (reading.header.has_value() && tokens[index].file == *reading.header) {
            return index;
        }
    }
    return std::nullopt;
}

// Whether `span` holds a token of the header's own, and whether it holds one of
// another file.
std::pair<bool, bool> written_where(const Reading& reading, source::ByteSpan span) {
    const std::vector<Token>& tokens = reading.stream.tokens();
    const auto [first, last] = tokens_within(tokens, span);
    bool here = false;
    bool elsewhere = false;
    for (std::size_t index = first; index < last; ++index) {
        (reading.header.has_value() && tokens[index].file == *reading.header ? here : elsewhere) = true;
    }
    return {here, elsewhere};
}

// Refuses each construct of the header's own whose erasure is not a deletion,
// each contract that belongs to no verified function (SPEC.md TU-009), and
// each verified function whose specifier and clauses the header and another
// file write apart, which no single file's erasure removes whole (SPEC.md
// TU-006).
void refuse_undeletable(const Reading& reading, diagnostics::Engine& engine) {
    for (const frontend::VerifiedFunction& function : reading.syntax.verified_functions) {
        const auto [keyword_here, keyword_elsewhere] = written_where(reading, function.keyword);
        const auto [clauses_here, clauses_elsewhere] = written_where(reading, function.clause_region);
        if ((keyword_here && clauses_elsewhere) || (clauses_here && keyword_elsewhere)) {
            refuse(engine, function.keyword_location,
                   "the verified function '" + function.function_name + "' is written partly in another file",
                   "a shared header is erased only where it writes a construct whole (SPEC.md TU-006)");
        }
    }
    const auto refused = [&](source::ByteSpan span, const std::string& message, const std::string& note) {
        if (const std::optional<std::size_t> token = own_token(reading, span)) {
            refuse(engine, reading.stream.location_of(reading.stream.tokens()[*token]), message, note);
        }
    };
    const std::string lowered = "its erasure lowers it to C++ rather than deleting it, and a shared header is erased "
                                "only by deleting C++L (SPEC.md TU-009)";
    for (const frontend::RefinementType& refinement : reading.syntax.refinement_types) {
        refused(refinement.range.span,
                "the refinement type '" + refinement.name + "' cannot be erased from a shared header", lowered);
    }
    for (const frontend::ValidationExpression& validation : reading.syntax.validations) {
        refused(validation.callee, "a validation cannot be erased from a shared header", lowered);
    }
    for (const frontend::PathCaseSplit& split : reading.syntax.path_splits) {
        refused(split.span, "a case split cannot be erased from a shared header", lowered);
    }
    for (const frontend::VerifiedFunction& layout : reading.syntax.unchecked_clauses) {
        refused(layout.clause_region,
                "the contract of '" + layout.function_name +
                    "', which is not 'verified', cannot be erased from a shared header",
                "CPPL checks no contract of a function that is not verified, so nothing says what its clauses mean; "
                "mark the function 'verified' or remove the clauses (SPEC.md TU-009)");
    }
}

// SPEC: CORRECT-007
// Refuses each verified function whose definition the erased header keeps with a
// loop that is not shown to end: whoever includes it compiles that loop, and a
// C++ or C compiler takes it to end. One the header only declares is compiled
// from the unit that defines it.
void refuse_endless(const Reading& reading, diagnostics::Engine& engine) {
    for (const frontend::UnmeasuredLoop& loop : frontend::unmeasured_loops(reading.stream, reading.syntax)) {
        if (own_token(reading, loop.contract) || own_token(reading, loop.definition) ||
            own_token(reading, loop.keyword)) {
            refuse(engine, loop.location,
                   "every unit that includes the erased header compiles '" + loop.function_name +
                       "' itself, and its compiler lets it return there where this loop does not end (SPEC.md "
                       "CORRECT-007)",
                   "state a 'decreases' from which the loop is shown to end, or define the function in a source "
                   "file, which is compiled without that assumption");
        }
    }
}

// Marks, in `blank`, the bytes of the header that write the proof-only `span`
// of `reading`. A span wholly in another file is that file's to erase: the
// header keeps its `#include`. Refused is a span that the header writes only in
// part, or through a macro's expansion, or around a line the reading does not
// read, since what the header writes there is not what was recognized (SPEC.md
// TU-006).
void mark_construct(const Reading& reading, const WrittenHeader& written, source::ByteSpan span,
                    std::vector<bool>& blank, std::set<std::string>& included, diagnostics::Engine& engine) {
    const std::vector<Token>& tokens = reading.stream.tokens();
    const auto [first, last] = tokens_within(tokens, span);
    std::vector<std::size_t> own;
    bool elsewhere = false;
    if (!reading.header) {
        return;
    }
    const auto& header = *reading.header;
    for (std::size_t index = first; index < last; ++index) {
        if (tokens[index].file == header) {
            own.push_back(index);
        } else {
            elsewhere = true;
        }
    }
    if (own.empty()) {
        if (first < last && !reading.stream.is_system(tokens[first].file)) {
            included.insert(reading.stream.location_of(tokens[first]).file);
        }
        return;
    }
    const source::SourceLocation at = reading.stream.location_of(tokens[own.front()]);
    if (elsewhere) {
        refuse(engine, at, "this C++L construct is written partly in another file",
               "a shared header is erased only where it writes a construct whole (SPEC.md TU-006)");
        return;
    }
    const std::size_t opening = reading.written[own.front()];
    const std::size_t closing = reading.written[own.back()];
    if (opening == kUnmapped || closing == kUnmapped) {
        refuse(engine, at,
               "this C++L construct is spelled by a macro's expansion, and erasing it from the header would change "
               "the macro",
               "erasure never changes a macro; write the construct in the header itself (SPEC.md TU-006)");
        return;
    }
    // SPEC: TU-006. The first and last token can both be written while
    // a macro supplies an inner clause, a proof keyword or a domain.
    // Ordinary values in the expression can still come from configuration.
    for (std::size_t i = 1; i + 1 < own.size(); ++i) {
        const auto token = own[i];
        if (reading.written[token] == kUnmapped && (begins_construct(tokens[token]) || writes_domain(tokens, token))) {
            refuse(engine, reading.stream.location_of(tokens[token]),
                   "this C++L construct is spelled by a macro's expansion at '" + std::string(tokens[token].text) + "'",
                   "write the construct directly in the shared header (SPEC.md TU-006)");
            return;
        }
    }
    const std::vector<Token>& words = written.stream().tokens();
    const std::size_t begin = words[opening].span.offset;
    const std::size_t end = words[closing].span.end();
    if (end <= begin) {
        refuse(engine, at, "this C++L construct is not written in the order " + std::string(reading.mode) + " reads it",
               "a shared header is erased only where it writes a construct as it is read (SPEC.md TU-006)");
        return;
    }
    for (std::uint32_t line = written.line_of(begin); line <= written.line_of(end - 1); ++line) {
        // A directive inside the construct is kept byte for byte (SPEC.md
        // ERASE-017, TU-006).
        if (written.directive(line)) {
            continue;
        }
        if (written.tokens_on(line) != nullptr && !reading.lines.contains(line)) {
            refuse(engine, at,
                   "this C++L construct encloses line " + std::to_string(line) + ", which " +
                       std::string(reading.mode) + " does not read",
                   "a construct is erased from a shared header only where every line it spans is read, so that "
                   "nothing a language mode skips is erased with it (SPEC.md TU-006)");
            return;
        }
        const std::size_t from = std::max(begin, written.start(line));
        const std::size_t to = std::min(end, written.end(line));
        for (std::size_t offset = from; offset < to; ++offset) {
            if (written.text()[offset] != '\n' && written.text()[offset] != '\r') {
                blank[offset] = true;
            }
        }
    }
}

// Refuses each word that begins a C++L construct where no reading tells what
// it is: on a line no reading reads, and in a macro's replacement list, which a
// reading reads only where the macro is expanded (SPEC.md TU-008).
bool refuse_unread(const WrittenHeader& written, const std::set<std::uint32_t>& read_lines,
                   diagnostics::Engine& engine) {
    bool held = true;
    const std::vector<Token>& words = written.stream().tokens();
    for (const auto& [line, indices] : written.lines()) {
        if (read_lines.contains(line)) {
            continue;
        }
        for (const std::size_t index : indices) {
            if (begins_construct(words[index]) || writes_domain(words, index)) {
                refuse(engine, written.location(words[index].span.offset),
                       "line " + std::to_string(line) + " writes '" + std::string(words[index].text) +
                           "', and no language mode reads it in this configuration",
                       "erasure cannot tell whether it is C++L or an ordinary identifier; define the macros that "
                       "select the line, so that a language mode reads it (SPEC.md TU-008)");
                held = false;
                break;
            }
        }
    }
    for (const frontend::Directive& directive : written.stream().directives()) {
        const std::string body_text = frontend::directive_body(written.stream().spelling(directive.span));
        const TokenStream macro = frontend::lex(body_text, "");
        const std::vector<Token>& tokens = macro.tokens();
        if (tokens.empty())
            continue;
        // A macro may supply the line number. No numeric marker need
        // appear in the raw text for this to change source locations.
        if (!directive.line_marker && tokens.front().is_identifier("line")) {
            refuse(engine, written.location(directive.span.offset),
                   "a shared header cannot be erased past a line directive",
                   "line directives can change the locations of header declarations (SPEC.md TU-006)");
            held = false;
            continue;
        }
        if (!tokens.front().is_identifier("define") || tokens.size() < 2 || !tokens[1].is(TokenKind::Identifier))
            continue;
        // The name, and a function-like macro's parameters, are not expanded.
        std::size_t body = 2;
        if (body < tokens.size() && tokens[body].is_punctuator("(") &&
            tokens[1].span.end() == tokens[body].span.offset) {
            while (body < tokens.size() && !tokens[body].is_punctuator(")") && !tokens[body].is(TokenKind::EndOfFile)) {
                ++body;
            }
            ++body;
        }
        for (std::size_t index = body; index < tokens.size(); ++index) {
            if (begins_construct(tokens[index]) || writes_domain(tokens, index)) {
                refuse(engine, written.location(directive.span.offset),
                       "the macro '" + std::string(tokens[1].text) + "' expands to '" +
                           std::string(tokens[index].text) + "'",
                       "erasure never changes a macro, and a native consumer that expands this one would read "
                       "C++L; a header writing C++L only through macros a native build defines empty is used "
                       "unchanged, without erasure (SPEC.md TU-005, TU-006)");
                held = false;
                break;
            }
        }
    }
    return held;
}

// Each diagnostic a reading reports, once however many readings report it,
// naming the mode that read it.
void forward(const diagnostics::Engine& from, std::string_view mode, std::set<std::string>& reported,
             diagnostics::Engine& engine) {
    for (diagnostics::Diagnostic diagnostic : from.diagnostics()) {
        if (!reported.insert(diagnostics::render(diagnostic)).second) {
            continue;
        }
        diagnostic.notes.push_back(diagnostics::Note{"in the header as " + std::string(mode) + " reads it", {}});
        engine.report(std::move(diagnostic));
    }
}

// What a reading reads of a header, its C++L erased: each token outside the
// proof-only spans recognized in it, and each directive that survived
// preprocessing, in order.
struct Read {
    bool directive = false;
    std::string_view text;
    std::string file;
    std::uint32_t line = 0;
    source::SourceLocation location;
};

std::vector<Read> what_is_read(const TokenStream& stream, const frontend::Syntax& syntax) {
    std::vector<bool> erased(stream.tokens().size(), false);
    for (const source::ByteSpan& span : proof_only_spans(syntax)) {
        const auto [first, last] = tokens_within(stream.tokens(), span);
        for (std::size_t index = first; index < last; ++index) {
            erased[index] = true;
        }
    }
    std::vector<Read> read;
    const std::vector<frontend::Directive>& directives = stream.directives();
    std::size_t next_directive = 0;
    const auto directives_before = [&](std::size_t offset) {
        while (next_directive < directives.size() && directives[next_directive].span.offset < offset) {
            if (!directives[next_directive].line_marker) {
                read.push_back(Read{true, stream.spelling(directives[next_directive].span), {}, 0, {}});
            }
            ++next_directive;
        }
    };
    for (std::size_t index = 0; index < stream.tokens().size(); ++index) {
        const Token& token = stream.tokens()[index];
        directives_before(token.span.offset);
        if (erased[index] || token.is(TokenKind::EndOfFile)) {
            continue;
        }
        const source::SourceLocation location = stream.location_of(token);
        read.push_back(Read{false, token.text, location.file, token.line, location});
    }
    directives_before(stream.text().size() + 1);
    return read;
}

} // namespace

bool erased_by_deletion(std::string_view written, std::string_view erased, std::string_view path,
                        diagnostics::Engine& engine) {
    const WrittenHeader header(written, path);
    bool held = erased.size() == written.size();
    std::size_t offset = 0;
    for (; held && offset < written.size(); ++offset) {
        if (erased[offset] != written[offset]) {
            held = erased[offset] == ' ' && written[offset] != '\n' && written[offset] != '\r' &&
                   !header.directive(header.line_of(offset));
        }
    }
    if (!held) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category = diagnostics::Category::Internal;
        diagnostic.message = "erasing the shared header changed more than its C++L";
        if (offset != 0 && offset <= written.size()) {
            diagnostic.location = header.location(offset - 1);
        }
        diagnostic.notes.push_back(diagnostics::Note{
            "an erased header is the header with the bytes of its C++L constructs replaced by spaces, and every "
            "newline and every directive line kept (SPEC.md TU-006)",
            diagnostic.location});
        engine.report(std::move(diagnostic));
    }
    return held;
}

std::optional<std::string> erase_header(std::string_view written, std::string_view path,
                                        std::span<const HeaderReading> readings, diagnostics::Engine& engine) {
    const WrittenHeader header(written, path);
    bool refused = false;
    for (const frontend::Directive& directive : header.stream().directives()) {
        if (directive.line_marker) {
            refuse(engine, header.location(directive.span.offset),
                   "a shared header cannot be erased past a line directive",
                   "erasure finds each construct on the line a reading names it on, which a line directive changes "
                   "(SPEC.md TU-006)");
            refused = true;
        }
    }
    if (refused) {
        return std::nullopt;
    }

    std::vector<bool> blank(written.size(), false);
    std::set<std::uint32_t> read_lines;
    std::set<std::string> reported;
    std::set<std::string> included;
    for (const HeaderReading& given : readings) {
        // What one reading reports, reported once however many report it.
        diagnostics::Engine own;
        Reading reading = read(given, path, own);
        if (!own.has_errors() && reading.header.has_value()) {
            map_written(reading, header);
            for (const auto& [line, tokens] : reading.lines) {
                read_lines.insert(line);
            }
            refuse_undeletable(reading, own);
            refuse_endless(reading, own);
            for (const source::ByteSpan& span : proof_only_spans(reading.syntax)) {
                mark_construct(reading, header, span, blank, included, own);
            }
        }
        forward(own, given.mode, reported, engine);
        refused = refused || own.has_errors();
    }
    // Which lines are read is known only once every reading is.
    if (refused || !refuse_unread(header, read_lines, engine)) {
        return std::nullopt;
    }
    // A header it includes is erased on its own: this one keeps the
    // `#include` as written (SPEC.md TU-006).
    for (const std::string& file : included) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Warning;
        diagnostic.category = diagnostics::Category::UnsupportedSemantics;
        diagnostic.location = source::SourceLocation{std::string(path), 1, 1};
        diagnostic.message = "'" + file + "', which '" + std::string(path) + "' includes, writes C++L";
        diagnostic.notes.push_back(diagnostics::Note{
            "the erased header includes it as the header does, so a native consumer needs its erased form too",
            diagnostic.location});
        engine.report(std::move(diagnostic));
    }

    std::string erased(written);
    for (std::size_t offset = 0; offset < erased.size(); ++offset) {
        if (blank[offset]) {
            erased[offset] = ' ';
        }
    }
    if (!erased_by_deletion(written, erased, path, engine)) {
        return std::nullopt;
    }
    return erased;
}

bool check_erased_reading(std::string_view path, const HeaderReading& original, std::string_view erased,
                          diagnostics::Engine& engine) {
    diagnostics::Engine before_engine;
    const Reading before = read(original, path, before_engine);
    diagnostics::Engine after_engine;
    const Reading after = read(HeaderReading{original.mode, erased, original.dialect}, path, after_engine);
    const std::string mode(original.mode);
    if (before_engine.has_errors() || after_engine.has_errors()) {
        std::set<std::string> reported;
        forward(after_engine, original.mode, reported, engine);
        refuse(engine, source::SourceLocation{std::string(path), 1, 1},
               "the erased header does not read as ordinary " + mode,
               "CPPL reports an error in it where it reports none in the header (SPEC.md TU-007)");
        return false;
    }

    // No construct of the header's own is left (SPEC.md TU-007).
    bool held = true;
    const auto left = [&](source::ByteSpan span) {
        if (const std::optional<std::size_t> token = own_token(after, span); token.has_value() && held) {
            refuse(engine, after.stream.location_of(after.stream.tokens()[*token]),
                   "a C++L construct is left in the erased header as " + mode + " reads it",
                   "an erased header holds no C++L construct (SPEC.md TU-007)");
            held = false;
        }
    };
    for (const source::ByteSpan& span : proof_only_spans(after.syntax)) {
        left(span);
    }
    for (const frontend::RefinementType& refinement : after.syntax.refinement_types) {
        left(refinement.range.span);
    }
    for (const frontend::ValidationExpression& validation : after.syntax.validations) {
        left(validation.callee);
    }
    for (const frontend::PathCaseSplit& split : after.syntax.path_splits) {
        left(split.span);
    }
    for (const frontend::VerifiedFunction& layout : after.syntax.unchecked_clauses) {
        left(layout.clause_region);
    }
    const std::vector<Token>& tokens = after.stream.tokens();
    for (std::size_t index = 0; held && index < tokens.size(); ++index) {
        if (after.header.has_value() && tokens[index].file == *after.header && writes_domain(tokens, index)) {
            refuse(engine, after.stream.location_of(tokens[index]),
                   "a mathematical domain is left in the erased header as " + mode + " reads it",
                   "an erased header holds no C++L construct (SPEC.md TU-007)");
            held = false;
        }
    }
    if (!held) {
        return false;
    }

    // What it reads is what the header reads with its C++L erased, and nothing
    // else (SPEC.md TU-006, TU-007).
    const std::vector<Read> expected = what_is_read(before.stream, before.syntax);
    const std::vector<Read> found = what_is_read(after.stream, after.syntax);
    const std::size_t common = std::min(expected.size(), found.size());
    std::size_t index = 0;
    while (index < common && expected[index].directive == found[index].directive &&
           expected[index].text == found[index].text && expected[index].file == found[index].file &&
           expected[index].line == found[index].line) {
        ++index;
    }
    if (index == expected.size() && index == found.size()) {
        return true;
    }
    const auto described = [](const std::vector<Read>& reads, std::size_t at) {
        return at < reads.size() ? "'" + std::string(reads[at].text) + "'" : std::string("nothing more");
    };
    source::SourceLocation location = index < found.size() ? found[index].location : source::SourceLocation{};
    if (!location.is_valid() && index < expected.size()) {
        location = expected[index].location;
    }
    refuse(engine, location, "the erased header does not read as the header does with its C++L erased",
           "here " + mode + " reads " + described(found, index) + " in the erased header, and " +
               described(expected, index) + " in the header erased as a unit is (SPEC.md TU-006)");
    return false;
}

} // namespace cppl::erasure
