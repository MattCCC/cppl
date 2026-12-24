#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

namespace {

// The punctuators of more than one character. Longest match wins, so longer ones
// are listed first.
constexpr auto kPunctuators = std::to_array<std::string_view>(
    {"<<=", ">>=", "->*", "...", "<=>", "::", "->", "++", "--", "<<", ">>", ".*", "<=", ">=", "==", "!=",
     "&&",  "||",  "+=",  "-=",  "*=",  "/=", "%=", "^=", "&=", "|=", "##", "<:", ":>", "<%", "%>"});

// The other spelling of a bracket or a brace, and what it stands for ([lex.digraph]).
constexpr auto kDigraphs =
    std::to_array<std::pair<std::string_view, std::string_view>>({{"<:", "["}, {":>", "]"}, {"<%", "{"}, {"%>", "}"}});

// The characters that stand second in one of them. Most punctuators of a
// program are followed by none, and need not be looked for in the list.
constexpr auto kSecondCharacters = [] {
    std::array<bool, 256> second{};
    for (const std::string_view punctuator : kPunctuators) {
        second.at(static_cast<unsigned char>(punctuator.at(1))) = true;
    }
    return second;
}();

// How long the punctuator is that `text` starts with. A character that begins
// no other token and none of the longer punctuators is one of its own.
std::size_t punctuator_length(std::string_view text) {
    if (text.size() < 2 || !kSecondCharacters.at(static_cast<unsigned char>(text[1]))) {
        return 1;
    }
    // `<::` is `<` before `::`, unless what follows makes it `<:` ([lex.pptoken]).
    if (text.starts_with("<::") && !text.starts_with("<:::") && !text.starts_with("<::>")) {
        return 1;
    }
    for (const std::string_view punctuator : kPunctuators) {
        if (text.starts_with(punctuator)) {
            return punctuator.size();
        }
    }
    return 1;
}

// The punctuator `text` spells: the primary one, where it is a digraph.
std::string_view primary_spelling(std::string_view text) {
    const auto* const digraph =
        std::ranges::find(kDigraphs, text, &std::pair<std::string_view, std::string_view>::first);
    return digraph == kDigraphs.end() ? text : digraph->second;
}

bool is_identifier_start(unsigned char character) {
    return std::isalpha(character) != 0 || character == '_' || character >= 0x80;
}

bool is_identifier_continue(unsigned char character) {
    return std::isalnum(character) != 0 || character == '_' || character >= 0x80;
}

bool is_horizontal_space(char character) {
    return character == ' ' || character == '\t' || character == '\r' || character == '\f' || character == '\v';
}

// SPEC: ERASE-017, ERASE-018. Clang emits a byte string in each
// marker. An octal escape encodes one byte of the original path,
// including each byte of a multibyte character. Do not treat a
// literal backslash followed by digits as another escape.
char marker_byte(std::string_view text, std::size_t& cursor) {
    const char first = text[cursor++];
    if (first != '\\' || cursor == text.size())
        return first;
    const char escaped = text[cursor];
    if (escaped >= '0' && escaped <= '7') {
        unsigned value = 0;
        std::size_t next = cursor;
        while (next < text.size() && next - cursor < 3 && text[next] >= '0' && text[next] <= '7') {
            value = value * 8 + static_cast<unsigned>(text[next] - '0');
            ++next;
        }
        if (value > 255)
            return first;
        cursor = next;
        return static_cast<char>(value);
    }
    // Clang uses named escapes for tabs and newlines. Accept the
    // other simple escapes in a written #line as well. Leave unknown
    // spellings intact, especially an unfinished escape at end of line.
    constexpr std::string_view names = "abfnrtv\\\"'?";
    constexpr std::string_view bytes = "\a\b\f\n\r\t\v\\\"'?";
    const auto position = names.find(escaped);
    if (position == std::string_view::npos)
        return first;
    ++cursor;
    return bytes[position];
}

struct LiteralPrefix {
    std::size_t length = 0;
    bool raw = false;
    bool character = false;
    bool valid = false;
};

// Recognizes a string or character literal, including its encoding prefix, so
// that text inside literals is never mistaken for code.
LiteralPrefix match_literal_prefix(std::string_view text, std::size_t offset) {
    static constexpr std::array<std::string_view, 5> kEncodings = {"u8", "u", "U", "L", ""};

    // No literal starts with another character than these.
    constexpr std::string_view kFirst = "\"'uULR";
    if (!kFirst.contains(text[offset])) {
        return LiteralPrefix{};
    }
    for (std::string_view encoding : kEncodings) {
        if (text.compare(offset, encoding.size(), encoding) != 0) {
            continue;
        }
        std::size_t cursor = offset + encoding.size();
        bool raw = false;
        if (cursor < text.size() && text[cursor] == 'R') {
            raw = true;
            ++cursor;
        }
        if (cursor >= text.size()) {
            continue;
        }
        if (text[cursor] == '"') {
            return LiteralPrefix{cursor + 1 - offset, raw, false, true};
        }
        if (text[cursor] == '\'' && !raw) {
            return LiteralPrefix{cursor + 1 - offset, false, true, true};
        }
    }
    return LiteralPrefix{};
}

class Lexer {
  public:
    Lexer(std::string_view text, std::string_view initial_file) : text_(text) {
        files_.emplace_back(initial_file);
        system_files_.push_back(false);
        include_sites_.emplace_back();
    }

    TokenStream run() {
        while (offset_ < text_.size()) {
            if (at_line_start_ && consume_line_marker()) {
                continue;
            }
            const char character = text_[offset_];

            if (character == '\n') {
                advance_line();
                continue;
            }
            if (is_horizontal_space(character)) {
                ++offset_;
                continue;
            }
            if (consume_comment()) {
                continue;
            }

            at_line_start_ = false;
            lex_token();
        }

        Token end;
        end.kind = TokenKind::EndOfFile;
        end.span = source::ByteSpan{offset_, 0};
        end.file = file_index_;
        end.line = presumed_line_;
        end.column = column();
        tokens_.push_back(end);

        return {text_,
                std::move(tokens_),
                std::move(files_),
                std::move(system_files_),
                std::move(include_sites_),
                std::move(comments_),
                std::move(directives_)};
    }

  private:
    [[nodiscard]] std::uint32_t column() const {
        return static_cast<std::uint32_t>(offset_ - line_start_ + 1);
    }

    void advance_line() {
        ++offset_;
        line_start_ = offset_;
        ++presumed_line_;
        at_line_start_ = true;
    }

    bool consume_comment() {
        if (offset_ + 1 >= text_.size() || text_[offset_] != '/') {
            return false;
        }
        const std::size_t start = offset_;
        if (text_[offset_ + 1] == '/') {
            while (offset_ < text_.size() && text_[offset_] != '\n') {
                ++offset_;
            }
            comments_.push_back(source::ByteSpan{start, offset_ - start});
            return true;
        }
        if (text_[offset_ + 1] == '*') {
            offset_ += 2;
            while (offset_ < text_.size()) {
                if (text_[offset_] == '\n') {
                    advance_line();
                    continue;
                }
                if (text_[offset_] == '*' && offset_ + 1 < text_.size() && text_[offset_ + 1] == '/') {
                    offset_ += 2;
                    break;
                }
                ++offset_;
            }
            comments_.push_back(source::ByteSpan{start, offset_ - start});
            return true;
        }
        return false;
    }

    // Consumes a preprocessor line marker and adopts the position it states.
    // Any other directive line (a surviving #pragma) is skipped whole.
    bool consume_line_marker() {
        std::size_t cursor = offset_;
        while (cursor < text_.size() && is_horizontal_space(text_[cursor])) {
            ++cursor;
        }
        // %: is the alternative spelling of #. The longer %:%: is ##.
        if (text_.substr(cursor).starts_with("%:") && !text_.substr(cursor).starts_with("%:%:")) {
            cursor += 2;
        } else if (cursor < text_.size() && text_[cursor] == '#') {
            ++cursor;
        } else {
            return false;
        }
        while (cursor < text_.size() && is_horizontal_space(text_[cursor])) {
            ++cursor;
        }
        if (text_.compare(cursor, 4, "line") == 0) {
            cursor += 4;
            while (cursor < text_.size() && is_horizontal_space(text_[cursor])) {
                ++cursor;
            }
        }

        std::uint32_t stated_line = 0;
        bool has_line = false;
        while (cursor < text_.size() && std::isdigit(static_cast<unsigned char>(text_[cursor]))) {
            stated_line = stated_line * 10 + static_cast<std::uint32_t>(text_[cursor] - '0');
            has_line = true;
            ++cursor;
        }

        std::string stated_file;
        bool has_file = false;
        while (cursor < text_.size() && is_horizontal_space(text_[cursor])) {
            ++cursor;
        }
        if (cursor < text_.size() && text_[cursor] == '"') {
            ++cursor;
            has_file = true;
            while (cursor < text_.size() && text_[cursor] != '"' && text_[cursor] != '\n') {
                stated_file.push_back(marker_byte(text_, cursor));
            }
            if (cursor < text_.size() && text_[cursor] == '"') {
                ++cursor;
            }
        }

        // The flags after the file name: 1 says the file is being entered from
        // the current line, and 3 that it is a system header.
        bool entering = false;
        bool system = false;
        while (cursor < text_.size() && text_[cursor] != '\n') {
            if (std::isdigit(static_cast<unsigned char>(text_[cursor])) == 0) {
                ++cursor;
                continue;
            }
            std::uint32_t flag = 0;
            while (cursor < text_.size() && std::isdigit(static_cast<unsigned char>(text_[cursor])) != 0) {
                flag = flag * 10 + static_cast<std::uint32_t>(text_[cursor] - '0');
                ++cursor;
            }
            entering = entering || flag == 1;
            system = system || flag == 3;
        }

        // A directive carrying a line number is a position marker; anything
        // else that survived preprocessing (a #pragma) only costs a line. In
        // source not yet preprocessed, as an editor holds it, a directive runs
        // on over each line a backslash splices to the next, as translation
        // phase 2 joins them before any directive is read (a `#define` written
        // over several lines).
        const bool is_marker = has_line;
        const auto continued = [&](std::size_t end) {
            while (end > offset_ && is_horizontal_space(text_[end - 1]))
                --end;
            return end > offset_ && text_[end - 1] == '\\';
        };
        std::uint32_t spliced = 0;
        while (!is_marker && cursor < text_.size() && cursor > offset_ && continued(cursor)) {
            ++cursor;
            ++spliced;
            while (cursor < text_.size() && text_[cursor] != '\n') {
                ++cursor;
            }
        }
        directives_.push_back(Directive{source::ByteSpan{offset_, cursor - offset_}, is_marker});
        offset_ = cursor;
        if (offset_ < text_.size()) {
            ++offset_; // the newline
        }
        line_start_ = offset_;
        at_line_start_ = true;

        if (is_marker) {
            if (has_file) {
                const std::uint32_t entered = intern(stated_file);
                // Entered from the line this marker stands on, which is the
                // line of the `#include` it replaces.
                if (entering && !include_sites_[entered].has_value()) {
                    include_sites_[entered] = IncludeSite{file_index_, presumed_line_};
                }
                file_index_ = entered;
                if (system) {
                    system_files_[file_index_] = true;
                }
            }
            presumed_line_ = stated_line;
        } else {
            presumed_line_ += 1 + spliced;
        }
        return true;
    }

    std::uint32_t intern(const std::string& file) {
        for (std::size_t index = 0; index < files_.size(); ++index) {
            if (files_[index] == file) {
                return static_cast<std::uint32_t>(index);
            }
        }
        files_.push_back(file);
        system_files_.push_back(false);
        include_sites_.emplace_back();
        return static_cast<std::uint32_t>(files_.size() - 1);
    }

    void push(TokenKind kind, std::size_t start, std::uint32_t start_column) {
        Token token;
        token.kind = kind;
        token.span = source::ByteSpan{start, offset_ - start};
        token.text = text_.substr(start, offset_ - start);
        if (kind == TokenKind::Punctuator) {
            token.text = primary_spelling(token.text);
        }
        token.file = file_index_;
        token.line = presumed_line_;
        token.column = start_column;
        tokens_.push_back(token);
    }

    void lex_token() {
        const std::size_t start = offset_;
        const std::uint32_t start_column = column();

        const LiteralPrefix literal = match_literal_prefix(text_, offset_);
        if (literal.valid) {
            consume_literal(literal);
            push(literal.character ? TokenKind::CharLiteral : TokenKind::StringLiteral, start, start_column);
            return;
        }

        const auto character = static_cast<unsigned char>(text_[offset_]);
        if (is_identifier_start(character)) {
            while (offset_ < text_.size() && is_identifier_continue(static_cast<unsigned char>(text_[offset_]))) {
                ++offset_;
            }
            push(TokenKind::Identifier, start, start_column);
            return;
        }

        if (std::isdigit(character) != 0 || (character == '.' && offset_ + 1 < text_.size() &&
                                             std::isdigit(static_cast<unsigned char>(text_[offset_ + 1])) != 0)) {
            consume_number();
            push(TokenKind::Number, start, start_column);
            return;
        }

        offset_ += punctuator_length(text_.substr(offset_));
        push(TokenKind::Punctuator, start, start_column);
    }

    void consume_number() {
        while (offset_ < text_.size()) {
            const char character = text_[offset_];
            if (std::isalnum(static_cast<unsigned char>(character)) != 0 || character == '_' || character == '.' ||
                character == '\'') {
                const bool exponent = character == 'e' || character == 'E' || character == 'p' || character == 'P';
                ++offset_;
                if (exponent && offset_ < text_.size() && (text_[offset_] == '+' || text_[offset_] == '-')) {
                    ++offset_;
                }
                continue;
            }
            break;
        }
    }

    void consume_literal(const LiteralPrefix& literal) {
        offset_ += literal.length;

        if (literal.raw) {
            std::string delimiter;
            while (offset_ < text_.size() && text_[offset_] != '(') {
                delimiter.push_back(text_[offset_]);
                ++offset_;
            }
            if (offset_ < text_.size()) {
                ++offset_; // '('
            }
            const std::string terminator = ")" + delimiter + "\"";
            while (offset_ < text_.size()) {
                if (text_.compare(offset_, terminator.size(), terminator) == 0) {
                    offset_ += terminator.size();
                    return;
                }
                if (text_[offset_] == '\n') {
                    advance_line();
                    continue;
                }
                ++offset_;
            }
            return;
        }

        const char terminator = literal.character ? '\'' : '"';
        while (offset_ < text_.size()) {
            const char character = text_[offset_];
            if (character == '\\' && offset_ + 1 < text_.size()) {
                offset_ += 2;
                continue;
            }
            if (character == terminator) {
                ++offset_;
                return;
            }
            if (character == '\n') {
                return; // an unterminated literal; Clang reports it
            }
            ++offset_;
        }
    }

    std::string_view text_;
    std::vector<Token> tokens_;
    std::vector<std::string> files_;
    std::vector<bool> system_files_;
    std::vector<std::optional<IncludeSite>> include_sites_;
    std::vector<source::ByteSpan> comments_;
    std::vector<Directive> directives_;
    std::size_t offset_ = 0;
    std::size_t line_start_ = 0;
    std::uint32_t presumed_line_ = 1;
    std::uint32_t file_index_ = 0;
    bool at_line_start_ = true;
};

struct WrittenToken {
    std::string text;
    std::uint32_t column = 0;
};

// The tokens of a written file, by the line each was written on.
using WrittenLines = std::map<std::uint32_t, std::vector<WrittenToken>>;

WrittenLines written_lines(std::string_view text, const std::string& file) {
    WrittenLines lines;
    // Named, so it outlives the loop: a range-for over a member of a temporary
    // reads freed memory wherever C++23's lifetime extension is not implemented.
    const TokenStream written = lex(text, file);
    for (const Token& token : written.tokens()) {
        // A `#line` naming another file moves what follows out of this one.
        if (token.kind != TokenKind::EndOfFile && token.file == 0) {
            lines[token.line].push_back({std::string(token.text), token.column});
        }
    }
    return lines;
}

// Where tokens[begin, end), one line of preprocessed output, spell what `words`,
// the same line as written, spells, from the start or from the end, they take
// the written columns.
void adopt_written_columns(std::vector<Token>& tokens, std::size_t begin, std::size_t end,
                           const std::vector<WrittenToken>& words) {
    const std::size_t count = end - begin;
    std::size_t front = 0;
    while (front < count && front < words.size() && tokens[begin + front].text == words[front].text) {
        tokens[begin + front].column = words[front].column;
        ++front;
    }
    std::size_t back = 0;
    while (front + back < count && front + back < words.size() &&
           tokens[end - 1 - back].text == words[words.size() - 1 - back].text) {
        tokens[end - 1 - back].column = words[words.size() - 1 - back].column;
        ++back;
    }
}

} // namespace

std::optional<source::SourceLocation> TokenStream::included_at(std::string_view file) const {
    for (std::size_t index = 0; index < files_.size() && index < include_sites_.size(); ++index) {
        if (files_[index] != file) {
            continue;
        }
        if (const std::optional<IncludeSite>& site = include_sites_[index]; site.has_value()) {
            return source::SourceLocation{files_[site->file], site->line, 1};
        }
    }
    return std::nullopt;
}

source::SourceLocation TokenStream::location_of(const Token& token) const {
    source::SourceLocation location;
    if (token.file < files_.size()) {
        location.file = files_[token.file];
    }
    location.line = token.line;
    location.column = token.column;
    return location;
}

namespace {

// Translation phases 1 and 2 precede tokenization. A domain marker also
// needs the physical offset of each byte in the resulting logical text.
std::string joined_lines(std::string_view text, bool trigraphs, std::vector<std::size_t>* positions) {
    std::string joined;
    for (std::size_t i = 0; i < text.size(); ++i) {
        const auto physical = i;
        char current = text[i];
        if (trigraphs && current == '?' && i + 2 < text.size() && text[i + 1] == '?') {
            constexpr std::string_view kEnd = "=/'()!<>-";
            constexpr std::string_view kDecoded = "#\\^[]|{}~";
            const auto index = kEnd.find(text[i + 2]);
            if (index != std::string_view::npos) {
                current = kDecoded[index];
                i += 2;
            }
        }
        // C++23 permits horizontal whitespace before the newline.
        // Clang also splices these lines in earlier language modes.
        if (current == '\\') {
            auto end = i + 1;
            while (end < text.size() && text[end] != '\r' && is_horizontal_space(text[end]))
                ++end;
            if (end < text.size() && (text[end] == '\r' || text[end] == '\n')) {
                i = end;
                if (text[end] == '\r' && text.substr(end + 1).starts_with('\n'))
                    ++i;
                continue;
            }
        }
        if (positions)
            positions->push_back(physical);
        joined.push_back(current == '\r' ? '\n' : current);
        if (current == '\r' && text.substr(i + 1).starts_with('\n'))
            ++i;
    }
    return joined;
}

} // namespace

std::string directive_body(std::string_view directive) {
    const auto hash = directive.find_first_of("#%");
    if (hash == std::string_view::npos)
        return {};
    const auto start = hash + (directive.substr(hash).starts_with("%:") ? 2 : 1);
    return joined_lines(directive.substr(start), false, nullptr);
}

namespace {

// Whether `text` may hold a domain token, read from its bytes alone. An `@` of
// ordinary C++ stands in a comment or a literal, before no name of a domain,
// and such a text need not be lexed. False only where there is none, with
// trigraphs or without.
bool may_write_domain(std::string_view text) {
    for (auto at = text.find('@'); at != std::string_view::npos; at = text.find('@', at + 1)) {
        auto end = at + 1;
        while (end < text.size() && is_identifier_continue(static_cast<unsigned char>(text[end])))
            ++end;
        const auto name = text.substr(at + 1, end - at - 1);
        if (domain_name(name) || mathematical_binder(name) || mathematical_declaration(name))
            return true;
        // A spliced line may stand before the name, or in the middle of it.
        const auto rest = text.substr(end);
        if (rest.starts_with('\\') || rest.starts_with(R"(??/)"))
            return true;
    }
    return false;
}

} // namespace

std::vector<std::size_t> domain_offsets(std::string_view text, bool trigraphs) {
    std::vector<std::size_t> offsets;
    if (!may_write_domain(text))
        return offsets;
    std::string joined;
    std::vector<std::size_t> positions;
    if (text.contains('\\') || text.contains('\r') || (trigraphs && text.contains("??"))) {
        joined = joined_lines(text, trigraphs, &positions);
        text = joined;
    }
    const auto scan = [&](const TokenStream& stream, std::size_t start, std::string_view directive) {
        const auto& tokens = stream.tokens();
        // A literal header name is one preprocessing token. Only its bytes
        // are exempt: arguments after it (e.g. an embed limit), or a macro
        // that produces a header name, can still consume a domain token.
        std::size_t header_end = 0;
        for (std::size_t i = 1; i < tokens.size(); ++i) {
            const auto& sigil = tokens[i - 1];
            const auto& name = tokens[i];
            if (sigil.span.offset < header_end)
                continue;
            if (!directive.empty() && sigil.is_punctuator("<")) {
                const bool direct =
                    i == 2 && (tokens[0].is_identifier("include") || tokens[0].is_identifier("include_next") ||
                               tokens[0].is_identifier("import") || tokens[0].is_identifier("embed"));
                const bool query =
                    i >= 4 && tokens[i - 2].is_punctuator("(") &&
                    (tokens[i - 3].is_identifier("__has_include") ||
                     tokens[i - 3].is_identifier("__has_include_next") || tokens[i - 3].is_identifier("__has_embed"));
                if (direct || query) {
                    const auto end = directive.find('>', sigil.span.offset);
                    if (end != std::string_view::npos)
                        header_end = end + 1;
                }
            }
            if (sigil.is_punctuator("@") && sigil.span.end() == name.span.offset && name.is(TokenKind::Identifier) &&
                (domain_name(name.text) || mathematical_binder(name.text) || mathematical_declaration(name.text))) {
                const auto offset = start + sigil.span.offset;
                offsets.push_back(positions.empty() ? offset : positions[offset]);
            }
        }
    };
    const auto source = lex(text, {});
    scan(source, 0, {});
    for (const auto& directive : source.directives()) {
        const auto line = text.substr(directive.span.offset, directive.span.length);
        const auto hash = line.find_first_of("#%");
        if (hash == std::string_view::npos || !line.contains('@'))
            continue;
        const auto start = hash + (line[hash] == '%' ? 2 : 1);
        const auto body = lex(line.substr(start), {});
        if (body.tokens().empty())
            continue;
        const auto& kind = body.tokens().front();
        // Conditional directives expand arguments too.
        if (kind.is_identifier("define") || kind.is_identifier("if") || kind.is_identifier("elif") ||
            kind.is_identifier("line") || kind.is_identifier("include") || kind.is_identifier("include_next") ||
            kind.is_identifier("import") || kind.is_identifier("embed") || kind.is_identifier("pragma"))
            scan(body, directive.span.offset + start, line.substr(start));
    }
    std::ranges::sort(offsets);
    return offsets;
}

TokenStream lex(std::string_view text, std::string_view initial_file, Dialect dialect) {
    TokenStream stream = Lexer(text, initial_file).run();
    stream.dialect_ = dialect;
    return stream;
}

void TokenStream::use_written_columns(const WrittenText& written) {
    // Each file is read and lexed once, the first time a line of it is met.
    std::vector<std::optional<WrittenLines>> by_file(files_.size());
    std::vector<bool> read(files_.size(), false);
    const auto lines_of = [&](std::uint32_t file) -> const WrittenLines* {
        if (!read[file]) {
            read[file] = true;
            if (const std::optional<std::string> text = written(files_[file])) {
                by_file[file] = written_lines(*text, files_[file]);
            }
        }
        return by_file[file] ? &*by_file[file] : nullptr;
    };

    std::size_t begin = 0;
    while (begin < tokens_.size()) {
        const std::uint32_t file = tokens_[begin].file;
        const std::uint32_t line = tokens_[begin].line;
        std::size_t end = begin;
        while (end < tokens_.size() && tokens_[end].kind != TokenKind::EndOfFile && tokens_[end].file == file &&
               tokens_[end].line == line) {
            ++end;
        }
        if (end == begin) {
            ++begin;
            continue;
        }
        if (file < files_.size() && !is_system(file)) {
            if (const WrittenLines* lines = lines_of(file)) {
                if (const auto found = lines->find(line); found != lines->end()) {
                    adopt_written_columns(tokens_, begin, end, found->second);
                }
            }
        }
        begin = end;
    }
}

} // namespace cppl::frontend
