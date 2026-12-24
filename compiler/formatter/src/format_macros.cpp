// Declarations a macro leads, `EXPORT_API verified int f(int v) ...`. The
// formatter reads the source as written, before the preprocessor expands any
// macro, so the word before `verified`, `pure` or `unsafe` hides the
// declaration from the recognizer the compiler reads past once that word is
// expanded. Such a declaration is read with its macros blanked, and laid out
// as C++L where the file defines each macro as something CPPL reads past;
// where the formatter cannot see that, it is left exactly as written.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::formatter::detail {

namespace {

using frontend::Token;
using frontend::TokenKind;

// A `verified`, `pure` or `unsafe` the reading as written does not recognize,
// preceded by a macro: the macros and what CPPL reads past among them, back to
// the declaration's first token.
struct Led {
    std::size_t keyword = 0;             // the keyword's first byte
    std::size_t start = 0;               // the declaration's first byte
    std::size_t header = 0;              // its template header's first byte, or `start`
    std::vector<source::ByteSpan> uses;  // each macro use: a name, with its arguments where it has them
    std::vector<std::string_view> names; // the names of the uses without arguments
    bool function_like = false;          // whether a use has arguments
};

bool is_cppl_keyword(const Token& token) {
    return token.is_identifier("verified") || token.is_identifier("pure") || token.is_identifier("unsafe");
}

// The ordinary specifiers the recognizer reads past before a C++L keyword
// (recognizer.cpp, `specifiers_start`). They are C++'s own words, never a
// macro to blank.
bool is_ordinary_specifier(const Token& token) {
    for (const std::string_view word :
         {"static", "inline", "constexpr", "consteval", "virtual", "extern", "explicit"}) {
        if (token.is_identifier(word)) {
            return true;
        }
    }
    return false;
}

// The opening bracket balancing the closing one at `close`, or nothing.
std::optional<std::size_t> opening(const std::vector<Token>& tokens, std::size_t close, std::string_view open_spelling,
                                   std::string_view close_spelling) {
    std::size_t depth = 0;
    for (std::size_t at = close + 1; at > 0; --at) {
        if (tokens[at - 1].is_punctuator(close_spelling)) {
            ++depth;
        } else if (tokens[at - 1].is_punctuator(open_spelling) && --depth == 0) {
            return at - 1;
        }
    }
    return std::nullopt;
}

// The macros before the keyword at `keyword`, walking back over what CPPL
// reads past before one: ordinary specifiers, `extern "C"`, `[[...]]`,
// `__attribute__((...))` and `__declspec(...)`. Any other word is a macro, and
// a word with arguments, `API(default)`, is a function-like macro's use.
// Nothing when no macro stands there.
std::optional<Led> led_by_macro(const std::vector<Token>& tokens, std::size_t keyword) {
    Led led;
    std::size_t at = keyword;
    while (at > 0) {
        const Token& before = tokens[at - 1];
        if (before.kind == TokenKind::Identifier) {
            if (is_cppl_keyword(before)) {
                break;
            }
            if (!is_ordinary_specifier(before)) {
                led.uses.push_back(before.span);
                led.names.push_back(before.text);
            }
            --at;
            continue;
        }
        if (before.kind == TokenKind::StringLiteral && at >= 2 && tokens[at - 2].is_identifier("extern")) {
            at -= 2;
            continue;
        }
        if (before.is_punctuator("]") && at >= 2 && tokens[at - 2].is_punctuator("]")) {
            const std::optional<std::size_t> open = opening(tokens, at - 1, "[", "]");
            if (!open.has_value() || !tokens[*open + 1].is_punctuator("[")) {
                break;
            }
            at = *open;
            continue;
        }
        if (before.is_punctuator(")")) {
            const std::optional<std::size_t> open = opening(tokens, at - 1, "(", ")");
            if (!open.has_value() || *open == 0 || tokens[*open - 1].kind != TokenKind::Identifier ||
                is_cppl_keyword(tokens[*open - 1])) {
                break;
            }
            const Token& name = tokens[*open - 1];
            if (!name.is_identifier("__attribute__") && !name.is_identifier("__declspec")) {
                led.uses.push_back(source::ByteSpan{name.span.offset, before.span.end() - name.span.offset});
                led.function_like = true;
            }
            at = *open - 1;
            continue;
        }
        break;
    }
    if (led.uses.empty()) {
        return std::nullopt;
    }
    led.keyword = tokens[keyword].span.offset;
    led.start = tokens[at].span.offset;
    led.header = led.start;
    if (at > 0 && tokens[at - 1].is_punctuator(">")) {
        if (const std::optional<std::size_t> open = opening(tokens, at - 1, "<", ">");
            open.has_value() && *open > 0 && tokens[*open - 1].is_identifier("template")) {
            led.header = tokens[*open - 1].span.offset;
        }
    }
    return led;
}

// Each keyword offset `syntax` recognizes a declaration at.
std::unordered_set<std::size_t> recognized_keywords(const frontend::Syntax& syntax) {
    std::unordered_set<std::size_t> keywords;
    for (const frontend::VerifiedFunction& function : syntax.verified_functions) {
        keywords.insert(function.keyword.offset);
    }
    for (const frontend::VerifiedFunction& function : syntax.unchecked_clauses) {
        keywords.insert(function.keyword.offset);
    }
    for (const frontend::PureMarker& marker : syntax.pure_markers) {
        keywords.insert(marker.keyword.offset);
    }
    for (const frontend::UnsafeFunction& function : syntax.unsafe_functions) {
        keywords.insert(function.keyword.offset);
    }
    return keywords;
}

// Every keyword a macro leads that `syntax` does not recognize a declaration at.
std::vector<Led> find_led(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    const std::vector<Token>& tokens = stream.tokens();
    const std::unordered_set<std::size_t> recognized = recognized_keywords(syntax);
    std::vector<Led> found;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (!is_cppl_keyword(tokens[index]) || recognized.contains(tokens[index].span.offset) ||
            (index + 1 < tokens.size() && tokens[index + 1].is_punctuator("::"))) {
            continue;
        }
        if (std::optional<Led> led = led_by_macro(tokens, index); led.has_value()) {
            found.push_back(std::move(*led));
        }
    }
    return found;
}

// `text` with every macro use of `led` blanked, its line breaks kept, so every
// other byte keeps its offset.
std::string blanked(std::string_view text, const std::vector<Led>& led) {
    std::string out(text);
    for (const Led& declaration : led) {
        for (const source::ByteSpan use : declaration.uses) {
            for (std::size_t offset = use.offset; offset < use.end(); ++offset) {
                if (out[offset] != '\n' && out[offset] != '\r') {
                    out[offset] = ' ';
                }
            }
        }
    }
    return out;
}

// A reading of the text with macros blanked, and the text it reads.
struct Blanked {
    std::unique_ptr<std::string> text;
    frontend::TokenStream stream;
    frontend::Syntax syntax;
};

Blanked read_blanked(std::string_view text, std::string_view path, const std::vector<Led>& led) {
    auto owned = std::make_unique<std::string>(blanked(text, led));
    frontend::TokenStream stream = frontend::lex(*owned, path);
    diagnostics::Engine engine;
    frontend::Syntax syntax = frontend::recognize(stream, engine, frontend::RecognitionMode::Edit);
    return Blanked{std::move(owned), std::move(stream), std::move(syntax)};
}

// What the file's `#define`s say of each macro name.
class Definitions {
  public:
    Definitions(std::string_view text, const std::vector<frontend::Directive>& directives) {
        for (const frontend::Directive& directive : directives) {
            read(text.substr(directive.span.offset, directive.span.length));
        }
    }

    // Whether every definition the file gives `name` is an object-like macro
    // whose replacement CPPL reads past before a declaration's keyword, as it
    // reads past what precedes `verified` once the macro is expanded. A name
    // the file does not define, as one an included header defines, is not.
    bool read_past(std::string_view name) {
        const std::string key(name);
        if (const auto settled = settled_.find(key); settled != settled_.end()) {
            return settled->second;
        }
        const auto found = definitions_.find(key);
        if (found == definitions_.end() || !open_.insert(key).second) {
            return false; // undefined here, or defined in terms of itself
        }
        const bool result = std::ranges::all_of(found->second, [&](const std::optional<std::string>& replacement) {
            return replacement.has_value() && replacement_read_past(*replacement);
        });
        open_.erase(key);
        settled_.emplace(key, result);
        return result;
    }

  private:
    // Records a `#define`: the replacement of an object-like macro, or nothing
    // for a function-like one.
    void read(std::string_view directive) {
        std::string line;
        for (std::size_t at = 0; at < directive.size(); ++at) {
            if (directive[at] == '\\' && at + 1 < directive.size() &&
                (directive[at + 1] == '\n' || directive[at + 1] == '\r')) {
                line += ' ';
                at += directive[at + 1] == '\r' && at + 2 < directive.size() && directive[at + 2] == '\n' ? 2U : 1U;
                continue;
            }
            line += directive[at];
        }
        std::size_t at = line.find_first_not_of(" \t");
        if (at == std::string::npos || line[at] != '#') {
            return;
        }
        at = line.find_first_not_of(" \t", at + 1);
        constexpr std::string_view kDefine = "define";
        if (at == std::string::npos || line.compare(at, kDefine.size(), kDefine) != 0) {
            return;
        }
        at += kDefine.size();
        const std::size_t name_at = line.find_first_not_of(" \t", at);
        if (name_at == at || name_at == std::string::npos) {
            return;
        }
        std::size_t name_end = name_at;
        while (name_end < line.size() &&
               (std::isalnum(static_cast<unsigned char>(line[name_end])) != 0 || line[name_end] == '_')) {
            ++name_end;
        }
        if (name_end == name_at) {
            return;
        }
        std::vector<std::optional<std::string>>& definitions = definitions_[line.substr(name_at, name_end - name_at)];
        if (name_end < line.size() && line[name_end] == '(') {
            definitions.emplace_back(std::nullopt);
        } else {
            definitions.emplace_back(line.substr(name_end));
        }
    }

    // Whether the recognizer reads past `replacement` to the `verified` after
    // it, with each macro the replacement names that it reads past blanked.
    // Braces are refused: they would open or close a scope the layout's depth
    // does not see.
    bool replacement_read_past(const std::string& replacement) {
        std::string probe = replacement;
        {
            const frontend::TokenStream stream = frontend::lex(replacement, "macro.cpp");
            std::size_t depth = 0;
            for (const Token& token : stream.tokens()) {
                if (token.is_punctuator("{") || token.is_punctuator("}")) {
                    return false;
                }
                if (token.is_punctuator("(") || token.is_punctuator("[")) {
                    ++depth;
                } else if ((token.is_punctuator(")") || token.is_punctuator("]")) && depth > 0) {
                    --depth;
                } else if (depth == 0 && token.kind == TokenKind::Identifier &&
                           definitions_.contains(std::string(token.text))) {
                    if (!read_past(token.text)) {
                        return false;
                    }
                    probe.replace(token.span.offset, token.span.length, token.span.length, ' ');
                }
            }
        }
        const std::size_t keyword = probe.size() + 1;
        probe += "\nverified int f(int v) ensures (result == v);\n";
        const frontend::TokenStream stream = frontend::lex(probe, "macro.cpp");
        diagnostics::Engine engine;
        const frontend::Syntax syntax = frontend::recognize(stream, engine, frontend::RecognitionMode::Edit);
        return std::ranges::any_of(syntax.verified_functions, [keyword](const frontend::VerifiedFunction& function) {
            return function.keyword.offset == keyword;
        });
    }

    std::unordered_map<std::string, std::vector<std::optional<std::string>>> definitions_;
    std::unordered_map<std::string, bool> settled_;
    std::unordered_set<std::string> open_;
};

// The end of the declaration whose keyword is the token at `keyword`: past the
// `}` closing its body, or the `;` ending it.
std::size_t declaration_end(const frontend::TokenStream& stream, const frontend::Syntax& syntax, std::size_t keyword) {
    const std::vector<Token>& tokens = stream.tokens();
    for (const frontend::VerifiedFunction& function : syntax.verified_functions) {
        if (function.keyword.offset == tokens[keyword].span.offset && function.body_end != 0) {
            return function.body_end;
        }
    }
    std::size_t depth = 0;
    for (std::size_t at = keyword; at < tokens.size() && tokens[at].kind != TokenKind::EndOfFile; ++at) {
        const Token& token = tokens[at];
        if (token.is_punctuator("(") || token.is_punctuator("[")) {
            ++depth;
        } else if ((token.is_punctuator(")") || token.is_punctuator("]")) && depth > 0) {
            --depth;
        } else if (depth == 0 && token.is_punctuator(";")) {
            return token.span.end();
        } else if (depth == 0 && token.is_punctuator("{")) {
            std::size_t braces = 0;
            for (std::size_t close = at; close < tokens.size(); ++close) {
                if (tokens[close].is_punctuator("{")) {
                    ++braces;
                } else if (tokens[close].is_punctuator("}") && --braces == 0) {
                    return tokens[close].span.end();
                }
            }
            break;
        }
    }
    return stream.text().size();
}

// The lines `[begin, end)` stand on, where nothing else does: the
// indentation before `begin` and the blanks after `end` up to the line's end.
source::ByteSpan whole_lines(std::string_view text, std::size_t begin, std::size_t end) {
    std::size_t first = begin;
    while (first > 0 && (text[first - 1] == ' ' || text[first - 1] == '\t')) {
        --first;
    }
    if (first > 0 && text[first - 1] != '\n') {
        first = begin;
    }
    return source::ByteSpan{first, end - first};
}

} // namespace

LayoutReading read_for_layout(std::string_view text, std::string_view path) {
    frontend::TokenStream stream = frontend::lex(text, path);
    diagnostics::Engine engine;
    frontend::Syntax syntax = frontend::recognize(stream, engine, frontend::RecognitionMode::Edit);
    std::vector<Led> led = find_led(stream, syntax);

    // Read with every macro blanked, and keep the declarations that reading
    // recognizes; read again without the others' blanks while any goes.
    std::optional<Blanked> reading_blanked;
    while (!led.empty()) {
        reading_blanked.emplace(read_blanked(text, path, led));
        const std::unordered_set<std::size_t> recognized = recognized_keywords(reading_blanked->syntax);
        if (std::erase_if(led, [&](const Led& declaration) { return !recognized.contains(declaration.keyword); }) ==
            0) {
            break;
        }
    }
    if (led.empty() || !reading_blanked.has_value()) {
        return LayoutReading{nullptr, std::move(stream), std::move(syntax), {}, {}};
    }

    Definitions definitions(text, stream.directives());
    LayoutReading reading{std::move(reading_blanked->text),
                          std::move(reading_blanked->stream),
                          std::move(reading_blanked->syntax),
                          {},
                          {}};
    const std::vector<Token>& tokens = reading.stream.tokens();
    for (const Led& declaration : led) {
        const bool seen =
            !declaration.function_like &&
            std::ranges::all_of(declaration.names, [&](std::string_view name) { return definitions.read_past(name); });
        if (seen) {
            reading.declaration_starts.emplace(declaration.keyword, declaration.start);
            continue;
        }
        const auto keyword = std::ranges::lower_bound(tokens, declaration.keyword, {},
                                                      [](const Token& token) { return token.span.offset; });
        const std::size_t end =
            declaration_end(reading.stream, reading.syntax, static_cast<std::size_t>(keyword - tokens.begin()));
        reading.as_written.push_back(whole_lines(text, declaration.header, end));
    }
    return reading;
}

std::size_t declaration_start(const LayoutReading& reading, std::size_t offset) {
    const auto led = reading.declaration_starts.lower_bound(offset);
    return led == reading.declaration_starts.end() ? offset : std::min(offset, led->second);
}

bool touches_as_written(const LayoutReading& reading, source::ByteSpan span) {
    return std::ranges::any_of(reading.as_written, [span](source::ByteSpan kept) {
        return spans_overlap(span, kept) ||
               (span.length == 0 && span.offset >= kept.offset && span.offset < kept.end());
    });
}

} // namespace cppl::formatter::detail
