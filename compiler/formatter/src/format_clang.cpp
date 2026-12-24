// Ordinary C++ and the expressions inside C++L syntax, formatted by
// clang-format, whose replacements are read back here.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/formatter/canonical_style.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/frontend/type_arguments.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <ios>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#ifndef CPPL_DEFAULT_CLANG_FORMAT
#define CPPL_DEFAULT_CLANG_FORMAT "clang-format"
#endif

namespace cppl::formatter {

namespace {

void report(std::vector<diagnostics::Diagnostic>& out, diagnostics::Severity severity, diagnostics::Category category,
            std::string message) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = severity;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    out.push_back(std::move(diagnostic));
}

std::optional<std::string> read_file(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::nullopt;
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

// What clang-format is kept from, whatever a configuration asks of it: with
// these options it writes, drops, reorders or parts tokens, or rewrites
// comments, and layout changes white space alone (GRAMMAR.md 49). A comment
// still moves with the code beside it.
constexpr std::string_view kTokensAsWritten =
    "BreakStringLiterals: false, EnumTrailingComma: Leave, FixNamespaceComments: false, InsertBraces: false, "
    "IntegerLiteralSeparator: {Binary: 0, Decimal: 0, Hex: 0}, "
    "NumericLiteralCase: {ExponentLetter: Leave, HexDigit: Leave, Prefix: Leave, Suffix: Leave}, "
    "QualifierAlignment: Leave, ReflowComments: IndentOnly, RemoveBracesLLVM: false, RemoveParentheses: Leave, "
    "RemoveSemicolon: false, SortIncludes: Never, SortUsingDeclarations: Never, "
    "SpacesInLineCommentPrefix: {Minimum: 0, Maximum: -1}";

// The text clang-format is given ends its lines in LF, whatever the document
// does (`LineEndings`), and so does what it writes.
constexpr std::string_view kLineEndsAsGiven = "LineEnding: LF";

// What predicates are laid out with besides: pointer and reference punctuation
// spaced on both sides. A predicate is an expression, so its `*`, `&` and `&&`
// are operators. clang-format reads the parentheses of a clause on a
// declaration's line as a parameter list, and the left operand of an assignment
// (which is what a connective is handed to it as, see `ConnectiveScratch`) as a
// declaration, and lays those operators out as declarators (`x* y`,
// `a < b&& b < c`); spaced on both sides they read as the operators they are.
constexpr std::string_view kOperatorsSpaced = "PointerAlignment: Middle, ReferenceAlignment: Middle";

// The style of the file `style_config` as the clang-format `tool` reads it for
// the scratch copy `source`. A configuration may take settings from one in a
// directory above its own, which are none of the scratch directory's: they stand
// in this one. Nothing when clang-format cannot read it.
std::optional<std::string> style_of(const std::string& style_config, const std::string& tool,
                                    const std::filesystem::path& source) {
    const std::filesystem::path style = source.parent_path() / "style.yaml";
    const driver::ProcessResult result =
        driver::run_capturing_stdout(tool, {"-style=file:" + style_config, "--dump-config", source.string()}, style);
    return result.started && result.exit_code == 0 ? read_file(style) : std::nullopt;
}

// The `-style` argument the clang-format `tool` is run with on the scratch copy
// `source`: the file a request names, or the canonical C++L style, which is
// built into the formatter so that an installed `cppl-format` or `cppl-lsp`
// formats the same way as the build tree does, with no file of the source tree
// to find (`.clang-format`, embedded by compiler/formatter/CMakeLists.txt). It
// is written as the `.clang-format` beside the copy, and `settings` stand over
// its own. Nothing, which is reported for `stem`, when that cannot be done.
std::optional<std::string> style_argument(const std::string& style_config, const std::string& tool,
                                          const std::filesystem::path& source,
                                          std::initializer_list<std::string_view> settings, const std::string& stem,
                                          std::vector<diagnostics::Diagnostic>& out) {
    std::optional<std::string> style = std::string{kCanonicalStyle};
    if (!style_config.empty()) {
        style = style_of(style_config, tool, source);
    }
    if (!style.has_value()) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not read the style '" + style_config + "' for '" + stem + "'");
        return std::nullopt;
    }
    if (!driver::write_scratch_file(source.parent_path() / ".clang-format", *style)) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not write the style for '" + stem + "'");
        return std::nullopt;
    }
    std::string argument = "-style={BasedOnStyle: InheritParentConfig";
    for (const std::string_view setting : settings) {
        argument += ", ";
        argument += setting;
    }
    return argument + "}";
}

// Decodes the handful of XML entities clang-format's own writer emits
// (`clang::tooling::Replacements`' XML output escapes '&', '<', '>' as named
// entities and every other special byte, notably newlines, as a numeric
// character reference `&#N;`). This is not a general XML parser: it only
// has to round-trip exactly what that one writer produces.
std::string decode_xml_text(std::string_view text) {
    std::string out;
    out.reserve(text.size());
    for (std::size_t i = 0; i < text.size(); ++i) {
        if (text[i] != '&') {
            out += text[i];
            continue;
        }
        const std::size_t semicolon = text.find(';', i);
        if (semicolon == std::string_view::npos) {
            out += text[i];
            continue;
        }
        const std::string_view entity = text.substr(i + 1, semicolon - i - 1);
        if (entity == "amp") {
            out += '&';
        } else if (entity == "lt") {
            out += '<';
        } else if (entity == "gt") {
            out += '>';
        } else if (entity == "quot") {
            out += '"';
        } else if (entity == "apos") {
            out += '\'';
        } else if (!entity.empty() && entity.front() == '#') {
            const bool hex = entity.size() > 1 && (entity[1] == 'x' || entity[1] == 'X');
            const std::string_view digits = entity.substr(hex ? 2 : 1);
            unsigned int code_point = 0;
            const auto parsed =
                std::from_chars(digits.data(), digits.data() + digits.size(), code_point, hex ? 16 : 10);
            if (parsed.ec == std::errc{} && code_point < 0x80) {
                out += static_cast<char>(code_point);
            }
        } else {
            out += text.substr(i, semicolon - i + 1); // unrecognized: keep verbatim
            i = semicolon;
            continue;
        }
        i = semicolon;
    }
    return out;
}

// Whether C++98 reads `before` and `after` joined as another token: the `>`s that
// close two lists of template arguments, `> >`, are a shift there, and the `<:`
// of `< ::` is a digraph. Later standards read them alike, as clang-format does,
// which joins them; nothing in a unit says which standard it is compiled in.
bool joined_otherwise(std::string_view before, std::string_view after) {
    return (before.ends_with('>') && after.starts_with('>')) || (before.ends_with('<') && after.starts_with("::"));
}

// The tokens of `text`, those of its directives among them, in order.
std::vector<source::ByteSpan> token_spans(std::string_view text) {
    const frontend::TokenStream stream = frontend::lex(text, "");
    std::vector<source::ByteSpan> spans;
    for (const frontend::Token& token : stream.tokens()) {
        spans.push_back(token.span);
    }
    for (const frontend::Directive& directive : stream.directives()) {
        const std::string_view line = stream.spelling(directive.span);
        const std::size_t hash = line.find_first_of("#%");
        const std::size_t begin = hash == std::string_view::npos ? 0 : hash + (line[hash] == '%' ? 2 : 1);
        const frontend::TokenStream body = frontend::lex(line.substr(std::min(begin, line.size())), "");
        for (const frontend::Token& token : body.tokens()) {
            spans.push_back({directive.span.offset + begin + token.span.offset, token.span.length});
        }
    }
    // A backslash that continues a line is white space, not a token.
    std::erase_if(spans, [&](const source::ByteSpan& span) { return text.substr(span.offset, span.length) == "\\"; });
    std::ranges::sort(spans, {}, &source::ByteSpan::offset);
    return spans;
}

// `text` without its white space, of which the backslash is part that continues
// a line.
std::string without_white_space(std::string_view text) {
    std::string kept;
    for (std::size_t at = 0; at < text.size(); ++at) {
        const std::size_t next = text[at] == '\\' ? text.find_first_not_of(" \t", at + 1) : std::string_view::npos;
        const bool continues = next != std::string_view::npos && text[next] == '\n';
        if (!continues && !std::string_view(" \t\r\n\v\f").contains(text[at])) {
            kept += text[at];
        }
    }
    return kept;
}

// Whether `edit` changes white space of `text` alone (GRAMMAR.md 49): it touches
// none of its `tokens`, a raw string's own white space being part of one, and
// writes again what it takes of a comment. An option may ask for more that
// `kTokensAsWritten` cannot take back, as `RawStringFormats` and the order of an
// Objective-C property's attributes, lists that settings only add to.
bool changes_white_space_alone(std::string_view text, const std::vector<source::ByteSpan>& tokens,
                               const FormatEdit& edit) {
    const auto token = std::ranges::upper_bound(tokens, edit.span.offset, {}, &source::ByteSpan::end);
    return (token == tokens.end() || token->offset >= edit.span.end()) &&
           without_white_space(text.substr(edit.span.offset, edit.span.length)) ==
               without_white_space(edit.replacement);
}

// Parses exactly the shape `clang-format --output-replacements-xml` writes:
// a flat sequence of `<replacement offset='N' length='N'>text</replacement>`
// elements. Offsets/lengths are always plain decimal attributes in that
// output, so this never needs general XML attribute parsing either. Two tokens
// of `text`, which clang-format was given, that it would join and C++98 would
// read otherwise keep one space between them. What changes more than white space
// is left out.
std::vector<FormatEdit> parse_replacements_xml(std::string_view xml, std::string_view text) {
    const std::vector<source::ByteSpan> tokens = token_spans(text);
    std::vector<FormatEdit> edits;
    std::size_t cursor = 0;
    while (true) {
        const std::size_t tag = xml.find("<replacement ", cursor);
        if (tag == std::string_view::npos) {
            break;
        }
        const std::size_t tag_close = xml.find('>', tag);
        if (tag_close == std::string_view::npos) {
            break;
        }
        const std::string_view attributes = xml.substr(tag, tag_close - tag);

        auto attribute_value = [&](std::string_view name) -> std::optional<std::size_t> {
            const std::string needle = std::string(name) + "='";
            const std::size_t start = attributes.find(needle);
            if (start == std::string_view::npos) {
                return std::nullopt;
            }
            const std::size_t value_start = start + needle.size();
            const std::size_t value_end = attributes.find('\'', value_start);
            if (value_end == std::string_view::npos) {
                return std::nullopt;
            }
            std::size_t value = 0;
            const auto parsed = std::from_chars(attributes.data() + value_start, attributes.data() + value_end, value);
            return parsed.ec == std::errc{} ? std::optional<std::size_t>(value) : std::nullopt;
        };

        const std::optional<std::size_t> offset = attribute_value("offset");
        const std::optional<std::size_t> length = attribute_value("length");
        const std::size_t end_tag = xml.find("</replacement>", tag_close);
        if (!offset.has_value() || !length.has_value() || end_tag == std::string_view::npos) {
            break;
        }
        const std::string_view raw_text = xml.substr(tag_close + 1, end_tag - tag_close - 1);
        cursor = end_tag + std::string_view("</replacement>").size();
        FormatEdit edit{source::ByteSpan{*offset, *length}, decode_xml_text(raw_text)};
        if (edit.span.offset > text.size() || edit.span.length > text.size() - edit.span.offset) {
            continue;
        }
        const std::string_view given = text.substr(edit.span.offset, edit.span.length);
        if (edit.replacement.empty() &&
            joined_otherwise(text.substr(0, edit.span.offset), text.substr(edit.span.end()))) {
            edit.replacement = ' ';
        }
        if (edit.replacement != given && changes_white_space_alone(text, tokens, edit)) {
            edits.push_back(std::move(edit));
        }
    }
    return edits;
}

// The scratch text clang-format lays out C++L text in. clang-format reads
// `==>` and `<==>` as the C++ tokens `==` `>` and `<=` `=` `>`, which neither
// binds as the connective does nor stays whole: the `>` may even close a
// template argument list it thinks it has found (`i<size(w) == > ...`). Each
// connective is handed to it as one C++ operator, `stand_in`, and mapped back.
// A predicate gets `<<=`: like both connectives it binds more loosely than
// `||`, and like `==>` it associates to the right (GRAMMAR.md 33), so breaks
// and continuation indents follow their precedence. Ordinary text gets `||`,
// which binds more loosely than `&&` as they do: an assignment there would make
// clang-format read its left operand as a declaration, outside the style
// predicates are laid out in (`predicate_style_argument`). `stand_ins_`
// records where each one is, so that offsets map between the two texts.
class ConnectiveScratch {
  public:
    ConnectiveScratch(std::string_view text, const std::vector<source::ByteSpan>& spans, std::string_view stand_in)
        : width_(stand_in.size()) {
        std::vector<std::pair<std::size_t, std::size_t>> found; // original offset, length
        for (source::ByteSpan span : spans) {
            for (std::size_t at = span.offset; at < span.end() && at < text.size(); ++at) {
                const bool after_operator = at >= 8 && text.substr(at - 8, 8) == "operator";
                if (text.substr(at, 4) == "<==>" && at + 4 <= span.end()) {
                    found.emplace_back(at, 4);
                    at += 3;
                } else if (text.substr(at, 3) == "==>" && at + 3 <= span.end() && !after_operator) {
                    found.emplace_back(at, 3);
                    at += 2;
                }
            }
        }
        std::ranges::sort(found);
        std::size_t cursor = 0;
        for (const auto& [offset, length] : found) {
            if (offset < cursor)
                continue;
            text_.append(text.substr(cursor, offset - cursor));
            stand_ins_.push_back({offset, length, text_.size()});
            text_ += stand_in;
            cursor = offset + length;
        }
        text_.append(text.substr(cursor));
    }

    const std::string& text() const {
        return text_;
    }

    // Whether a scratch range touches a stand-in's own bytes: such an edit
    // would rewrite the connective, so it is never applied.
    bool touches_connective(std::size_t begin, std::size_t end) const {
        return std::ranges::any_of(stand_ins_, [&](const StandIn& stand_in) {
            return begin < stand_in.scratch + width_ && stand_in.scratch < end;
        });
    }

    std::size_t to_scratch(std::size_t original) const {
        std::size_t scratch = original;
        for (const StandIn& stand_in : stand_ins_) {
            if (stand_in.original + stand_in.length <= original)
                scratch = scratch + width_ - stand_in.length;
        }
        return scratch;
    }

    // The original offset of a scratch offset, or nothing inside a stand-in,
    // where no original offset corresponds.
    std::optional<std::size_t> to_original(std::size_t scratch) const {
        std::size_t original = scratch;
        for (const StandIn& stand_in : stand_ins_) {
            if (stand_in.scratch < scratch && scratch < stand_in.scratch + width_)
                return std::nullopt;
            if (stand_in.scratch + width_ <= scratch)
                original = original + stand_in.length - width_;
        }
        return original;
    }

  private:
    struct StandIn {
        std::size_t original;
        std::size_t length; // of the connective
        std::size_t scratch;
    };
    std::size_t width_;
    std::string text_;
    std::vector<StandIn> stand_ins_;
};

// `text` as clang-format is given it. Each span of `excluded` is blank, its
// line breaks kept: a clause left in place would look like a C++ call it may
// join to the line before. A statement of C++L would leave a gap no C++ body
// has, `if (b)` without a body, and what follows it would be laid out as part
// of the statement before it. So a C++ statement stands for it: a loop for one
// that holds a block, from its keyword to its '}', for an assumption a name
// whose last line is as wide as its own, where a comment may follow it, and for
// a binding up to its right-hand side an assignment to a name as wide as its
// header, around the header's comments. The blocks inside that block keep their
// braces, which say how deep what they hold stands, and the C++ in them is
// given as written. A refinement is C++ up to its `where (P)`, which a name
// stands for (`add_tail`). A constructor ends where its clauses begin, and `a()`
// begins another behind them: as wide as one indentation, it leaves the `:` of
// the mem-initializers the column at which it begins a line in the document,
// whether clang-format breaks the line before it or not, so that as many of them
// share a line as fit on it there. A body that is not empty is a block behind
// that one's own, so that its '{' begins a line, by which the comments behind it
// are aligned.
std::string cpp_copy(std::string_view text, const std::vector<source::ByteSpan>& comments,
                     const std::vector<source::ByteSpan>& excluded,
                     const std::vector<detail::CpplStatement>& statements) {
    using Form = detail::CpplStatement::Form;
    std::string copy(text);
    const auto fill = [&](std::size_t from, std::size_t to, char with) {
        for (std::size_t offset = from; offset < std::min(to, copy.size()); ++offset) {
            if (copy[offset] != '\n') {
                copy[offset] = with;
            }
        }
    };
    const auto give = [&](source::ByteSpan span) {
        copy.replace(span.offset, span.length, text.substr(span.offset, span.length));
    };
    for (const source::ByteSpan span : excluded) {
        fill(span.offset, span.end(), ' ');
    }
    for (const detail::CpplStatement& statement : statements) {
        constexpr std::string_view kLoop = "for(;;){";
        constexpr std::string_view kConstructor = ";a()";
        const source::ByteSpan span = statement.span;
        const std::size_t last = span.end() - 1;
        switch (statement.form) {
            case Form::Loop: // no header is shorter: `cases a{`
                copy.replace(span.offset, kLoop.size(), kLoop);
                copy[last] = '}';
                break;
            case Form::Name: {
                // Over several lines, the name on the last one, which clang-format
                // sets behind the 'x' that begins it, ends where that line does.
                const std::size_t line = last - detail::line_start_column(text, last);
                const std::size_t behind = line + detail::line_start_column(text, span.offset) + 2;
                copy[span.offset] = 'x';
                fill(line > span.offset ? behind : span.offset, last, 'x');
                copy[last] = ';';
                break;
            }
            case Form::Assignment:
                fill(span.offset, detail::gap_begin(text, comments, last), 'x');
                copy[last] = '=';
                for (const source::ByteSpan comment : comments) {
                    if (detail::spans_overlap(comment, span)) {
                        give(comment);
                    }
                }
                break;
            case Form::Block:
                copy[span.offset] = '{';
                copy[last] = '}';
                break;
            case Form::Written:
                give(span);
                break;
            case Form::End:
                copy[last] = ';';
                break;
            case Form::Word: // line breaks too: nothing in the span is laid out by the copy
                copy.replace(span.offset, span.length, std::string(span.length - 1, 'x') + ';');
                break;
            case Form::Body: {
                std::string line(std::min(text.find('\n', span.offset), last) - span.offset, 'x');
                line.resize(span.length - 1, ' ');
                copy.replace(span.offset, span.length, line + ';');
                break;
            }
            case Form::Clauses: // no line breaks: an empty line before the `:` would stay one
                copy.replace(span.offset, span.length, std::string(span.length, ' '));
                copy.replace(span.offset, kConstructor.size(), kConstructor); // no clause is shorter
                break;
            case Form::EmptyBody: // where the '{' has a place to begin a line yet
                if (std::string_view(copy).substr(span.offset, span.length).ends_with("  ")) {
                    copy.replace(last - 1, 2, "{}");
                }
                break;
        }
    }
    return copy;
}

// Sets each of `columns`, offsets of the document, to the indentation of the
// line that holds it once `edits`, in the order of the scratch text, are made.
void find_columns(const ConnectiveScratch& scratch, const std::vector<FormatEdit>& edits,
                  std::map<std::size_t, std::size_t>& columns) {
    const std::string_view text = scratch.text();
    std::string laid_out;
    std::size_t cursor = 0;
    auto edit = edits.begin();
    for (auto& [offset, column] : columns) {
        const std::size_t end = scratch.to_scratch(offset);
        for (; edit != edits.end() && edit->span.end() <= end; ++edit) {
            laid_out += text.substr(cursor, edit->span.offset - cursor);
            laid_out += edit->replacement;
            cursor = edit->span.end();
        }
        laid_out += text.substr(cursor, end - cursor);
        cursor = end;
        const std::size_t line = laid_out.rfind('\n') + 1; // 0 on the first line
        column = std::min(laid_out.find_first_not_of(' ', line), laid_out.size()) - line;
    }
}

} // namespace

namespace detail {

// The braces of a dependent type, `@Sigma(@Z n){@N}`, hold a type or a
// proposition (GRAMMAR.md 3.1), but clang-format reads them as a function's
// body or a braced list: it parts them from the parenthesis before them, and
// after a definition's `:` it gives them lines of their own. It is handed
// parentheses instead, which it closes up, and for the angle brackets of a type
// whose last one C++ joins to a `=`, `: @Seq<@Z>= s`, where it would lay out one
// token and the frontend reads two (`joined_equals`). Every offset stays what it
// was.
std::string type_brackets_as_parentheses(std::string_view text, const frontend::TokenStream& stream) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    // The token closing each parenthesis and brace, or 0 where none does.
    std::vector<std::size_t> closing(tokens.size(), 0);
    std::vector<std::size_t> open;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("(") || tokens[index].is_punctuator("{")) {
            open.push_back(index);
        } else if (!open.empty() && (tokens[open.back()].is_punctuator("(") ? tokens[index].is_punctuator(")")
                                                                            : tokens[index].is_punctuator("}"))) {
            closing[open.back()] = index;
            open.pop_back();
        }
    }
    std::string laid_out(text);
    for (std::size_t index = 0; index + 2 < tokens.size(); ++index) {
        const frontend::Token& name = tokens[index + 1];
        if (!tokens[index].is_punctuator("@") || tokens[index].span.end() != name.span.offset ||
            (name.text != "Sigma" && name.text != "Subtype" && name.text != "Pi" && name.text != "Family") ||
            !tokens[index + 2].is_punctuator("(") || closing[index + 2] == 0) {
            continue;
        }
        const std::size_t brace = closing[index + 2] + 1;
        if (brace < tokens.size() && tokens[brace].is_punctuator("{") && closing[brace] != 0) {
            laid_out[tokens[brace].span.offset] = '(';
            laid_out[tokens[closing[brace]].span.offset] = ')';
        }
    }
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (const std::optional<frontend::JoinedEquals> joined = frontend::joined_equals(tokens, index)) {
            laid_out[tokens[index].span.offset] = '(';
            laid_out[tokens[joined->token].span.offset + joined->closing - 1] = ')';
        }
    }
    return laid_out;
}

// Among the arguments of a template, clang-format reads a `*` or `&` after a
// name as a declarator's and writes `at<a *(b + c)>(x)` and `at<a * * p>(x)`.
// Before a parenthesis or a `*` that begins an operand it is a product or a
// mask, and clang-format is handed `%` or `^`, which declare nothing and group
// as it does (`^` looser than `&`, tighter than `|`).
std::string operators_as_no_declarators(std::string text, const frontend::TokenStream& stream,
                                        const std::vector<source::ByteSpan>& predicates) {
    // The words after which `*` reads through a pointer and `&` takes an address.
    constexpr auto kPrefixes = std::to_array<std::string_view>(
        {"and", "bitand", "bitor", "compl", "const", "not", "or", "sizeof", "volatile", "xor"});
    // What follows the stars of a type, as in `static_cast<int**>(p)`.
    constexpr auto kAfterType = std::to_array<std::string_view>({")", ">", ",", "&", "&&", "const", "volatile"});
    const std::vector<frontend::Token>& tokens = stream.tokens();
    for (std::size_t index = 1; index + 1 < tokens.size(); ++index) {
        const frontend::Token& token = tokens[index];
        const frontend::Token& before = tokens[index - 1];
        if ((!token.is_punctuator("*") && !token.is_punctuator("&")) || !before.is(frontend::TokenKind::Identifier) ||
            std::ranges::contains(kPrefixes, before.text)) {
            continue;
        }
        std::size_t operand = index + 1;
        while (operand + 1 < tokens.size() && tokens[operand].is_punctuator("*")) {
            ++operand;
        }
        const bool reads_as_declarator = operand != index + 1 || tokens[operand].is_punctuator("(");
        const bool in_predicate = std::ranges::any_of(predicates, [&](source::ByteSpan span) {
            return span.offset <= token.span.offset && token.span.offset < span.end();
        });
        if (reads_as_declarator && in_predicate && !std::ranges::contains(kAfterType, tokens[operand].text)) {
            text[token.span.offset] = token.is_punctuator("*") ? '%' : '^';
        }
    }
    return text;
}

// Runs clang-format over a scratch copy of the whole of `text` and returns its
// replacements as `FormatEdit`s with ORIGINAL byte offsets, in order, or
// nothing where it could not. This is how ordinary-C++ regions are formatted:
// clang-format's own `--output-replacements-xml` reporting, never a whole-file
// diff (AGENTS.md 14: delegate ordinary C++ to Clang-family tooling; never
// reimplement or approximate what it already does correctly). It is given the
// WHOLE file, never a range of lines: it finds the indentation of a statement
// from every brace open around it.
//
// `excluded_spans` are the C++L spans, blank in the copy (`cpp_copy`):
// clang-format is never asked to interpret their tokens, and what it says
// inside one is dropped with the rest the request does not ask for
// (`requested_cpp_edits`). `statements` are those of them it is given a C++
// statement in the place of.
//
// `columns` names offsets, each with the indentation clang-format gives the
// line that holds it: this layer lays out what belongs to a declaration or a
// statement there, its clauses or the arms of a case split, where clang-format
// puts it.
std::optional<std::vector<FormatEdit>> lay_out_cpp(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                                   const std::vector<source::ByteSpan>& excluded_spans,
                                                   const std::vector<CpplStatement>& statements,
                                                   std::map<std::size_t, std::size_t>& columns,
                                                   const std::string& clang_format, const std::string& style_config,
                                                   const std::string& stem, std::vector<diagnostics::Diagnostic>& out) {
    const std::string masked = cpp_copy(text, comments, excluded_spans, statements);

    const driver::ScratchDirectory scratch;
    if (scratch.path().empty()) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not create an isolated formatting directory");
        return std::nullopt;
    }

    // A connective outside the masked spans (in the body of a mathematical
    // definition) is handed to clang-format as `||` (`ConnectiveScratch`).
    const ConnectiveScratch connectives(masked, {source::ByteSpan{0, masked.size()}}, "||");
    const std::filesystem::path source_path = scratch.path() / (stem.empty() ? "buffer.cpp" : stem);
    if (!driver::write_scratch_file(source_path, connectives.text())) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not write a scratch copy of '" + stem + "'");
        return std::nullopt;
    }

    const std::string tool = clang_format.empty() ? std::string{CPPL_DEFAULT_CLANG_FORMAT} : clang_format;
    const std::optional<std::string> style =
        style_argument(style_config, tool, source_path, {kTokensAsWritten, kLineEndsAsGiven}, stem, out);
    if (!style.has_value()) {
        return std::nullopt;
    }

    const std::vector<std::string> arguments{*style, "--output-replacements-xml", source_path.string()};

    const driver::ProcessResult result =
        driver::run_capturing_stdout(tool, arguments, scratch.path() / "replacements.xml");
    if (!result.started) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not run '" + tool + "': " + result.error);
        return std::nullopt;
    }
    if (result.exit_code != 0) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "'" + tool + "' failed (exit code " + std::to_string(result.exit_code) + ")");
        return std::nullopt;
    }

    const std::optional<std::string> xml = read_file(scratch.path() / "replacements.xml");
    if (!xml.has_value()) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not read clang-format's replacements for '" + stem + "'");
        return std::nullopt;
    }

    std::vector<FormatEdit> replacements = parse_replacements_xml(*xml, connectives.text());
    std::ranges::sort(replacements, comes_before);
    find_columns(connectives, replacements, columns);

    std::vector<FormatEdit> edits;
    for (FormatEdit& edit : replacements) {
        const std::optional<std::size_t> begin = connectives.to_original(edit.span.offset);
        const std::optional<std::size_t> end = connectives.to_original(edit.span.end());
        if (!begin || !end || connectives.touches_connective(edit.span.offset, edit.span.end()))
            continue;
        edits.push_back({{*begin, *end - *begin}, std::move(edit.replacement)});
    }
    return edits;
}

// Of clang-format's `edits`, those the request asks for: inside one of
// `line_ranges` (each a 1-based inclusive [first, last] pair), or next to one
// of `statements`, which this layer lays out with the whitespace around it. One
// inside an excluded span, such as the whitespace run right after a clause, is
// found by exact byte overlap, never by which line it touches.
std::vector<FormatEdit> requested_cpp_edits(std::string_view text, std::vector<FormatEdit> edits,
                                            const std::vector<std::pair<std::size_t, std::size_t>>& line_ranges,
                                            const std::vector<source::ByteSpan>& excluded_spans,
                                            const std::vector<CpplStatement>& statements) {
    std::erase_if(edits, [&](const FormatEdit& edit) {
        const bool excluded =
            std::ranges::any_of(excluded_spans, [&](source::ByteSpan span) { return spans_overlap(edit.span, span); });
        const bool in_range = std::ranges::any_of(line_ranges, [&](const auto& range) {
            const std::size_t first_line = line_number(text, edit.span.offset);
            const std::size_t last_line =
                line_number(text, edit.span.length == 0 ? edit.span.offset : edit.span.end() - 1);
            return first_line >= range.first && last_line <= range.second;
        });
        const bool beside = std::ranges::any_of(statements, [&](const CpplStatement& statement) {
            return edit.span.end() == statement.span.offset ||
                   (statement.form == CpplStatement::Form::Loop && edit.span.offset == statement.span.end());
        });
        return excluded || (!in_range && !beside);
    });
    return edits;
}

// Runs clang-format once over `text`, in which every predicate asked for stands
// where C++ has an expression (`lay_out_clauses`, `lay_out_refinements`),
// restricted via repeated `--offset`/`--length` pairs to `spans`, and returns
// its replacements as `FormatEdit`s in the offsets of `text`, sorted by offset.
//
// Predicates are reformatted this way, rather than by hand-rolling operator
// spacing, per AGENTS.md 14: Clang is the authority on C++ expression syntax.
std::vector<FormatEdit> format_expression_spans(std::string_view text, const std::vector<source::ByteSpan>& spans,
                                                const std::string& clang_format, const std::string& style_config,
                                                const std::string& stem, std::vector<diagnostics::Diagnostic>& out) {
    if (spans.empty()) {
        return {};
    }

    const driver::ScratchDirectory scratch;
    if (scratch.path().empty()) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not create an isolated formatting directory");
        return {};
    }

    const ConnectiveScratch connectives(text, spans, "<<=");
    const std::filesystem::path source_path = scratch.path() / (stem.empty() ? "buffer.cpp" : stem);
    if (!driver::write_scratch_file(source_path, connectives.text())) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not write a scratch copy of '" + stem + "'");
        return {};
    }

    const std::string tool = clang_format.empty() ? std::string{CPPL_DEFAULT_CLANG_FORMAT} : clang_format;
    const std::optional<std::string> style = style_argument(
        style_config, tool, source_path, {kTokensAsWritten, kLineEndsAsGiven, kOperatorsSpaced}, stem, out);
    if (!style.has_value()) {
        return {};
    }

    std::vector<std::string> arguments{*style, "--output-replacements-xml"};
    for (source::ByteSpan span : spans) {
        const std::size_t begin = connectives.to_scratch(span.offset);
        arguments.push_back("--offset=" + std::to_string(begin));
        arguments.push_back("--length=" + std::to_string(connectives.to_scratch(span.end()) - begin));
    }
    arguments.push_back(source_path.string());

    const driver::ProcessResult result =
        driver::run_capturing_stdout(tool, arguments, scratch.path() / "expr-replacements.xml");
    if (!result.started) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not run '" + tool + "': " + result.error);
        return {};
    }
    if (result.exit_code != 0) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "'" + tool + "' failed (exit code " + std::to_string(result.exit_code) + ")");
        return {};
    }

    const std::optional<std::string> xml = read_file(scratch.path() / "expr-replacements.xml");
    if (!xml.has_value()) {
        report(out, diagnostics::Severity::Error, diagnostics::Category::Internal,
               "could not read clang-format's replacements for '" + stem + "'");
        return {};
    }

    std::vector<FormatEdit> edits;
    for (FormatEdit& edit : parse_replacements_xml(*xml, connectives.text())) {
        const std::optional<std::size_t> begin = connectives.to_original(edit.span.offset);
        const std::optional<std::size_t> end = connectives.to_original(edit.span.end());
        if (!begin || !end || connectives.touches_connective(edit.span.offset, edit.span.end()))
            continue;
        edits.push_back({{*begin, *end - *begin}, std::move(edit.replacement)});
    }
    std::ranges::sort(edits, comes_before);
    return edits;
}

// Applies `edits` (already restricted to fall inside `span`, as
// `format_expression_spans` guarantees) to the ORIGINAL text of `span`,
// returning the reformatted predicate text. `edits` must be sorted and
// non-overlapping, which `format_expression_spans`'s own clang-format output
// already is.
std::string apply_expression_edits(std::string_view text, source::ByteSpan span, const std::vector<FormatEdit>& edits) {
    std::string result;
    std::size_t cursor = span.offset;
    for (const FormatEdit& edit : edits) {
        if (edit.span.offset < span.offset || edit.span.end() > span.end()) {
            continue; // defensive: never let an out-of-range edit corrupt this predicate
        }
        result.append(text.substr(cursor, edit.span.offset - cursor));
        result += edit.replacement;
        cursor = edit.span.end();
    }
    result.append(text.substr(cursor, span.end() - cursor));
    return result;
}

} // namespace detail

} // namespace cppl::formatter
