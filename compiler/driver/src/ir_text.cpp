#include "ir_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {
namespace {

// How a definition is linked, seen and laid out, which stands before its type
// or after its parameters. Some take a value in parentheses or in quotes.
constexpr auto kLinkage = std::to_array<std::string_view>({"private",
                                                           "internal",
                                                           "available_externally",
                                                           "linkonce",
                                                           "linkonce_odr",
                                                           "weak",
                                                           "weak_odr",
                                                           "common",
                                                           "appending",
                                                           "extern_weak",
                                                           "external",
                                                           "dso_local",
                                                           "default",
                                                           "hidden",
                                                           "protected",
                                                           "dllimport",
                                                           "dllexport",
                                                           "dso_preemptable",
                                                           "unnamed_addr",
                                                           "local_unnamed_addr",
                                                           "comdat",
                                                           "section",
                                                           "partition"});

// Every instruction of LLVM 22 (its Language Reference). A line that begins
// with none of them is not understood.
constexpr auto kOperations = std::to_array<std::string_view>({"ret",
                                                              "br",
                                                              "switch",
                                                              "indirectbr",
                                                              "invoke",
                                                              "callbr",
                                                              "resume",
                                                              "catchswitch",
                                                              "catchret",
                                                              "cleanupret",
                                                              "unreachable",
                                                              "fneg",
                                                              "add",
                                                              "fadd",
                                                              "sub",
                                                              "fsub",
                                                              "mul",
                                                              "fmul",
                                                              "udiv",
                                                              "sdiv",
                                                              "fdiv",
                                                              "urem",
                                                              "srem",
                                                              "frem",
                                                              "shl",
                                                              "lshr",
                                                              "ashr",
                                                              "and",
                                                              "or",
                                                              "xor",
                                                              "extractelement",
                                                              "insertelement",
                                                              "extractvalue",
                                                              "insertvalue",
                                                              "shufflevector",
                                                              "alloca",
                                                              "load",
                                                              "store",
                                                              "fence",
                                                              "cmpxchg",
                                                              "atomicrmw",
                                                              "getelementptr",
                                                              "trunc",
                                                              "zext",
                                                              "sext",
                                                              "fptrunc",
                                                              "fpext",
                                                              "fptoui",
                                                              "fptosi",
                                                              "uitofp",
                                                              "sitofp",
                                                              "ptrtoint",
                                                              "ptrtoaddr",
                                                              "inttoptr",
                                                              "bitcast",
                                                              "addrspacecast",
                                                              "icmp",
                                                              "fcmp",
                                                              "phi",
                                                              "select",
                                                              "freeze",
                                                              "call",
                                                              "va_arg",
                                                              "landingpad",
                                                              "catchpad",
                                                              "cleanuppad"});

// Metadata that says where an instruction was written, how often it ran or how
// it is to be compiled, and nothing of what it does. That a loop makes progress
// is said the same way, and is left out for the reason `kHowCompiled` gives in
// unit_code.cpp. The last four say of a reference read from memory what a
// parameter's attributes say of one (Statement).
constexpr auto kNotes = std::to_array<std::string_view>(
    {"dbg", "prof", "srcloc", "llvm.loop", "heapallocsite", "annotation", "nosanitize", "unpredictable", "DIAssignID",
     "align", "nonnull", "dereferenceable", "dereferenceable_or_null"});

bool in_name(char character) {
    return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') ||
           (character >= '0' && character <= '9') || character == '_' || character == '.' || character == '-' ||
           character == '$';
}

std::optional<unsigned> hex_digit(char digit) {
    if (digit >= '0' && digit <= '9') {
        return static_cast<unsigned>(digit - '0');
    }
    if (digit >= 'A' && digit <= 'F') {
        return static_cast<unsigned>(digit - 'A') + 10U;
    }
    if (digit >= 'a' && digit <= 'f') {
        return static_cast<unsigned>(digit - 'a') + 10U;
    }
    return std::nullopt;
}

// Where in `tokens` the instruction names what it does: after the value it
// gives, and after what says how a call is to be made.
std::size_t operation_at(const std::vector<Token>& tokens) {
    std::size_t at = tokens.size() > 2 && tokens[0].kind == TokenKind::Local && tokens[1].is("=") ? 2 : 0;
    if (at < tokens.size() && (tokens[at].is("tail") || tokens[at].is("musttail") || tokens[at].is("notail"))) {
        ++at;
    }
    return at;
}

} // namespace

std::string_view Tokens::taken(std::size_t length) {
    const std::string_view text = rest_.substr(0, length);
    rest_.remove_prefix(text.size());
    return text;
}

// A quote within the text is written as a number, so the next one ends it.
std::string_view Tokens::quoted() {
    taken(1);
    const std::string_view text = taken(std::min(rest_.find('"'), rest_.size()));
    taken(1);
    return text;
}

Token Tokens::marked(TokenKind kind) {
    taken(1);
    if (rest_.starts_with('"')) {
        return Token{kind, quoted()};
    }
    std::size_t length = 0;
    while (length < rest_.size() && in_name(rest_[length])) {
        ++length;
    }
    return Token{kind, taken(length)};
}

std::optional<Token> Tokens::next() {
    const std::size_t start = rest_.find_first_not_of(" \t\r");
    if (start == std::string_view::npos || rest_[start] == ';') {
        rest_ = {};
        return std::nullopt;
    }
    rest_.remove_prefix(start);
    switch (rest_.front()) {
        case '"':
            return Token{TokenKind::Text, quoted()};
        case '@':
            return marked(TokenKind::Global);
        case '%':
            return marked(TokenKind::Local);
        case '#':
            return marked(TokenKind::Attributes);
        case '$':
            return marked(TokenKind::Comdat);
        case '!':
            if (rest_.size() > 1 && in_name(rest_[1])) {
                return marked(TokenKind::Metadata);
            }
            return Token{TokenKind::Punctuation, taken(1)};
        default:
            break;
    }
    std::size_t length = 0;
    while (length < rest_.size() && (in_name(rest_[length]) || (length > 0 && rest_[length] == '+'))) {
        ++length;
    }
    return length == 0 ? Token{TokenKind::Punctuation, taken(1)} : Token{TokenKind::Word, taken(length)};
}

void Tokens::skip_group() {
    if (!rest_.starts_with('(')) {
        return;
    }
    std::size_t depth = 0;
    while (const std::optional<Token> token = next()) {
        if (token->is("(")) {
            ++depth;
        } else if (token->is(")") && --depth == 0) {
            return;
        }
    }
}

bool numbered(std::string_view name) {
    return !name.empty() && name.front() >= '0' && name.front() <= '9';
}

bool says_linkage(std::string_view word) {
    return std::ranges::contains(kLinkage, word);
}

std::string decoded(std::string_view written) {
    std::string text;
    text.reserve(written.size());
    for (std::size_t index = 0; index < written.size(); ++index) {
        if (written[index] == '\\' && index + 2 < written.size()) {
            const std::optional<unsigned> high = hex_digit(written[index + 1]);
            const std::optional<unsigned> low = hex_digit(written[index + 2]);
            if (high.has_value() && low.has_value()) {
                text.push_back(static_cast<char>((*high << 4U) | *low));
                index += 2;
                continue;
            }
        }
        text.push_back(written[index]);
    }
    return text;
}

void read_statement(std::string_view line, bool heading, Statement& statement) {
    Tokens tokens(line);
    // A comma is said with what follows it, if that is said.
    bool comma = false;
    // What was read before, and whether that ended the type a parameter is
    // copied to memory as, which states how it is aligned there.
    Token before;
    std::size_t depth = 0;
    const auto say = [&](const Token& token) {
        if (comma) {
            statement.tokens.push_back(Token{TokenKind::Punctuation, ","});
            comma = false;
        }
        statement.tokens.push_back(token);
    };
    for (std::optional<Token> token = tokens.next(); token.has_value(); before = *token, token = tokens.next()) {
        if (token->is(",")) {
            comma = true;
            continue;
        }
        if (token->kind == TokenKind::Metadata && !numbered(token->text) &&
            std::ranges::contains(kNotes, token->text)) {
            static_cast<void>(tokens.next());
            comma = false;
            continue;
        }
        if (token->kind == TokenKind::Attributes) {
            if (!numbered(token->text)) {
                return; // a record of debug information
            }
            statement.attributes = token->text;
            continue;
        }
        if (token->kind == TokenKind::Comdat) {
            continue;
        }
        if (token->kind == TokenKind::Punctuation) {
            constexpr std::string_view kKnown = "()[]{}<>=*!:|";
            depth += token->opens() ? 1U : 0U;
            depth -= token->closes() && depth > 0 ? 1U : 0U;
            statement.understood = statement.understood && kKnown.contains(token->text);
        }
        if (token->kind == TokenKind::Word) {
            if (token->text == "align" && !comma && (depth == 0 || !before.is(")"))) {
                static_cast<void>(tokens.next());
                continue;
            }
            if (token->text == "dereferenceable" || token->text == "dereferenceable_or_null") {
                tokens.skip_group();
                continue;
            }
            if (heading && says_linkage(token->text)) {
                tokens.skip_group();
                if (token->text == "section" || token->text == "partition") {
                    static_cast<void>(tokens.next());
                }
                continue;
            }
        }
        say(*token);
    }
}

std::string_view operation(const Statement& statement) {
    const std::size_t at = operation_at(statement.tokens);
    return at < statement.tokens.size() ? statement.tokens[at].text : std::string_view{};
}

std::optional<Token> called(const Statement& statement) {
    std::size_t depth = 0;
    for (std::size_t at = operation_at(statement.tokens) + 1; at < statement.tokens.size(); ++at) {
        const Token& token = statement.tokens[at];
        if (depth == 0 && (token.kind == TokenKind::Global || token.is("asm") ||
                           (token.kind == TokenKind::Local && at + 1 < statement.tokens.size() &&
                            statement.tokens[at + 1].is("(")))) {
            return token;
        }
        depth += token.opens() ? 1U : 0U;
        depth -= token.closes() && depth > 0 ? 1U : 0U;
    }
    return std::nullopt;
}

FunctionText read_function_text(std::string_view text) {
    FunctionText function;
    const auto line = [&text] {
        const std::size_t end = std::min(text.find('\n'), text.size());
        const std::string_view first = text.substr(0, end);
        text.remove_prefix(std::min(end + 1, text.size()));
        return first;
    };
    read_statement(line(), true, function.heading);
    std::vector<Token>& heading = function.heading.tokens;
    // `personality ptr @name` stands where a call may have to be unwound.
    if (const auto named = std::ranges::find_if(heading, [](const Token& token) { return token.is("personality"); });
        named != heading.end()) {
        if (heading.end() - named >= 3 && named[1].is("ptr") && named[2].kind == TokenKind::Global) {
            function.personality = named[2].text;
            heading.erase(named, named + 3);
        } else {
            function.understood = false;
        }
    }
    function.understood = function.understood && function.heading.understood;
    function.blocks.emplace_back();
    while (!text.empty()) {
        const std::string_view written = line();
        if (written.empty()) {
            continue;
        }
        // A block's name begins its line, an instruction stands two spaces in,
        // and what it goes on with after its first line stands further in or
        // is the bracket that ends its list.
        if (written.front() != ' ') {
            const std::optional<Token> label = Tokens(written).next();
            function.understood =
                function.understood && label.has_value() && !label->text.empty() && written.contains(':');
            // Ahead of every instruction it is the name of the first block.
            if (function.blocks.size() > 1 || !function.blocks.front().statements.empty()) {
                function.blocks.emplace_back();
            }
            function.blocks.back().label = label.has_value() ? label->text : std::string_view{};
            continue;
        }
        std::vector<Statement>& statements = function.blocks.back().statements;
        const bool begins = written.size() > 2 && written[2] != ' ' && written[2] != ']';
        if (begins || statements.empty()) {
            statements.emplace_back();
        }
        read_statement(written, false, statements.back());
        if (statements.back().tokens.empty()) {
            statements.pop_back();
        } else {
            function.understood = function.understood && statements.back().understood &&
                                  std::ranges::contains(kOperations, operation(statements.back()));
        }
    }
    return function;
}

} // namespace cppl::driver::detail
