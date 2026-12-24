#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// The text of LLVM IR, as Clang writes it for a unit (`-S -emit-llvm`). Every
// view below is of that text.
enum class TokenKind : std::uint8_t {
    Word,        // a keyword, a type's name or a number
    Text,        // what stands between two quotes
    Global,      // @name
    Local,       // %name: a value, a block or a type
    Comdat,      // $name
    Metadata,    // !name or !12
    Attributes,  // #12, or #dbg_value, a record of debug information
    Punctuation, // any other character
};

// A token, without its mark and the quotes it is written in.
struct Token {
    TokenKind kind = TokenKind::Punctuation;
    std::string_view text;

    [[nodiscard]] bool is(std::string_view written) const {
        return (kind == TokenKind::Word || kind == TokenKind::Punctuation) && text == written;
    }
    [[nodiscard]] bool opens() const {
        return is("(") || is("[") || is("{") || is("<");
    }
    [[nodiscard]] bool closes() const {
        return is(")") || is("]") || is("}") || is(">");
    }
};

// The tokens of one line, in order. A comment ends the line.
class Tokens {
  public:
    explicit Tokens(std::string_view line) : rest_(line) {}

    // What is left of the line.
    [[nodiscard]] std::string_view rest() const {
        return rest_;
    }

    std::optional<Token> next();

    // Leaves out the values in parentheses joined to what was read last.
    void skip_group();

  private:
    std::string_view taken(std::size_t length);
    std::string_view quoted();
    Token marked(TokenKind kind);

    std::string_view rest_;
};

// Whether a name is a number, as that of a value nothing named and of a node
// of metadata is.
[[nodiscard]] bool numbered(std::string_view name);

// Whether `word` says how a definition is linked, seen or laid out.
[[nodiscard]] bool says_linkage(std::string_view word);

// A name or a string, with each byte written as two digits after a backslash
// as that byte.
[[nodiscard]] std::string decoded(std::string_view written);

// An instruction, the heading of a function, or a value, by the tokens that say
// what it does.
//
// Left out is what only says where it was written or how it is to be compiled:
// debug information, the weights of a profile, how loops are to be unrolled.
// Left out too are the size and the alignment that a reference promises of what
// it refers to, since Clang knows them only in a unit that defines the type;
// what is read through the reference states both.
struct Statement {
    std::vector<Token> tokens;
    // The number of the group of attributes it names, empty where it names
    // none.
    std::string_view attributes;
    // Whether each token is one this reader knows the use of.
    bool understood = true;
};

// Reads one line into `statement`, which may have begun on the line before.
// `heading` tells the first line of a function, whose linkage is left out.
void read_statement(std::string_view line, bool heading, Statement& statement);

// A block of a function: its name, empty for the first unless Clang kept the
// names of values, and its instructions, the last of which says where the
// function goes on.
struct Block {
    std::string_view label;
    std::vector<Statement> statements;
};

// The definition of a function: its heading, and its blocks.
struct FunctionText {
    Statement heading;
    // The function that unwinds the calls of this one, where one may have to.
    std::string_view personality;
    std::vector<Block> blocks;
    bool understood = true;
};

// Reads the text of a function from its return type to its last instruction.
[[nodiscard]] FunctionText read_function_text(std::string_view text);

// What an instruction does, by the word LLVM has for it: `call` for each kind
// of call that is not an `invoke`.
[[nodiscard]] std::string_view operation(const Statement& statement);

// What a call runs: the function it names, the value it calls through, or the
// word `asm`.
[[nodiscard]] std::optional<Token> called(const Statement& statement);

} // namespace cppl::driver::detail
