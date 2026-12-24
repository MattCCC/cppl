#pragma once

#include "cppl/source/digest.hpp"
#include "ir_text.hpp"
#include "unit_code.hpp"

#include <cstddef>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace cppl::driver::detail {

// Functions, each by its symbol. The empty symbol stands for every function
// that the unit gives none: one it calls through a pointer, and one of the
// standard library that it does not define. Such a one may always throw.
using Throwers = std::set<std::string>;

// What a definition does, in a form that is equal in two units where the
// definition is.
//
// It has two parts since Clang leaves out the handlers of a call where it has
// found that the function called throws nothing. It finds that only in a unit
// that defines the function, and only once it has compiled it, so of two units
// that share a header one has a handler that the other lacks.
struct CodeMeaning {
    // What it does where no function throws.
    source::Digest digest;
    // The handlers and the cleanup that run where these functions throw, each of
    // them.
    std::map<Throwers, source::Digest> unwinding;

    friend bool operator==(const CodeMeaning&, const CodeMeaning&) = default;
};

// Reads what the definitions of a unit do.
//
// Every name that the unit alone gave is left out of it: a value, a block and a
// variable stand by when they are first named, a type and a node of metadata by
// what they say, and a function or a constant that only the unit sees by what it
// does. Any other function or variable stands by its symbol, since a program has
// one definition of that.
class Meanings {
  public:
    explicit Meanings(const UnitCode& code);
    ~Meanings();
    Meanings(const Meanings&) = delete;
    Meanings& operator=(const Meanings&) = delete;
    Meanings(Meanings&&) = delete;
    Meanings& operator=(Meanings&&) = delete;

    // What the definition of `symbol` does. Nothing where it cannot be compared
    // with that of another unit: it is not one this reader understands whole, or
    // it reaches an object of its unit alone, which another unit's copy of it
    // would not reach: a variable that only the unit sees, or the address of a
    // constant or a function that only it sees.
    [[nodiscard]] std::optional<CodeMeaning> of(const std::string& symbol);

    // The functions that have to throw for an exception to leave the function
    // `symbol`. The empty symbol is among them where one may leave it anyway.
    [[nodiscard]] Throwers throwers(const std::string& symbol);

  private:
    struct Function;
    class PartWriter;

    // The calls of a function that may throw.
    struct Calls {
        // Of functions the unit gives no symbol, or of the library's.
        bool unnamed = false;
        // Of functions that one file of a program defines.
        std::set<std::string> named;
        // Of functions of the unit alone, and of the library's that it defines.
        // Any unit that has a call of one can read what it calls in turn.
        std::set<std::string> through;
    };

    void add_call(const Statement& statement, Calls& calls) const;
    const Calls& calls_of(const std::string& symbol);
    [[nodiscard]] Throwers throwers(Calls calls);

    Function& function(const std::string& symbol);
    // What a definition of the unit alone does, nothing where that cannot be
    // compared.
    std::optional<source::Digest> content(const std::string& symbol);
    std::optional<source::Digest> function_content(const std::string& symbol);
    std::optional<source::Digest> value_content(const std::string& symbol);
    // What a type or a node of metadata says, by its name.
    using Contents = std::unordered_map<std::string_view, std::optional<source::Digest>>;
    std::optional<source::Digest> said_content(Contents& known, std::string_view name, std::string_view text);
    // Writes a token that names nothing of a function. Whether it could.
    bool write(const Token& token, source::Hasher& hasher);
    std::optional<std::map<Throwers, source::Digest>> unwinding(const std::vector<std::string>& first);

    const UnitCode& code_;
    std::map<std::string, std::unique_ptr<Function>> functions_;
    std::map<std::string, Calls> calls_;
    std::map<std::string, std::optional<source::Digest>> contents_;
    Contents types_;
    Contents nodes_;
    // The instructions written since `of` was asked.
    std::size_t written_ = 0;
};

} // namespace cppl::driver::detail
