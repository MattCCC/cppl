#pragma once

#include "ir_text.hpp"

#include <expected>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace cppl::driver::detail {

// What stands under one symbol of a unit's code.
struct CodeDefinition {
    // Its text: of a function, from its return type to its last instruction,
    // and of anything else, from what says how it is stored to the end of its
    // line.
    std::string_view text;
    bool function = false;
    // Only the unit's own object sees it: a `static` function, a string.
    bool internal = false;
    // The linker may take the definition of another file for it: that of an
    // inline function, an instantiation of a template, a weak definition.
    bool replaceable = false;
    // The unit's object only refers to the symbol, and another file defines it:
    // a `gnu_inline` function, a member that an `extern template` names, a
    // constant with a value in its class and no definition in the unit.
    bool elsewhere = false;
    // It is the implementation's or its standard library's: its name is one of
    // theirs, and so is the file it stands in, where Clang names that.
    bool library = false;
    // A variable whose value never changes, and one whose address nothing
    // depends on either, as nothing does on that of a string literal.
    bool constant = false;
    bool nameless = false;
};

// What a group of attributes says of the calls, or the function, that name it.
struct AttributeGroup {
    bool silent = false; // no exception leaves it
    std::string others;  // what else counts, as it is written
};

// The code of one unit, read from the LLVM IR Clang writes of it before it
// optimizes anything. It holds all that a definition does, down to the members
// nobody wrote, the arguments that a call leaves out and the values of the
// constants it names.
class UnitCode {
  public:
    // Reads the text of a module, or says why it is none. `system_files` are the
    // headers of the implementation, by their absolute paths.
    [[nodiscard]] static std::expected<UnitCode, std::string> read(std::string text,
                                                                   const std::set<std::string>& system_files);

    // Every definition, by its symbol as a native object spells it.
    [[nodiscard]] const std::map<std::string, CodeDefinition, std::less<>>& definitions() const {
        return definitions_;
    }
    [[nodiscard]] const CodeDefinition* find(std::string_view symbol) const;

    // The symbol of a name of the module: with what the target writes ahead of
    // each, `_` in a Mach-O object, unless an `asm` label gives the symbol.
    [[nodiscard]] std::string symbol(std::string_view written) const;

    // Whether a name of the module is one of the implementation's or its
    // standard library's.
    [[nodiscard]] static bool of_library(std::string_view written);

    // What the module says of a type, of a node of metadata and of a group of
    // attributes, by its name. Empty, or nothing, for a name it does not say
    // anything of.
    [[nodiscard]] std::string_view type(std::string_view name) const;
    [[nodiscard]] std::string_view node(std::string_view number) const;
    [[nodiscard]] const AttributeGroup* group(std::string_view number) const;

    // The functions that give a variable its first value when the program
    // begins, where no constant does.
    [[nodiscard]] const std::vector<std::string>& initializers(const std::string& symbol) const;

    // The symbols that the definition of `symbol` names, each once, the unit's
    // internal ones among them.
    [[nodiscard]] std::vector<std::string> names(const std::string& symbol) const;

    // Whether every line of the module is one this reader knows the use of.
    [[nodiscard]] bool understood() const {
        return understood_;
    }

  private:
    using Parts = std::unordered_map<std::string_view, std::string_view>;

    [[nodiscard]] std::expected<void, std::string> read_module(const std::set<std::string>& system_files);
    void read_group(std::string_view line);
    void read_variable(std::string_view line);
    [[nodiscard]] bool read_function(std::string_view text, std::map<std::string, std::string_view>& described);
    [[nodiscard]] std::string file_of(std::string_view node) const;

    std::unique_ptr<const std::string> text_;
    std::string prefix_;
    std::map<std::string, CodeDefinition, std::less<>> definitions_;
    std::map<std::string, std::vector<std::string>> initializers_;
    Parts types_;
    Parts nodes_;
    std::unordered_map<std::string_view, AttributeGroup> groups_;
    bool understood_ = true;
};

// What a variable holds and how it is aligned, by its text. An alias says what
// it stands for.
[[nodiscard]] Statement value_statement(std::string_view text);

} // namespace cppl::driver::detail
