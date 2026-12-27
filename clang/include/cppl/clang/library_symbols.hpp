#pragma once

#include <cstdint>
#include <string>
#include <string_view>

namespace cppl::clangbridge {

// The symbols a compiler takes for the library's or for its own (SPEC.md
// DECLCOVER-031), in one table for a unit's own definitions, for the records of
// other units and for the memory safety profile (MEM-052).
//
// LLVM knows a function of the C library by its symbol alone: it gives a call
// the library function's meaning and infers what the function reads, writes and
// throws, whatever a definition says. The code generator calls functions of its
// own by symbol where the source calls none. So a program that gives such a
// symbol to a function or an object of its own is not the program its text
// describes.

// Whom a symbol belongs to.
enum class SymbolOwner : std::uint8_t {
    // Nobody but the program.
    Program,
    // The C standard library: a name it declares with external linkage, which
    // C++ reserves ([extern.names]).
    CLibrary,
    // The compiler, which calls a function of this symbol itself.
    Compiler,
    // A library whose function the compiler knows by its symbol and never calls
    // where the source does not.
    Library,
    // The implementation, by the form of the name ([lex.name]).
    Implementation,
    // A declaration C++ gives this symbol, by its mangled form, to which an
    // assembler label or a pragma gave it too.
    Mangled,
};

struct OwnedSymbol {
    SymbolOwner owner = SymbolOwner::Program;
    // The function's name, as C writes it: the symbol without the prefix the
    // target gives every name of C.
    std::string name;
};

// How a declaration comes by its symbol. A mangled name is another declaration's
// symbol unless C++ mangled this one so.
enum class SymbolOrigin : std::uint8_t {
    // C++ mangled the declaration, if it is not of C.
    Mangled,
    // The symbol is the declaration's name, or what a pragma put in its place.
    Named,
    // An assembler label states it.
    Labelled,
};

// Whom `symbol`, as an object of the target `triple` names it, belongs to.
[[nodiscard]] OwnedSymbol symbol_owner(std::string_view symbol, std::string_view triple,
                                       SymbolOrigin origin = SymbolOrigin::Mangled);

// Whether the C standard library declares `name` with external linkage.
[[nodiscard]] bool c_library_name(std::string_view name);

// Whether Clang takes a function declared as `name` with C language linkage for
// one of its library builtins, whatever its symbol: it gives the function the
// attributes of the library's.
[[nodiscard]] bool library_builtin(std::string_view name);

// Global allocation, deallocation and termination functions called by
// generated code. A native link sees symbols with target prefixes.
[[nodiscard]] bool library_operator_symbol(std::string_view symbol);

// A reference to the runtime's setter can install a callback in a different
// unit from the operation that invokes it (STDMODEL-013).
[[nodiscard]] bool new_handler_setter(std::string_view symbol);

// Why a function or an object of the program may not have the symbol `owned`, as
// a clause that follows the declaration's name in a message.
[[nodiscard]] std::string describe(const OwnedSymbol& owned);

} // namespace cppl::clangbridge
