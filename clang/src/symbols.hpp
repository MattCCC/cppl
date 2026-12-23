#pragma once

#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// The name a parse gives each declaration of its unit (SPEC.md TEMPLATE-003,
// DECLCOVER-015, DECLCOVER-016).
//
// Everything a proof is paired by names a declaration: a body and its
// contract, a call and its callee, an override and what it overrides. Clang's
// USR is that name while it tells declarations apart, which it does not always
// do. It leaves out a trailing requires-clause and an `enable_if` attribute,
// writes a type it has no form for as a blank, and names every closure type of
// one scope alike, and every local class of one name in an inline function. So
// two overloads, two specializations, or the members of two local classes may
// carry one USR, and a name they shared would hand one of them the proof of
// the other.
//
// A declaration is therefore named by its USR only while it is the one
// declaration of the unit met under it. Each further one is named by the USR
// and the symbol it is linked as, which C++ keeps apart for functions that can
// both be called, or, where it has none or shares that too, by the USR and its
// place among the declarations that carry it. Two declarations are one where
// Clang's canonical declaration of them is one, so every redeclaration and
// every reference has its declaration's name, and no two declarations have one
// name. A unit without such a pair is named exactly as its USRs are.
namespace cppl::clangbridge::detail {

// The name of the declaration `cursor` is or refers to, or nothing where Clang
// gives it no USR. A cursor of a unit no `SymbolScope` stands for is named by
// its USR alone: nothing holds what that unit's other declarations were named.
std::string symbol_of(CXCursor cursor);

// The name of a declaration that is not the first to carry `usr`, where it is
// linked as `linkage`.
std::string linked_symbol(std::string_view usr, std::string_view linkage);

// The entry of `expected` that names `definition`, an external definition of
// the program text linked as `linkage`, or nothing where none does. Another
// parse of the unit named it, whose names this one does not have; the symbol a
// definition is linked as is what both agree on (SPEC.md BIND-001).
std::optional<std::string> erased_symbol(const std::vector<AbiSymbol>& expected, CXCursor definition,
                                         std::string_view linkage);

// Names the declarations of `unit` while it stands, from before the first is
// named until the unit is disposed. The names are the unit's and not a
// thread's: libclang runs its indexer's callbacks on a thread of its own, and
// what one of them finds is the declaration it is anywhere else.
class SymbolScope {
  public:
    explicit SymbolScope(CXTranslationUnit unit);
    ~SymbolScope();
    SymbolScope(const SymbolScope&) = delete;
    SymbolScope& operator=(const SymbolScope&) = delete;
    SymbolScope(SymbolScope&&) = delete;
    SymbolScope& operator=(SymbolScope&&) = delete;

    struct Table;

  private:
    std::unique_ptr<Table> table_;
    CXTranslationUnit unit_;
};

} // namespace cppl::clangbridge::detail
