#pragma once

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

// Virtual member functions and the overrides a dynamically dispatched call may
// run (dispatch.cpp, where each is documented).
namespace cppl::clangbridge::detail {

// The functions `method` directly overrides, as Clang resolved them: declared
// `override`, `final` or neither (SPEC.md CLASS-014).
std::vector<CXCursor> overridden_of(CXCursor method);

// Every virtual member function of the unit, by USR, with the functions that
// directly override it. Built once from the declarations the unit holds, so
// what a call may dispatch to is read from Clang's resolution of each
// override, never from a spelling (SPEC.md CLASS-006, CLASS-016).
class DispatchIndex {
  public:
    explicit DispatchIndex(const std::vector<CXCursor>& functions);

    // Every override of `method` in the unit, transitively, each once, in the
    // order the unit declares them; nothing for a hierarchy past the bound
    // the bridge follows, which is refused rather than followed in part.
    [[nodiscard]] std::optional<std::vector<CXCursor>> overriders_of(CXCursor method) const;

  private:
    std::unordered_map<std::string, std::vector<CXCursor>> overriders_;
    std::unordered_map<std::string, std::size_t> order_;
};

// Why a call dynamically dispatched on `method` may run a function no
// verification of this unit can see, or nothing when every function it may
// run is declared in this unit (SPEC.md TUBOUND-001, CLASS-016).
std::optional<std::string> open_dispatch(CXCursor method);

// Whether `method` is pure virtual and has no definition in this unit: its
// contract then describes its overrides and no body of its own.
bool abstract_member(CXCursor method);

struct Signature;

// Every override a call of virtual function `callee` may run in its place, by
// USR, when the call is dispatched on the object's dynamic type, and none when
// it names its target by qualification; or why the call is refused (SPEC.md
// CLASS-006, CLASS-014, CLASS-016, TRUST.md TCB-UNSAFE-004).
std::expected<std::vector<std::string>, std::string> dispatch_of(CXCursor call, CXCursor callee,
                                                                 const Signature& signature);

} // namespace cppl::clangbridge::detail
