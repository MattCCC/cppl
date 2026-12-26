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

bool declared_final(CXCursor cursor);

// The functions `method` directly overrides, as Clang resolved them: declared
// `override`, `final` or neither (SPEC.md CLASS-014). A destructor overrides
// `overridden_destructors` of its class.
std::vector<CXCursor> overridden_of(CXCursor method);

// The virtual destructors the program provides that the destructor of class
// `record` overrides, whether or not the program provides it too: each direct
// base's, or, where a base's is the one C++ generates, which runs those of its
// own bases and members alone, the ones that one overrides in turn.
std::vector<CXCursor> overridden_destructors(CXCursor record);

// Every virtual member function of the unit, by USR, with the functions that
// directly override it. Built once from every declaration the unit holds, a
// class local to a function body included, so what a call may dispatch to is
// read from Clang's resolution of each override, never from a spelling
// (SPEC.md CLASS-006, CLASS-016).
class DispatchIndex {
  public:
    DispatchIndex(CXIndex index, CXTranslationUnit unit);

    [[nodiscard]] bool complete() const {
        return complete_;
    }

    // Every virtual member function of the unit, each once by its canonical
    // declaration, in the order the unit declares them.
    [[nodiscard]] const std::vector<CXCursor>& methods() const {
        return methods_;
    }

    // Every class of the program whose destructor is the one C++ generates,
    // overrides one the program provides and runs another beside it, a
    // member's or another base's: no contract states what it requires (SPEC.md
    // CLASS-017, CLASS-020).
    [[nodiscard]] const std::vector<CXCursor>& widening_destructors() const {
        return widening_destructors_;
    }

    // Every override of `method` in the unit, transitively, each once, in the
    // order the unit declares them; nothing for a hierarchy past the bound
    // the bridge follows, which is refused rather than followed in part.
    [[nodiscard]] std::optional<std::vector<CXCursor>> overriders_of(CXCursor method) const;

    // Why a specialization of a class template of the program may override
    // `method` where no declaration of the unit shows it, or nothing: a
    // template deriving from a base its arguments may name, or from one
    // deriving from `method`'s class, and declaring a member of its name. Clang
    // resolves the overrides of an instantiation only, and an implicit one is
    // no declaration the unit holds. A template of the implementation's
    // standard library is trusted to override no function of the program
    // (TRUST.md TCB-DISPATCH-002).
    [[nodiscard]] std::optional<std::string> templated_override(CXCursor method) const;

  private:
    bool complete_ = false;
    bool imports_ = false;
    struct Template {
        std::string name;
        std::vector<std::string> members;
        std::vector<CXType> bases;
    };

    std::vector<CXCursor> methods_;
    std::vector<CXCursor> widening_destructors_;
    std::unordered_map<std::string, std::vector<CXCursor>> overriders_;
    std::unordered_map<std::string, std::size_t> order_;
    std::vector<Template> templates_;
};

// Why a call dynamically dispatched on `method` may run a function no
// verification of this unit can see, or nothing when every function it may
// run is declared in this unit (SPEC.md TUBOUND-001, CLASS-016).
std::optional<std::string> open_dispatch(CXCursor method);

// Whether `method` is pure virtual and has no definition in this unit: its
// contract then describes its overrides and no body of its own.
bool abstract_member(CXCursor method);

// Whether `call`, a call of `callee`, runs the override that the dynamic type of
// its object selects. Of a virtual function every call does but one that names
// it by a member access with its class, `b.Base::f()` ([class.virtual]): one
// written as an operator, `b(x)` or `b[i]`, does too, and so does one whose form
// is not known here.
bool dispatched_dynamically(CXCursor call, CXCursor callee);

struct Signature;

// Every override a call of virtual function `callee` may run in its place, by
// USR, when the call is dispatched on the object's dynamic type, and none when
// it names its target by qualification; or why the call is refused (SPEC.md
// CLASS-006, CLASS-014, CLASS-016, TRUST.md TCB-UNSAFE-004).
std::expected<std::vector<std::string>, std::string> dispatch_of(CXCursor call, CXCursor callee,
                                                                 const Signature& signature);

} // namespace cppl::clangbridge::detail
