#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
#include "signature.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// User-provided constructors (SPEC.md CONTRACT-011, CLASS-004, REFINEOBL-007,
// COVERAGE-055): what a verified constructor's definition runs, in the order
// C++ runs it, and the forms of construction this implementation refuses.
namespace cppl::clangbridge::detail {

// Whether `field` is declared with a default member initializer, and the
// constant such an initializer gives a scalar member of type `model`
// (value_initialization.cpp).
bool has_default_member_initializer(CXCursor field);
std::optional<std::int64_t> constant_member_initializer(CXCursor field, const Type& model);
// Exact resolved expression for a direct, non-bit-field scalar initializer.
// A braced single element is unwrapped, never confused with a bit-field width.
std::optional<CXCursor> default_member_expression(CXCursor field);

// The constructor call that initializes a base, a member or an element of one:
// the constructor C++ selects, and the expression that calls it. No expression
// calls the default constructor of a subobject nothing initializes, so there
// `construction` is null ([class.base.init], SPEC.md CLASS-004).
struct SubobjectCall {
    CXCursor constructor = clang_getNullCursor();
    CXCursor construction = clang_getNullCursor();
};

// How a constructor initializes one of its class's own data members: the
// member, and the expression a mem-initializer of its definition gives it. A
// member no mem-initializer names is listed only where a constructor the
// program provides runs on it: the one its default member initializer calls,
// which the class states, or its class's default constructor, which no
// expression calls.
struct MemberInitializer {
    CXCursor field = clang_getNullCursor();
    CXCursor value = clang_getNullCursor();
    std::optional<SubobjectCall> call = std::nullopt;
    bool in_class = false; // the class states `value`, where it declares the member
};

// How a constructor initializes a direct base: the base's specifier, and what a
// mem-initializer gives it. A base no mem-initializer names is listed only
// where its class's default constructor is one the program provides.
struct BaseInitializer {
    CXType type{};
    CXCursor value = clang_getNullCursor();
    bool value_initialized = false;
    std::optional<SubobjectCall> call = std::nullopt;
    CXCursor specifier = clang_getNullCursor();
};

// What a constructor's definition consists of: its mem-initializers, in the
// order written, the constructor calls C++ makes where it writes none, and its
// body, a block or a function-try-block (function_try.hpp).
struct ConstructorParts {
    std::vector<MemberInitializer> members;
    // What binds a reference member, which is no storage of the object
    // (bound_members.hpp, SPEC.md CLASS-044).
    std::vector<MemberInitializer> references = {};
    std::vector<BaseInitializer> bases;
    // A delegating initializer is a call on this exact object, not a local
    // temporary or an additional member initialization.
    std::optional<CXCursor> delegation;
    CXCursor body = clang_getNullCursor();
};

// What a constructor's definition initializes before its body, in the order C++
// runs it, and which places of its object its construction initializes
// (constructions.cpp, SPEC.md CLASS-004).
struct ConstructionStep {
    std::size_t leaf = 0;                     // the receiver leaf initialized
    CXCursor written = clang_getNullCursor(); // the value a mem-initializer evaluates
    std::optional<std::int64_t> constant;     // or the constant it is given
    CXCursor at = clang_getNullCursor();      // where the initialization stands
    // A constructor call runs exactly once at this position, the one an
    // initializer writes or C++ makes where none is written. Each
    // pair maps its receiver parameter to a leaf of the enclosing object
    // and records whether the target guarantees that leaf initialized.
    std::optional<SubobjectCall> subobject_call = std::nullopt;
    std::vector<std::pair<std::size_t, bool>> receiver_embedding = {};
    // The receiver's leaves of a member of class type that takes a whole
    // value of its type, which `written` evaluates once.
    std::vector<std::size_t> whole = {};
    // The steps from the whole value `written` gives to the leaf's own
    // (AggregateLeaf::selected).
    std::vector<PlaceStep> selected = {};
    // The pair or tuple `written` is one argument of (AggregateLeaf::beside).
    CXCursor beside = clang_getNullCursor();
    // Whether an exception leaving this step may find a part of the very base
    // or member it initializes constructed, whose destructor the program
    // provides and C++ then runs ([except.ctor]).
    bool partial = false;
};

// A base, a member or an element of one whose destruction runs a destructor of
// the program's, once it is constructed: the specifier or the field declaring
// it, the path of the object where it is a member or an element, and the number
// of steps after which it is complete, which an exception leaving any later one
// destroys (SPEC.md CLASS-004, CLASS-020).
struct ConstructedPart {
    CXCursor declared = clang_getNullCursor();
    std::vector<PlaceStep> object;
    std::size_t after = 0;
};

struct ConstructionPlan {
    std::vector<ConstructionStep> steps;
    std::vector<ConstructedPart> parts; // in the order C++ constructs them
    std::vector<bool> initialized;      // by receiver leaf
    std::optional<CXCursor> delegation;
};

// The parts of the constructor definition `definition`, or why one of them is
// not modeled.
std::expected<ConstructorParts, std::string> constructor_parts(CXCursor definition);

// The constructor C++ calls on an object of class type `record` that nothing
// initializes, where the program provides it ([dcl.init.general],
// [over.match.ctor]): the one constructor of the class callable without an
// argument. Nothing where C++ supplies it, or where overload resolution is not
// decided by there being only one.
std::optional<CXCursor> default_constructor_of(CXType record);

// The constructors the constructor definition `definition` runs that no
// expression in it calls: the default constructors of the bases and members
// nothing initializes.
std::vector<CXCursor> implicit_constructors(CXCursor definition);

// Why `constructor`, marked verified, whose object is `receiver`, is not one
// this implementation verifies (SPEC.md CLASS-015), or nothing when it is.
std::optional<std::string> constructor_refusal(CXCursor constructor, const Receiver& receiver,
                                               const RefinementScope& known);

// Why the body of `destructor`, marked verified, is not one this implementation
// verifies for what it runs on the object it destroys (SPEC.md CLASS-015), or
// nothing when it is.
std::optional<std::string> destructor_refusal(CXCursor destructor);

// The construction `initializer` performs when it calls a constructor the
// program provides: `T t(a)`, `T t{a}`, `T t;` and `T t = T(a)`. Nothing for
// any other initializer, a copy or a move included.
std::optional<CXCursor> provided_construction(CXCursor initializer);

// A local can also run a verified copy or move. Only this call path
// accounts for the complete source object and its post-state.
std::optional<CXCursor> local_construction(CXCursor initializer, const Signature& signature);

// The place of the member `cursor` selects from a temporary such a construction
// made as a step of its own, `T(a).m` (constructed_objects.cpp).
std::optional<std::size_t> made_member(CXCursor cursor, const Locals& locals);

// Whether `constructor` takes a parameter by reference to const that its unsafe
// code may write through (constructed_objects.cpp, TRUST.md TCB-UNSAFE-004).
bool writes_read_only_parameter(UnsafeEffects* effects, CXCursor constructor);

// Whether the object reference parameter `parameter` of a constructor of
// `record` designates shares no storage with the object the constructor runs
// on. A parameter designates an object holding a value, no member of the object
// constructed holds one on the constructor's entry, and C++ lets no caller name
// one before then ([class.cdtor], TRUST.md TCB-OBJ-011). A type the bytes of any
// object may be read as, and one whose objects may hold a `record`, whose other
// members a caller constructing it may read, are not kept apart.
bool designates_apart(CXCursor parameter, CXType record);

} // namespace cppl::clangbridge::detail
