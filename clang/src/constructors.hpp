#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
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

// A mem-initializer a constructor's definition writes for one of its class's
// own data members: the member, and the expression that initializes it.
struct MemberInitializer {
    CXCursor field = clang_getNullCursor();
    CXCursor value = clang_getNullCursor();
};

// What a constructor's definition consists of: its mem-initializers for data
// members, in the order written, and its body.
struct BaseInitializer {
    CXType type{};
    CXCursor value = clang_getNullCursor();
    bool value_initialized = false;
    std::optional<CXCursor> provided = std::nullopt;
};

struct ConstructorParts {
    std::vector<MemberInitializer> members;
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
    // A constructor call runs exactly once at this position. Each
    // pair maps its receiver parameter to a leaf of the enclosing object
    // and records whether the target guarantees that leaf initialized.
    std::optional<CXCursor> subobject_call = std::nullopt;
    std::vector<std::pair<std::size_t, bool>> receiver_embedding = {};
    // The receiver's leaves of a member of class type that takes a whole
    // value of its type, which `written` evaluates once.
    std::vector<std::size_t> whole = {};
    // The steps from the whole value `written` gives to the leaf's own
    // (AggregateLeaf::selected).
    std::vector<PlaceStep> selected = {};
    // Whether an exception leaving this step would run a destructor of
    // the program's, that of a base or a member already constructed.
    bool unwinds = false;
};

struct ConstructionPlan {
    std::vector<ConstructionStep> steps;
    std::vector<bool> initialized; // by receiver leaf
    std::optional<CXCursor> delegation;
};

// The parts of the constructor definition `definition`, or why one of them is
// not modeled: a base or delegating initializer, or a function-try-block.
std::expected<ConstructorParts, std::string> constructor_parts(CXCursor definition);

// Why `constructor`, marked verified, whose object is `receiver`, is not one
// this implementation verifies (SPEC.md CLASS-015), or nothing when it is.
std::optional<std::string> constructor_refusal(CXCursor constructor, const Receiver& receiver,
                                               const std::vector<Selection::Refinement>& known);

// Why the body of `destructor`, marked verified, is not one this implementation
// verifies for what it runs on the object it destroys (SPEC.md CLASS-015), or
// nothing when it is.
std::optional<std::string> destructor_refusal(CXCursor destructor);

// The construction `initializer` performs when it calls a constructor the
// program provides: `T t(a)`, `T t{a}`, `T t;` and `T t = T(a)`. Nothing for
// any other initializer, a copy or a move included.
std::optional<CXCursor> provided_construction(CXCursor initializer);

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
