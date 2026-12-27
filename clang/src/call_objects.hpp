#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <vector>

// The object a member function call is made on (call_objects.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

// A constant local function pointer whose only possible target is known.
std::optional<CXCursor> fixed_function_target(CXCursor declaration);
CXCursor resolved_callee(CXCursor call);

// CONTRACTCOMP-012. A direct, type-preserving return of the sole
// reference parameter. A retained result needs the caller's live place.
bool returns_const_parameter(CXCursor definition);
std::optional<std::size_t> returned_parameter_place(CXCursor initializer, CXType destination, const Locals& locals,
                                                    const Signature& signature);

// The object a member function call is made on, as a place the caller can form
// (SPEC.md CLASS-011): the declaration it is rooted in -- the class of the
// caller's own implicit object, for `this`, and the pointer, for an object a
// pointer designates -- and the path of members and elements from there to
// the object.
struct CallObject {
    CXCursor declaration = clang_getNullCursor();
    std::vector<PlaceStep> path;
    bool receiver = false;
    // The object is the one pointer `declaration` designates, `p->f()` or
    // `(*p).f()`: its places are dereference places, reached only under the
    // capability the contract states for the pointer (SPEC.md VERIFIED-038).
    bool through_pointer = false;
    // When the callee is declared in a base, maps its top-level fields to
    // the original object's field positions. Absent is the identity map.
    std::optional<std::vector<std::size_t>> base_fields = std::nullopt;
    // How the call names the object, where it names one: `path` is its path.
    ResolvedAccess access = {};
};

[[nodiscard]] std::optional<std::vector<PlaceStep>> receiver_path(const CallObject& object,
                                                                  const std::vector<PlaceStep>& leaf);

bool declared_in_std(CXCursor function);

bool library_record(CXCursor record);

// Whether `record` is the closure type of a lambda, which Clang names by
// where the lambda stands rather than by a name of its own.
bool closure_record(CXCursor record);

bool calls_through_member_pointer(CXCursor call);

// The expression naming the object of the member access `access`, null where it
// is made on the implicit object without naming it; nothing where what names
// the object is not told apart from an explicit template argument.
std::optional<CXCursor> accessed_object(CXCursor access);

// Whether the member access `access` is made on the implicit object without
// naming it, `m` or `Base::m`, or is not shown to name another.
bool names_no_object(CXCursor access);

bool operator_form(CXCursor call, CXCursor callee);

bool static_operator_form(CXCursor call, CXCursor callee);

CXCursor call_argument(CXCursor call, CXCursor callee, unsigned parameter);

int call_argument_count(CXCursor call, CXCursor callee);

std::optional<std::string> unmodeled_operator(CXCursor call, CXCursor callee);

bool is_prvalue(CXCursor expression);

CXCursor designated_object(CXCursor expression);

std::expected<CallObject, std::string> call_object(CXCursor call, CXCursor callee);

std::optional<std::size_t> object_place(const Locals& locals, const Signature& signature, const CallObject& object,
                                        const std::vector<PlaceStep>& path);

Expr receiver_argument(const CallObject& object, const std::vector<PlaceStep>& path, const ReceiverLeaf& leaf,
                       const Signature& signature, const Locals& locals, CXCursor at);

} // namespace cppl::clangbridge::detail
