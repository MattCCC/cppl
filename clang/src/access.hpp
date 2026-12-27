#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// How an access names storage (access.cpp, where each is documented).
namespace cppl::clangbridge::detail {

Place place_of(const Locals& locals, std::size_t entry);

CXType reference_value_type(CXType written);

bool grants_write(CXType designated);

bool has_mutable_member(CXType type);

bool may_write_object(CXCursor method);

source::ParameterPassing passing_of(CXType written);

bool reads_by_const_reference(CXType written);

// Defined beside the effects of a call (effect_calls.cpp).
bool reads_receiver_only(CXCursor callee);
source::ParameterPassing passing_at(CXCursor callee, CXCursor parameter);
bool writes_through_argument(CXCursor callee, CXCursor parameter);

bool may_write_through(CXType written);

bool designates_storage(CXType written);

bool generation_current(const Locals& locals, const Local& entry);

std::optional<std::size_t> find_binding(const Locals& locals, CXCursor declaration,
                                        const std::vector<PlaceStep>& path = {},
                                        const std::vector<Expr>* index_terms = nullptr);

std::optional<std::string> stale_borrow(const Locals& locals, std::size_t binding);

std::optional<std::size_t> find_local(const Locals& locals, CXCursor declaration,
                                      const std::vector<PlaceStep>& path = {},
                                      const std::vector<Expr>* index_terms = nullptr);

CXCursor enclosing_record(CXCursor member);
std::optional<CXCursor> implicit_object_class(CXCursor at, CXCursor member);

std::optional<std::uint32_t> constant_index_of(CXCursor subscript);

std::optional<std::uint32_t> field_index_of(CXCursor field);
std::optional<std::uint32_t> field_index_of(CXCursor field, CXCursor object);

std::optional<CXCursor> this_record(CXCursor cursor);
// Strip only a resolved, uniquely embedded implicit base conversion.
CXCursor original_base_object(CXCursor cursor);
std::optional<CXCursor> original_this_record(CXCursor cursor);

std::optional<ResolvedAccess> resolve_access(CXCursor cursor);

// The number of elements of `array`, where its type states one.
std::optional<std::uint64_t> element_count(CXType array);

// The array a range-based `for` iterates, where `cursor` is the element it
// initializes its loop variable from, `*__begin`: the hidden variable that
// walks it, and the expression naming it (range_elements.cpp).
struct IteratedArray {
    CXCursor iterator = clang_getNullCursor();
    CXCursor range = clang_getNullCursor();
    std::uint64_t extent = 0;
};

std::optional<IteratedArray> iterated_array(CXCursor cursor);

// Whether `variable` is one C++ declares for a range-based `for`, which holds
// what the loop walks under a name no program may declare.
bool hidden_loop_variable(CXCursor variable);

// An access to the object a call returns a reference to, or a pointer to: the
// call, and the members and elements selected of that object, outermost first.
struct CallAccess {
    CXCursor call = clang_getNullCursor();
    std::vector<PlaceStep> path;
    bool through_pointer = false; // the call returns a pointer, and `->` follows
};

std::optional<CallAccess> call_access(CXCursor cursor);

// The object a reference local of class or array type is another name for: the
// expression that names it, and the storage that expression resolves to, whose
// indices that are terms had their values where the reference was bound and are
// each given as the reference itself (`index_terms`).
struct BoundObject {
    CXCursor named = clang_getNullCursor();
    ResolvedAccess access;

    // Whether a value selects the object: the index of an element, or a pointer.
    [[nodiscard]] bool selected() const {
        return access.dereferenced || !access.symbolic_indices.empty();
    }
};

std::optional<BoundObject> bound_object(CXCursor declaration);

// The expression naming the object `cursor` does, where `cursor` is the name
// of a reference local to an object no value selects; `cursor` itself otherwise.
CXCursor referenced_object(CXCursor cursor);

// Whether `cursor` selects an element of a vector, a string or a span on the
// way to the object it names.
bool selects_sequence_element(CXCursor cursor);

bool same_term(const Expr& lhs, const Expr& rhs);
bool same_terms(const std::vector<Expr>& lhs, const std::vector<Expr>& rhs);

// Whether `index`, one of an access, is the one a reference was bound at, given
// as that reference.
bool fixed_index(CXCursor index);

// The value each index of `access` that is a term has here, in step order, or
// had where the reference it is named through was bound.
std::vector<Expr> index_terms(const ResolvedAccess& access, const Signature& signature, const Locals& locals);

std::optional<std::size_t> find_deref(const Locals& locals, std::size_t pointer, std::uint32_t version,
                                      const std::vector<PlaceStep>& path, const std::vector<Expr>& index_terms);

std::optional<std::size_t> tracked_place(CXCursor cursor, const Locals& locals, const Signature& signature);

std::optional<std::pair<std::size_t, std::uint32_t>> pointer_root(const Locals& locals,
                                                                  const std::vector<CXCursor>& parameters,
                                                                  CXCursor pointer);

std::optional<std::size_t> pointee_place(const Locals& locals, const std::vector<CXCursor>& parameters,
                                         CXCursor pointer, const std::vector<PlaceStep>& path,
                                         const std::vector<Expr>& index_terms);

Expr read_place(const Locals& locals, std::size_t entry, CXCursor at);
Expr carried_value(const Locals& locals, std::size_t entry, CXCursor at);
Type boolean_type();
// A place a symbolic element place may be: its entry, and the position each
// index that is a term has where it is that one.
struct Selectable {
    std::size_t entry = 0;
    std::vector<std::uint32_t> positions;
};

std::vector<Selectable> selectable_elements(const Locals& locals, const Local& element);
bool selects_unassigned(const Locals& locals, const Local& element);
Expr selects(const Local& element, const std::vector<std::uint32_t>& positions, CXCursor at);
std::optional<Expr> selected_value(const Locals& locals, const Local& element,
                                   const std::vector<std::uint64_t>& extents, std::uint32_t floor, CXCursor at);
std::optional<Expr> stored_value(const Locals& locals, std::size_t written, std::uint32_t version, std::size_t reached,
                                 std::uint32_t floor, CXCursor at);
Expr assigned_value(const Locals& locals, std::size_t entry, CXCursor at);
Expr boolean_literal(bool value, CXCursor at);

} // namespace cppl::clangbridge::detail
