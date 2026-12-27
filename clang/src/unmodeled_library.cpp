#include "unmodeled_library.hpp"

#include "cppl/source/representation.hpp"
#include "implementation_entities.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "smart_pointers.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// The standard library facilities a verified body may not use (SPEC.md 34,
// Annex Y). Each is refused by name where the body uses it, rather than by
// whichever part of its implementation the lowering first fails to model: a
// base subobject, a destructor, a callee that is not pure. Concurrency has no
// model at all, so no claim is made over a body that touches it (SPEC.md
// CONCUR-003); the other families are ones this implementation has no model of
// yet, and a use of one fails closed (SPEC.md STDMODEL-001, FAILCLOSED-004).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

struct Family {
    std::string_view name;
    std::string_view what;
    std::string_view rule;
    bool concurrent = false;
};

// Declared in namespace std, through whatever inline namespaces a library
// puts them in. A member of one belongs to its family, so a member function
// named like an algorithm is not taken for one.
constexpr auto kEntities = std::to_array<Family>({
    {.name = "atomic", .what = "an atomic object", .rule = "STDOBL-030", .concurrent = true},
    {.name = "atomic_ref", .what = "an atomic reference", .rule = "STDOBL-030", .concurrent = true},
    {.name = "atomic_flag", .what = "an atomic flag", .rule = "STDOBL-030", .concurrent = true},
    {.name = "kill_dependency", .what = "an atomic operation", .rule = "STDOBL-030", .concurrent = true},
    {.name = "mutex", .what = "a mutex", .rule = "STDOBL-031", .concurrent = true},
    {.name = "recursive_mutex", .what = "a mutex", .rule = "STDOBL-031", .concurrent = true},
    {.name = "timed_mutex", .what = "a mutex", .rule = "STDOBL-031", .concurrent = true},
    {.name = "recursive_timed_mutex", .what = "a mutex", .rule = "STDOBL-031", .concurrent = true},
    {.name = "lock_guard", .what = "a lock", .rule = "STDOBL-031", .concurrent = true},
    {.name = "unique_lock", .what = "a lock", .rule = "STDOBL-031", .concurrent = true},
    {.name = "scoped_lock", .what = "a lock", .rule = "STDOBL-031", .concurrent = true},
    {.name = "lock", .what = "a locking operation", .rule = "STDOBL-031", .concurrent = true},
    {.name = "try_lock", .what = "a locking operation", .rule = "STDOBL-031", .concurrent = true},
    {.name = "once_flag", .what = "a one-time initialization flag", .rule = "STDOBL-031", .concurrent = true},
    {.name = "call_once", .what = "a one-time initialization", .rule = "STDOBL-031", .concurrent = true},
    {.name = "shared_mutex", .what = "a shared mutex", .rule = "STDOBL-032", .concurrent = true},
    {.name = "shared_timed_mutex", .what = "a shared mutex", .rule = "STDOBL-032", .concurrent = true},
    {.name = "shared_lock", .what = "a shared lock", .rule = "STDOBL-032", .concurrent = true},
    {.name = "condition_variable", .what = "a condition variable", .rule = "STDOBL-033", .concurrent = true},
    {.name = "condition_variable_any", .what = "a condition variable", .rule = "STDOBL-033", .concurrent = true},
    {.name = "notify_all_at_thread_exit", .what = "a condition notification", .rule = "STDOBL-033", .concurrent = true},
    {.name = "counting_semaphore", .what = "a semaphore", .rule = "COVERAGE-100", .concurrent = true},
    {.name = "latch", .what = "a latch", .rule = "COVERAGE-100", .concurrent = true},
    {.name = "barrier", .what = "a barrier", .rule = "COVERAGE-100", .concurrent = true},
    {.name = "thread", .what = "a thread", .rule = "STDOBL-034", .concurrent = true},
    {.name = "jthread", .what = "a joining thread", .rule = "STDOBL-035", .concurrent = true},
    {.name = "stop_token", .what = "a stop token", .rule = "STDOBL-035", .concurrent = true},
    {.name = "stop_source", .what = "a stop source", .rule = "STDOBL-035", .concurrent = true},
    {.name = "stop_callback", .what = "a stop callback", .rule = "STDOBL-035", .concurrent = true},
    {.name = "future", .what = "an asynchronous result", .rule = "STDOBL-036", .concurrent = true},
    {.name = "shared_future", .what = "an asynchronous result", .rule = "STDOBL-036", .concurrent = true},
    {.name = "async", .what = "an asynchronous call", .rule = "STDOBL-036", .concurrent = true},
    {.name = "promise", .what = "an asynchronous producer", .rule = "STDOBL-037", .concurrent = true},
    {.name = "packaged_task", .what = "an asynchronous producer", .rule = "STDOBL-037", .concurrent = true},
    {.name = "deque", .what = "a segmented dynamic sequence", .rule = "STDOBL-002"},
    {.name = "list", .what = "a linked sequence", .rule = "STDOBL-003"},
    {.name = "forward_list", .what = "a singly linked sequence", .rule = "STDOBL-004"},
    {.name = "map", .what = "an ordered associative map", .rule = "STDOBL-005"},
    {.name = "multimap", .what = "an ordered multi-map", .rule = "STDOBL-006"},
    {.name = "set", .what = "an ordered associative set", .rule = "STDOBL-007"},
    {.name = "multiset", .what = "an ordered multi-set", .rule = "STDOBL-008"},
    {.name = "unordered_map", .what = "a hashed associative map", .rule = "STDOBL-009"},
    {.name = "unordered_multimap", .what = "a hashed associative map", .rule = "STDOBL-009"},
    {.name = "unordered_set", .what = "a hashed set", .rule = "STDOBL-010"},
    {.name = "unordered_multiset", .what = "a hashed set", .rule = "STDOBL-010"},
    {.name = "stack", .what = "a container adaptor", .rule = "STDOBL-011"},
    {.name = "queue", .what = "a container adaptor", .rule = "STDOBL-012"},
    {.name = "priority_queue", .what = "a heap adaptor", .rule = "STDOBL-013"},
    {.name = "mdspan", .what = "a non-owning multidimensional view", .rule = "STDOBL-016"},
    {.name = "basic_string_view", .what = "a non-owning character view", .rule = "STDOBL-018"},
    {.name = "unique_ptr", .what = "a unique owning pointer", .rule = "STDOBL-024"},
    {.name = "shared_ptr", .what = "a shared owning pointer", .rule = "STDOBL-025"},
    {.name = "weak_ptr", .what = "a non-owning shared observer", .rule = "STDOBL-026"},
    {.name = "function", .what = "a type-erased callable", .rule = "STDOBL-027"},
    {.name = "move_only_function", .what = "a move-only type-erased callable", .rule = "STDOBL-028"},
    {.name = "reference_wrapper", .what = "a reference-like wrapper", .rule = "STDOBL-029"},
});

// Namespaces nested in std, every declaration of which is one family.
constexpr auto kNamespaces = std::to_array<Family>({
    {.name = "this_thread", .what = "an operation of the calling thread", .rule = "STDOBL-034", .concurrent = true},
    {.name = "filesystem", .what = "a filesystem facility", .rule = "STDOBL-038"},
    {.name = "chrono", .what = "a clock, duration or time point", .rule = "STDOBL-039"},
    {.name = "pmr", .what = "a memory resource", .rule = "STDOBL-041"},
    {.name = "ranges", .what = "a ranges library facility", .rule = "STDOBL-042"},
});

constexpr Family kAtomicOperation{
    .name = "atomic_", .what = "an atomic operation", .rule = "STDOBL-030", .concurrent = true};
constexpr Family kAlgorithm{.name = "", .what = "a standard algorithm", .rule = "STDOBL-043"};

// The algorithms of <algorithm> and <numeric>. `move` and `swap` are not
// among them: the utilities of those names are modeled, or refused as calls.
constexpr auto kAlgorithms = std::to_array<std::string_view>({
    "accumulate",
    "adjacent_difference",
    "adjacent_find",
    "all_of",
    "any_of",
    "binary_search",
    "clamp",
    "copy",
    "copy_backward",
    "copy_if",
    "copy_n",
    "count",
    "count_if",
    "equal",
    "equal_range",
    "exclusive_scan",
    "fill",
    "fill_n",
    "find",
    "find_end",
    "find_first_of",
    "find_if",
    "find_if_not",
    "for_each",
    "for_each_n",
    "gcd",
    "generate",
    "generate_n",
    "includes",
    "inclusive_scan",
    "inner_product",
    "inplace_merge",
    "iota",
    "is_heap",
    "is_partitioned",
    "is_permutation",
    "is_sorted",
    "is_sorted_until",
    "lcm",
    "lexicographical_compare",
    "lower_bound",
    "make_heap",
    "max",
    "max_element",
    "merge",
    "midpoint",
    "min",
    "min_element",
    "minmax",
    "minmax_element",
    "mismatch",
    "move_backward",
    "next_permutation",
    "none_of",
    "nth_element",
    "partial_sort",
    "partial_sort_copy",
    "partial_sum",
    "partition",
    "partition_copy",
    "partition_point",
    "pop_heap",
    "prev_permutation",
    "push_heap",
    "reduce",
    "remove",
    "remove_copy",
    "remove_if",
    "replace",
    "replace_copy",
    "replace_if",
    "reverse",
    "reverse_copy",
    "rotate",
    "rotate_copy",
    "sample",
    "search",
    "search_n",
    "set_difference",
    "set_intersection",
    "set_symmetric_difference",
    "set_union",
    "shift_left",
    "shift_right",
    "shuffle",
    "sort",
    "sort_heap",
    "stable_partition",
    "stable_sort",
    "swap_ranges",
    "transform",
    "transform_exclusive_scan",
    "transform_inclusive_scan",
    "transform_reduce",
    "unique",
    "unique_copy",
    "upper_bound",
});

// How far out a declaration's scopes are followed, and how many layers of
// reference, pointer and array a type is looked through.
constexpr std::size_t kMaxScopes = 64;
constexpr unsigned kMaxLayers = 32;

struct Use {
    std::string spelling;
    const Family* family = nullptr;
};

// The name a scope is declared with; a specialization's is its template's.
std::string name_of(CXCursor scope) {
    const CXCursor primary = clang_getSpecializedCursorTemplate(scope);
    return take(clang_getCursorSpelling(clang_Cursor_isNull(primary) != 0 ? scope : primary));
}

const Family* entity_family(const std::string& name) {
    const auto entity = std::ranges::find(kEntities, name, &Family::name);
    if (entity != kEntities.end()) {
        return &*entity;
    }
    if (name.starts_with(kAtomicOperation.name)) {
        return &kAtomicOperation;
    }
    if (std::ranges::find(kAlgorithms, name) != kAlgorithms.end()) {
        return &kAlgorithm;
    }
    return nullptr;
}

// The family `declaration` belongs to, with the name it is spelled by from
// namespace std, when it is one of them.
std::optional<Use> family_of(CXCursor declaration) {
    if (clang_Cursor_isNull(declaration) != 0 || clang_isInvalid(clang_getCursorKind(declaration)) != 0) {
        return std::nullopt;
    }
    std::vector<CXCursor> scopes;
    for (CXCursor scope = declaration; scopes.size() < kMaxScopes; scope = bridge::enclosing_scope(scope)) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind == CXCursor_TranslationUnit || clang_isInvalid(kind) != 0) {
            break;
        }
        scopes.push_back(scope);
    }
    if (scopes.empty() || clang_getCursorKind(scopes.back()) != CXCursor_Namespace ||
        take(clang_getCursorSpelling(scopes.back())) != "std") {
        return std::nullopt;
    }
    std::vector<CXCursor> path;
    for (auto scope = scopes.rbegin() + 1; scope != scopes.rend(); ++scope) {
        if (clang_getCursorKind(*scope) != CXCursor_Namespace || clang_Cursor_isInlineNamespace(*scope) == 0) {
            path.push_back(*scope);
        }
    }
    if (path.empty()) {
        return std::nullopt;
    }
    const std::string top = name_of(path.front());
    const Family* family = nullptr;
    if (clang_getCursorKind(path.front()) == CXCursor_Namespace) {
        const auto found = std::ranges::find(kNamespaces, top, &Family::name);
        family = found == kNamespaces.end() ? nullptr : &*found;
    } else {
        family = entity_family(top);
    }
    if (family == nullptr) {
        return std::nullopt;
    }
    // Spelled as far as the first name that is not a namespace, and never by
    // a name reserved to the implementation, such as a ranges algorithm's
    // function object type.
    Use use{.spelling = "std", .family = family};
    for (const CXCursor scope : path) {
        const std::string name = name_of(scope);
        if (name.empty() || name.starts_with('_')) {
            break;
        }
        use.spelling += "::" + name;
        if (clang_getCursorKind(scope) != CXCursor_Namespace) {
            break;
        }
    }
    return use;
}

// What `type` is made of once references, pointers and arrays are looked
// through.
CXType innermost(CXType type) {
    for (unsigned layer = 0; layer < kMaxLayers; ++layer) {
        type = clang_getCanonicalType(type);
        switch (type.kind) {
            case CXType_LValueReference:
            case CXType_RValueReference:
            case CXType_Pointer:
                type = clang_getPointeeType(type);
                break;
            case CXType_ConstantArray:
            case CXType_IncompleteArray:
            case CXType_VariableArray:
            case CXType_DependentSizedArray:
                type = clang_getArrayElementType(type);
                break;
            default:
                return type;
        }
    }
    return type;
}

// The family a cursor uses: through the type of what it declares or
// evaluates, or through the declaration it names.
std::optional<Use> use_of(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const bool expression = clang_isExpression(kind) != 0;
    if (expression || clang_isDeclaration(kind) != 0) {
        if (auto use = family_of(clang_getTypeDeclaration(innermost(clang_getCursorType(cursor))))) {
            return use;
        }
    }
    if (kind == CXCursor_OverloadedDeclRef) {
        for (unsigned index = 0; index < clang_getNumOverloadedDecls(cursor); ++index) {
            if (auto use = family_of(clang_getOverloadedDecl(cursor, index))) {
                return use;
            }
        }
        return std::nullopt;
    }
    if (expression || clang_isReference(kind) != 0) {
        return family_of(clang_getCursorReferenced(cursor));
    }
    return std::nullopt;
}

// STDMODEL-028, STDOBL-018. Only the by-value parameter and observations of that
// same view have a storage model. Keep the whole-body refusal for other
// uses, including a member in a branch which cannot be reached.
bool character_view_use(CXCursor cursor) {
    if (!clang_isExpression(clang_getCursorKind(cursor)))
        return false;
    const auto target = clang_getCursorReferenced(cursor);
    const auto kind = clang_getCursorKind(target);
    if (kind == CXCursor_ParmDecl)
        return library_kind(clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(target)))) ==
               source::RepresentationKind::StringView;
    if ((kind != CXCursor_CXXMethod && kind != CXCursor_Constructor) || !library_entity(target) ||
        library_kind(clang_getCursorSemanticParent(target)) != source::RepresentationKind::StringView)
        return false;
    if (kind == CXCursor_Constructor)
        return clang_CXXConstructor_isCopyConstructor(target);
    const auto name = take(clang_getCursorSpelling(target));
    return name == "size" || name == "length" || name == "empty" || name == "operator[]" || name == "front" ||
           name == "back" || name == "remove_prefix";
}

struct Scan {
    const std::string* prefix = nullptr;
    CXCursor body = clang_getNullCursor();
    std::optional<bool> closed_owners = std::nullopt;
    std::optional<bool> observes_owners = std::nullopt;
    std::optional<std::string> refusal = std::nullopt;
};

std::string refusal_of(const Use& use, CXCursor at) {
    std::string reason = "it uses '" + use.spelling + "' at line " +
                         std::to_string(presumed_location(clang_getCursorLocation(at)).line) + ", " +
                         std::string(use.family->what) + " (SPEC.md " + std::string(use.family->rule) + ")";
    if (use.family->concurrent) {
        return reason + ", and verified code has no model of concurrent execution: no claim is made over threads, "
                        "atomics, locks or the storage they share (SPEC.md CONCUR-003)";
    }
    return reason + ", which this implementation does not model";
}

CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    // Code an unsafe block holds is not verified code (SPEC.md 26).
    if (unsafe_marker_of(cursor, *scan.prefix).has_value()) {
        return CXChildVisit_Continue;
    }
    // A modeled call names the function it is a model of, and is searched
    // only in its arguments. libclang reports the callee as what an implicit
    // conversion or parentheses around a call refer to, so those are looked
    // through to the call.
    if (const std::optional<ValueCall> modeled = value_call(bridge::strip_parens(cursor))) {
        for (const CXCursor argument : modeled->arguments) {
            if (visit(argument, cursor, data) == CXChildVisit_Recurse) {
                clang_visitChildren(argument, visit, data);
            }
            if (scan.refusal.has_value()) {
                return CXChildVisit_Break;
            }
        }
        return CXChildVisit_Continue;
    }
    if (const std::optional<Use> use = use_of(cursor)) {
        const auto family = use->family->name;
        if (family == "basic_string_view" && character_view_use(cursor))
            return CXChildVisit_Recurse;
        if (family == "unique_ptr") {
            if (!scan.observes_owners)
                scan.observes_owners = owner_observations_only(scan.body);
            if (*scan.observes_owners)
                return CXChildVisit_Recurse;
        }
        if (family == "unique_ptr" || family == "shared_ptr" || family == "weak_ptr") {
            if (!scan.closed_owners)
                scan.closed_owners = closed_owner_body(scan.body);
            if (*scan.closed_owners)
                return CXChildVisit_Recurse;
        }
        scan.refusal = refusal_of(*use, cursor);
        return CXChildVisit_Break;
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::optional<std::string> unmodeled_library_use(CXCursor body, const std::string& prefix, bool* closed_owners) {
    Scan scan{.prefix = &prefix, .body = body};
    clang_visitChildren(body, visit, &scan);
    if (closed_owners != nullptr)
        *closed_owners = !scan.refusal && scan.closed_owners.value_or(false);
    return scan.refusal;
}

} // namespace cppl::clangbridge::detail
