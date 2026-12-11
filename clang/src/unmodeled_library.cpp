#include "unmodeled_library.hpp"

#include "places.hpp"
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
// CONCUR-003).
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
// puts them in. A member of one belongs to its family.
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
});

// Namespaces nested in std, every declaration of which is one family.
constexpr auto kNamespaces = std::to_array<Family>({
    {.name = "this_thread", .what = "an operation of the calling thread", .rule = "STDOBL-034", .concurrent = true},
});

constexpr Family kAtomicOperation{
    .name = "atomic_", .what = "an atomic operation", .rule = "STDOBL-030", .concurrent = true};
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
    const auto* entity = std::ranges::find(kEntities, name, &Family::name);
    if (entity != kEntities.end()) {
        return entity;
    }
    if (name.starts_with(kAtomicOperation.name)) {
        return &kAtomicOperation;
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
    for (CXCursor scope = declaration; scopes.size() < kMaxScopes; scope = clang_getCursorSemanticParent(scope)) {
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
        const auto* found = std::ranges::find(kNamespaces, top, &Family::name);
        family = found == kNamespaces.end() ? nullptr : found;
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

struct Scan {
    const std::string* prefix = nullptr;
    std::optional<std::string> refusal;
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
    if (const std::optional<Use> use = use_of(cursor)) {
        scan.refusal = refusal_of(*use, cursor);
        return CXChildVisit_Break;
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::optional<std::string> unmodeled_library_use(CXCursor body, const std::string& prefix) {
    Scan scan{.prefix = &prefix};
    clang_visitChildren(body, visit, &scan);
    return scan.refusal;
}

} // namespace cppl::clangbridge::detail
