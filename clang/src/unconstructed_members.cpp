#include "unconstructed_members.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

// Whether an object of class `record` is polymorphic: its class or a base of
// it, at any depth, declares a virtual function ([class.virtual]).
bool polymorphic(CXType record, unsigned depth) {
    if (depth > kMaxPlaceDepth) {
        return true;
    }
    const CXType type = clang_getCanonicalType(record);
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    if (std::ranges::any_of(bridge::class_members(definition), [](CXCursor member) {
            const CXCursorKind kind = clang_getCursorKind(member);
            return (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction) &&
                   clang_CXXMethod_isVirtual(member) != 0;
        })) {
        return true;
    }
    std::vector<CXType> bases;
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));
            return CXVisit_Continue;
        },
        &bases);
    return std::ranges::any_of(bases, [&](CXType base) { return polymorphic(base, depth + 1); });
}

// Why `callee` may not be handed base `base` of the object under construction
// here: the first member of that object no write is known to have reached.
std::optional<std::string> unassigned_for_override(CXType base, CXCursor callee, const Signature& signature,
                                                   const Locals& locals) {
    if (!signature.own_dynamic_type || !signature.receiver.has_value() || !polymorphic(base, 0)) {
        return std::nullopt;
    }
    const auto unassigned = std::ranges::find_if(locals, [&](const Local& local) {
        return !local.assigned && !local.tracks_initialization &&
               clang_equalCursors(local.declaration, signature.receiver->record) != 0;
    });
    if (unassigned == locals.end()) {
        return std::nullopt;
    }
    return "'" + qualified_name_of(callee) + "' is handed the object under construction as its base '" +
           take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(base)))) + "' while '" +
           unassigned->spelling +
           "' is not known to hold a value: a virtual call made on that base runs the override of the class "
           "constructed, which may read it (C++ [class.base.init], [class.cdtor], SPEC.md CLASS-004, CLASS-016, "
           "DEFINEDBEHAVIOR-010)";
}

struct EmptyMemberSearch {
    const Receiver* receiver = nullptr;
    std::size_t member = 0; // the member whose initialization runs
    std::optional<std::string> found;
};

CXChildVisitResult find_empty_member(CXCursor cursor, CXCursor, CXClientData data) {
    auto& search = *static_cast<EmptyMemberSearch*>(data);
    // The operand of `sizeof` and its kin is not evaluated.
    if (clang_getCursorKind(cursor) == CXCursor_UnaryExpr) {
        return CXChildVisit_Continue;
    }
    if (clang_getCursorKind(cursor) != CXCursor_MemberRefExpr ||
        clang_getCursorKind(clang_getCursorReferenced(cursor)) != CXCursor_FieldDecl) {
        return CXChildVisit_Recurse;
    }
    const std::optional<ResolvedAccess> access = resolve_access(cursor);
    if (!access || !access->receiver || access->path.empty() || access->path.front().index < search.member) {
        return CXChildVisit_Recurse;
    }
    const bool placed = std::ranges::any_of(search.receiver->leaves, [&](const ReceiverLeaf& leaf) {
        return leaf.path.size() >= access->path.size() &&
               std::equal(access->path.begin(), access->path.end(), leaf.path.begin(),
                          [](const PlaceStep& named, const PlaceStep& step) {
                              return named.kind == PlaceStep::Kind::SymbolicElement ||
                                     (named.kind == step.kind && named.index == step.index);
                          });
    });
    if (placed) {
        return CXChildVisit_Recurse;
    }
    search.found = "this->" + take(clang_getCursorSpelling(cursor));
    return CXChildVisit_Break;
}

} // namespace

std::optional<std::string> unconstructed_empty_member(const ConstructionStep& step, const Receiver& receiver) {
    const std::size_t leaf = step.whole.empty() ? step.leaf : step.whole.front();
    if (clang_Cursor_isNull(step.written) != 0 || leaf >= receiver.leaves.size() ||
        receiver.leaves[leaf].path.empty()) {
        return std::nullopt;
    }
    return premature_member_use(step.written, receiver.leaves[leaf].path.front().index, receiver);
}

std::optional<std::string> premature_member_use(CXCursor initializer, std::size_t member, const Receiver& receiver) {
    if (clang_Cursor_isNull(initializer) != 0)
        return std::nullopt;
    EmptyMemberSearch search{&receiver, member, std::nullopt};
    if (find_empty_member(initializer, clang_getNullCursor(), &search) == CXChildVisit_Recurse) {
        clang_visitChildren(initializer, find_empty_member, &search);
    }
    if (!search.found)
        return std::nullopt;
    const auto here = bridge::presumed_location(clang_getCursorLocation(initializer));
    return "'" + *search.found + "' is used in the initializer at line " + std::to_string(here.line) +
           " before it is constructed: no object lives there yet, so a member function may not be called on "
           "it and it may not be copied (C++ [basic.life], SPEC.md CLASS-004, DEFINEDBEHAVIOR-010)";
}

std::optional<std::string> unconstructed_for_override(const CallObject& object, CXCursor callee,
                                                      const Signature& signature, const Locals& locals) {
    if (!object.receiver || !object.path.empty() || !object.base_fields.has_value()) {
        return std::nullopt;
    }
    return unassigned_for_override(clang_getCursorType(enclosing_record(callee)), callee, signature, locals);
}

std::optional<std::string> unconstructed_for_override(CXCursor argument, CXCursor parameter, CXCursor callee,
                                                      const Signature& signature, const Locals& locals) {
    const CXType declared = clang_getCanonicalType(clang_getCursorType(parameter));
    if (!signature.own_dynamic_type || !source::aliases_storage(passing_of(declared))) {
        return std::nullopt;
    }
    const std::optional<CXCursor> derived = bridge::handed_upcast(argument);
    if (!derived.has_value()) {
        return std::nullopt;
    }
    // What does not resolve is refused where the argument is lowered.
    const std::optional<ResolvedAccess> access = resolve_access(bridge::designated_object(*derived));
    if (!access || !access->receiver || !access->path.empty()) {
        return std::nullopt;
    }
    return unassigned_for_override(clang_getPointeeType(declared), callee, signature, locals);
}

} // namespace cppl::clangbridge::detail
