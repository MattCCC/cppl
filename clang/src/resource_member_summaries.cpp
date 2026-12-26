#include "resource_member_summaries.hpp"

#include "collect.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr unsigned kMaxScopeDepth = 64;

bool non_static_member(CXCursor definition) {
    return clang_getCursorKind(definition) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(definition) == 0;
}

// Each definition of a constructor, destructor or non-static member function
// at or below a declaration, through namespaces, linkage specifications and classes;
// a template holds none, since it runs nothing until instantiated.
void members_of(CXCursor child, unsigned depth, std::vector<CXCursor>& found) {
    if (depth > kMaxScopeDepth) {
        return;
    }
    const CXCursorKind kind = clang_getCursorKind(child);
    switch (kind) {
        case CXCursor_Namespace:
        case CXCursor_LinkageSpec:
        case CXCursor_StructDecl:
        case CXCursor_ClassDecl:
            for (const CXCursor member : children_of(child)) {
                members_of(member, depth + 1, found);
            }
            break;
        case CXCursor_Constructor:
        case CXCursor_Destructor:
        case CXCursor_CXXMethod:
            if ((kind != CXCursor_CXXMethod || non_static_member(child) ||
                 !resource_implicit_references(child).empty()) &&
                clang_isCursorDefinition(child) != 0 &&
                clang_Location_isInSystemHeader(clang_getCursorLocation(child)) == 0) {
                found.push_back(child);
            }
            break;
        // A function with a reference parameter, whose summary its
        // type fixes (MEM-069).
        case CXCursor_FunctionDecl:
            if (!resource_implicit_references(child).empty() && clang_isCursorDefinition(child) != 0 &&
                clang_Location_isInSystemHeader(clang_getCursorLocation(child)) == 0) {
                found.push_back(child);
            }
            break;
        default:
            break;
    }
}

} // namespace

ImplicitSummary resource_implicit_summary(CXCursor definition) {
    switch (clang_getCursorKind(definition)) {
        case CXCursor_Constructor:
            return ImplicitSummary::Constructor;
        case CXCursor_Destructor:
            return ImplicitSummary::Destructor;
        case CXCursor_CXXMethod:
            if (!non_static_member(definition)) {
                return ImplicitSummary::None;
            }
            return clang_CXXMethod_isConst(definition) != 0 ? ImplicitSummary::ConstMember : ImplicitSummary::Member;
        default:
            return ImplicitSummary::None;
    }
}

bool resource_admitted_definition(CXCursor definition) {
    const CXCursorKind kind = clang_getCursorKind(definition);
    return kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_Constructor ||
           kind == CXCursor_Destructor;
}

bool resource_admitted_member_call(CXCursor callee) {
    const CXCursorKind kind = clang_getCursorKind(callee);
    return kind == CXCursor_Constructor || kind == CXCursor_Destructor || kind == CXCursor_CXXMethod;
}

ResourceSummaries resource_unit_summaries(CXTranslationUnit unit, const ResourceSummaries& stated,
                                          const TerminationEvidences& terminating) {
    std::vector<CXCursor> members;
    const auto collect_member = [](CXCursor item, CXCursor, CXClientData data) {
        members_of(item, 0, *static_cast<std::vector<CXCursor>*>(data));
        return CXChildVisit_Continue;
    };
    if (!visit_declarations(nullptr, unit, collect_member, &members)) {
        return stated;
    }
    ResourceSummaries summaries = stated;
    // A member whose program needs the summary of another found later is
    // lowered again once that one is found; each round finds one at least,
    // or none is left to find.
    for (std::size_t round = 0; round <= members.size(); ++round) {
        bool found = false;
        for (const CXCursor member : members) {
            const std::string symbol = take(clang_getCursorUSR(member));
            if (symbol.empty() || summaries.contains(symbol)) {
                continue;
            }
            auto lowered = lower_runtime_resource_program(member, symbol, summaries, terminating);
            if (lowered && (lowered->implicit != ImplicitSummary::None || !lowered->references.empty())) {
                summaries.emplace(symbol, std::move(lowered->program.contract));
                found = true;
            }
        }
        if (!found) {
            break;
        }
    }
    return summaries;
}

std::expected<ResourceProgram, ResourceRefusal> lower_runtime_resource_program(
    CXCursor definition, std::string_view symbol, const ResourceSummaries& summaries,
    const TerminationEvidences& terminating) {
    auto lowered = lower_certifiable_resource_program(definition, symbol, &summaries, &terminating);
    if (lowered) {
        lowered->implicit = resource_implicit_summary(definition);
        lowered->references = resource_implicit_references(definition); // MEM-069
    }
    return lowered;
}

} // namespace cppl::clangbridge::detail
