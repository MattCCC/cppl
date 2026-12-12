#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// An exception unwinding from a statement of a verified body (SPEC.md Annex
// K.2, CLASS-005, EXCEPT-001; RFC 0031 MSP-020, MSP-022). A statement that may
// end by an exception while a local whose destructor the body runs is alive
// has two continuations: the one it completes to, and the exception leaving
// it. On the second, each entry the statement may have written before the
// exception holds a version no fact describes, then the destructor of every
// local alive there runs, the latest declared first, each owing its
// precondition at the values its members then hold, and the exception leaves
// the function. Nothing in the body catches it: a `try` is refused where it
// is found. Which entries the statement may have written is read from its
// normal continuation, every entry whose version it changes on any route to
// what follows it; where no route was seen, every entry is written.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

struct SiteScan {
    const BodyLowering* lowering;
    std::vector<Function::ExposedCall> sites;
};

// One cursor of a statement's sites, as `body_throwing_sites` reads a body:
// none in an unsafe block, which is refused or exposed on its own, in a
// declaration the projector made, which never runs, in an operand C++ does not
// evaluate, or in a parameter's default argument, which the caller evaluates.
// A `throw` is the statement's own exit, which `lower_throw` lowers.
CXChildVisitResult scan_site(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<SiteScan*>(data);
    const std::string& prefix = scan.lowering->invariant_prefix;
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (unsafe_marker_of(cursor, prefix).has_value() || kind == CXCursor_UnaryExpr || kind == CXCursor_ParmDecl ||
        (kind == CXCursor_VarDecl && !prefix.empty() && take(clang_getCursorSpelling(cursor)).starts_with(prefix))) {
        return CXChildVisit_Continue;
    }
    return scan.lowering->throwing_at(cursor, false, false, scan.sites, 0);
}

bool same_site(const Function::ExposedCall& site, const ThrowingSite& covered) {
    return site.callee_usr == covered.callee_usr && site.callee == covered.callee &&
           site.construct == covered.construct && site.location == covered.location;
}

} // namespace

BodyLowering::Paused::~Paused() {
    for (Watch* watch : held) {
        watch->active = true;
    }
}

// Records, for every statement being lowered with an exceptional
// continuation, the entries `state` holds at a version other than the one the
// statement began with. Where `reached` is what follows a statement, its watch
// is paused while that is lowered, since nothing there is the statement's.
void BodyLowering::observe(const Continuation* reached, const Locals& state, Paused& paused) {
    for (Watch* watch : watches) {
        if (!watch->active) {
            continue;
        }
        watch->observed = true;
        if (state.size() < watch->before.size()) {
            watch->lost = true;
        } else {
            for (std::size_t index = 0; index < watch->before.size(); ++index) {
                if (state[index].version != watch->before[index]) {
                    watch->written[index] = true;
                }
            }
        }
        if (reached != nullptr && watch->next == reached) {
            watch->active = false;
            paused.held.push_back(watch);
        }
    }
}

// The sites of `statement` itself that may end it by an exception: those of
// an expression statement, a `return`, and the first declarator of a
// declaration, each of whose parts is lowered with it; a later declarator has
// its own (`declarator_throwing_sites`). A statement holding others -- a
// block, an `if`, a loop, a `switch`, a label, a comma -- has none here: each
// statement it holds is lowered with its own sites, and a site of its
// condition stays exposed (Function::exposed_calls), which elaboration
// refuses unless it is shown not to throw.
std::vector<Function::ExposedCall> BodyLowering::statement_throwing_sites(CXCursor statement) const {
    const CXCursorKind kind = clang_getCursorKind(statement);
    if (kind == CXCursor_DeclStmt) {
        const std::vector<CXCursor> declared = children_of(statement);
        if (declared.empty() || is_instantiation_marker(statement)) {
            return {};
        }
        return declarator_throwing_sites(declared.front());
    }
    const bool comma =
        kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Comma;
    const bool whole =
        kind == CXCursor_VarDecl || kind == CXCursor_ReturnStmt || (clang_isExpression(kind) != 0 && !comma);
    if (!whole || unsafe_marker_of(statement, invariant_prefix).has_value()) {
        return {};
    }
    return declarator_throwing_sites(statement);
}

// The sites of `declaration`, or of any other cursor, that may end it by an
// exception, read as `scan_site` reads them.
std::vector<Function::ExposedCall> BodyLowering::declarator_throwing_sites(CXCursor declaration) const {
    SiteScan scan{this, {}};
    if (scan_site(declaration, clang_getNullCursor(), &scan) == CXChildVisit_Recurse) {
        clang_visitChildren(declaration, scan_site, &scan);
    }
    return std::move(scan.sites);
}

// The exception leaving the function from `at`, in the state `locals`: the
// destructor of every local alive there, the latest declared first, then the
// exit, which evaluates `thrown`.
std::optional<Expr> BodyLowering::unwind(const Locals& locals, CXCursor at, const std::vector<Expr>& thrown) {
    return leave_scopes(nullptr, locals, at, [&](const Locals&) -> std::optional<Expr> {
        Expr ended;
        ended.type = result_type;
        ended.location = presumed_location(clang_getCursorLocation(at));
        ended.node = ExceptionalExit{thrown};
        return ended;
    });
}

// What `normal_arm` lowers, the statement or declarator at `at` completing and
// what follows it, together with the exception `sites` may end it by
// (ExceptionalEdge). `next` is what follows the statement.
std::optional<Expr> BodyLowering::lower_excepting(CXCursor at, const Continuation& next, const Locals& locals,
                                                  const std::vector<Function::ExposedCall>& sites,
                                                  const std::function<std::optional<Expr>()>& normal_arm) {
    Watch watch;
    watch.next = &next;
    watch.before.reserve(locals.size());
    for (const Local& entry : locals) {
        watch.before.push_back(entry.version);
    }
    watch.written.assign(locals.size(), false);
    watches.push_back(&watch);
    std::optional<Expr> normal = normal_arm();
    std::erase(watches, &watch);
    if (!normal) {
        return std::nullopt;
    }
    const source::SourceLocation where = presumed_location(clang_getCursorLocation(at));
    const bool every = !watch.observed || watch.lost;
    Locals state = locals;
    std::vector<std::size_t> written;
    for (std::size_t index = 0; index < state.size(); ++index) {
        Local& entry = state[index];
        if (entry.binder.has_value() || entry.referent.has_value() || entry.destroyed ||
            (!every && !watch.written[index])) {
            continue;
        }
        entry.version = next_version++;
        if (entry.sequence.has_value()) {
            entry.sequence->invalidated =
                "the exception that may end the statement at line " + std::to_string(where.line);
        }
        written.push_back(index);
    }
    std::optional<Expr> exceptional = unwind(state, at, {});
    if (!exceptional) {
        return std::nullopt;
    }
    for (const std::size_t index : std::views::reverse(written)) {
        *exceptional = unknown(state, index, std::move(*exceptional), at, false);
    }
    ExceptionalEdge edge;
    for (const Function::ExposedCall& site : sites) {
        ThrowingSite modeled{site.callee_usr, site.callee, site.construct, site.location};
        covered_sites.push_back(modeled);
        edge.sites.push_back(std::move(modeled));
    }
    edge.operands.push_back(std::move(*normal));
    edge.operands.push_back(std::move(*exceptional));
    Expr result;
    result.type = edge.operands.front().type;
    result.location = where;
    result.node = std::move(edge);
    return result;
}

// The exposed sites no exceptional continuation models: a site of a
// statement lowered with one is modeled there, and any other, such as one of
// a condition, stays for elaboration to refuse unless it is shown not to
// throw.
std::vector<Function::ExposedCall> BodyLowering::uncovered(std::vector<Function::ExposedCall> exposed) const {
    std::erase_if(exposed, [&](const Function::ExposedCall& site) {
        return std::ranges::any_of(covered_sites,
                                   [&](const ThrowingSite& covered) { return same_site(site, covered); });
    });
    return exposed;
}

} // namespace cppl::clangbridge::detail
