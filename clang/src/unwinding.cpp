#include "continuation.hpp"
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
// precondition at the values its members then hold, and the exception enters
// a handler that catches it or leaves the function (handlers.cpp). Which
// entries the statement may have written is read from its normal
// continuation, every entry whose version it changes on any route to what
// follows it; where no route was seen, every entry is written.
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
// its own (`declarator_throwing_sites`), and an unsafe block's are what its
// code runs, a `throw` included. A statement holding others -- a block, an
// `if`, a loop, a `switch`, a label, a comma -- has none here: each statement
// it holds is lowered with its own sites, and so is its condition
// (`lower_deciding`).
std::vector<Function::ExposedCall> BodyLowering::statement_throwing_sites(CXCursor statement) const {
    const CXCursorKind kind = clang_getCursorKind(statement);
    if (kind == CXCursor_DeclStmt) {
        const std::vector<CXCursor> declared = children_of(statement);
        if (declared.empty() || is_instantiation_marker(statement)) {
            return {};
        }
        return declarator_throwing_sites(declared.front());
    }
    if (unsafe_marker_of(statement, invariant_prefix).has_value()) {
        return unsafe_throwing({statement}, false);
    }
    const bool comma =
        kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Comma;
    const bool whole =
        kind == CXCursor_VarDecl || kind == CXCursor_ReturnStmt || (clang_isExpression(kind) != 0 && !comma);
    if (!whole) {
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

// What `normal_arm` lowers, the statement or declarator at `at` completing and
// what follows it, together with the exception `sites` may end it by
// (ExceptionalEdge), of a type and a value no `throw` here states. `next` is
// what follows the statement, and `completes` where what is at `at` ends when
// that is before it, as a condition does. An unsafe block run there may have
// ended a lifetime before the exception as after it, so the exceptional
// continuation holds no capability either and passes through the same region
// (SPEC.md UNSAFE-003). So may the unsafe code a call runs, which may have kept
// the address of what the call handed it as well (TRUST.md TCB-UNSAFE-004).
std::optional<Expr> BodyLowering::lower_excepting(CXCursor at, const Continuation& next, const Locals& locals,
                                                  const std::vector<Function::ExposedCall>& sites, unsigned depth,
                                                  const std::function<std::optional<Expr>()>& normal_arm,
                                                  const Continuation* completes) {
    Watch watch;
    watch.next = completes != nullptr ? completes : &next;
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
        if (const auto cause = watch.causes.find(index); cause != watch.causes.end()) {
            causes.emplace(entry.version, cause->second);
        }
        written.push_back(index);
    }
    state.unordered.reset();
    if (watch.ran.has_value()) {
        state.kept.add(watch.kept);
        state.revoked = state.revoked.has_value() ? state.revoked : watch.ran;
        revoke_references(state);
    }
    std::optional<Expr> exceptional = unwind(state, at, &next, Thrown{}, depth);
    if (!exceptional) {
        return std::nullopt;
    }
    for (const std::size_t index : std::views::reverse(written)) {
        *exceptional = unknown(state, index, std::move(*exceptional), at, false);
    }
    if (watch.unsafe.has_value()) {
        Expr region;
        region.type = exceptional->type;
        region.location = watch.unsafe->second;
        region.node = UnsafeRegion{watch.unsafe->first, {std::move(*exceptional)}};
        *exceptional = std::move(region);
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

// The condition of an `if` or a loop, which `decide` lowers into the routes it
// selects, together with the exception one of its sites may end it by. What a
// route to either branch wrote is what the condition may have written before
// the exception; nothing a branch does is (SPEC.md EXCEPTCONCUR-003).
std::optional<Expr> BodyLowering::lower_deciding(CXCursor condition, const Continuation& next, const Locals& locals,
                                                 unsigned depth, const Branch& when_true, const Branch& when_false,
                                                 const Decide& decide) {
    std::vector<Function::ExposedCall> sites;
    if (excepting(next, locals)) {
        sites = declarator_throwing_sites(condition);
    }
    const auto evaluate_condition = [&](const Branch& yes, const Branch& no) {
        return route_throws(condition, next, locals, depth,
                            [&](const Locals& state) { return decide(yes, no, state); });
    };
    if (sites.empty()) {
        return evaluate_condition(when_true, when_false);
    }
    const Continuation decided; // where the condition is evaluated; nothing is lowered from it
    const auto past = [&](const Branch& branch) -> Branch {
        return [&, selected = &branch](const Locals& state) {
            Paused paused;
            observe(&decided, state, paused);
            return (*selected)(state);
        };
    };
    const Branch taken = past(when_true);
    const Branch untaken = past(when_false);
    return lower_excepting(
        condition, next, locals, sites, depth, [&] { return evaluate_condition(taken, untaken); }, &decided);
}

// The exposed sites no exceptional continuation models: a site of a
// statement or a condition lowered with one is modeled there, and any other
// stays for elaboration to refuse unless it is shown not to throw.
std::vector<Function::ExposedCall> BodyLowering::uncovered(std::vector<Function::ExposedCall> exposed) const {
    std::erase_if(exposed, [&](const Function::ExposedCall& site) {
        return std::ranges::any_of(covered_sites,
                                   [&](const ThrowingSite& covered) { return same_site(site, covered); });
    });
    return exposed;
}

} // namespace cppl::clangbridge::detail
