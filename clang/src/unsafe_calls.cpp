#include "access.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

// The unsafe code a call runs, where the call stands (SPEC.md VERIFIED-042,
// TRUST.md TCB-UNSAFE-002 to TCB-UNSAFE-004): what it may have changed there,
// which is what an unsafe block of the body itself may change at that point,
// and what every read of such a place denotes where C++ does not order the call
// against it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;

namespace {

// Applies `visit` to each expression `node` holds.
template <typename Node, typename Visit> void each_child(Node& node, const Visit& visit) {
    const auto each = [&](auto& children) {
        for (auto& child : children) {
            visit(child);
        }
    };
    if constexpr (requires { node.operands; }) {
        each(node.operands);
    }
    if constexpr (requires { node.arguments; }) {
        each(node.arguments);
    }
    if constexpr (requires { node.extent; }) {
        each(node.extent);
    }
    if constexpr (requires { node.body; }) {
        each(node.body);
    }
}

// Gives every read of `version` in `expression` but the first a version of its
// own, and lists them.
void part_reads(Expr& expression, std::uint32_t version, bool& read, std::uint32_t& next,
                std::vector<std::uint32_t>& parted) {
    if (auto* place = std::get_if<PlaceRef>(&expression.node); place != nullptr && place->version == version) {
        if (read) {
            parted.push_back(next);
            place->version = next++;
        }
        read = true;
    }
    std::visit(
        [&](auto& node) { each_child(node, [&](Expr& child) { part_reads(child, version, read, next, parted); }); },
        expression.node);
}

// Whether `term` reads one of `versions`.
bool reads_one_of(const Expr& term, const std::unordered_set<std::uint32_t>& versions) {
    if (const auto* place = std::get_if<PlaceRef>(&term.node); place != nullptr && versions.contains(place->version)) {
        return true;
    }
    bool found = false;
    const auto search = [&](const Expr& child) {
        found = found || reads_one_of(child, versions);
    };
    std::visit([&](const auto& node) { each_child(node, search); }, term.node);
    return found;
}

// Whether evaluating operand `index` of `expression` is decided by another one:
// the operands of `&&`, `||` and `?:` after their first.
bool conditional_operand(CXCursor expression, std::size_t index) {
    const CXCursorKind kind = clang_getCursorKind(expression);
    const bool short_circuits =
        kind == CXCursor_BinaryOperator && (clang_getCursorBinaryOperatorKind(expression) == CXBinaryOperator_LAnd ||
                                            clang_getCursorBinaryOperatorKind(expression) == CXBinaryOperator_LOr);
    return index > 0 && (short_circuits || kind == CXCursor_ConditionalOperator);
}

// The calls running unsafe code a full-expression makes, and the one whose
// operands C++ evaluates before any of them runs: the innermost, where each of
// the others has it among its operands and it runs whenever the expression is
// evaluated.
struct RunningCalls {
    std::vector<UnsafeEffects::Call> calls;
    CXCursor innermost = clang_getNullCursor();
    bool nested = true;
};

void running_calls(UnsafeEffects& effects, const std::vector<ChosenArm>& chosen_arms, CXCursor expression,
                   CXCursor whole, bool always, RunningCalls& found, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        found.calls.push_back(UnsafeEffects::Call{expression, clang_getNullCursor(), true});
        found.nested = false;
        return;
    }
    // What an earlier step or the route being lowered evaluated in place of
    // this expression is all of it that runs.
    if (const ChosenArm* chosen = chosen_for(chosen_arms, expression)) {
        if (chosen->arm.has_value()) {
            running_calls(effects, chosen_arms, *chosen->arm, whole, always, found, depth + 1);
        }
        return;
    }
    const std::size_t before = found.calls.size();
    std::size_t running = 0;
    // A lambda's body runs where the closure is called, not where it is made,
    // and C++ evaluates no operand of `sizeof` or `noexcept`.
    const CXCursorKind kind = clang_getCursorKind(expression);
    if (kind != CXCursor_UnaryExpr) {
        const std::vector<CXCursor> children = children_of(expression);
        for (std::size_t index = 0; index < children.size(); ++index) {
            if (kind == CXCursor_LambdaExpr && clang_getCursorKind(children[index]) == CXCursor_CompoundStmt) {
                continue;
            }
            const std::size_t earlier = found.calls.size();
            running_calls(effects, chosen_arms, children[index], whole,
                          always && !conditional_operand(expression, index), found, depth + 1);
            running += found.calls.size() > earlier ? 1U : 0U;
        }
    }
    for (const UnsafeEffects::Call& call : effects.calls_at(expression)) {
        if (call.written && clang_equalCursors(expression, whole) != 0) {
            continue;
        }
        found.nested = found.nested && call.written;
        found.calls.push_back(call);
    }
    if (found.calls.size() == before) {
        return;
    }
    found.nested = found.nested && always && running <= 1;
    if (running == 0) {
        found.innermost = expression;
    }
}

} // namespace

std::string revocation(const UnsafeRun& run) {
    return "which no longer holds after " + run.what + ": " + (run.why.empty() ? std::string() : run.why + ", and ") +
           "what that block did to the storage was not checked" +
           (run.why.empty() ? "" : " (SPEC.md VERIFIED-042, TRUST.md TCB-UNSAFE-004)");
}

std::string change_by(const UnsafeRun& run, const std::string& changed) {
    return run.what + " may change " + changed +
           (run.why.empty() ? " (SPEC.md UNSAFE-005, TRUST.md TCB-UNSAFE-002)"
                            : ": " + run.why + " (SPEC.md VERIFIED-042, TRUST.md TCB-UNSAFE-004)");
}

std::optional<std::string> unsafe_call_refusal(const Signature& signature, const Locals& locals, CXCursor callee) {
    if (signature.unsafe_effects == nullptr) {
        return std::nullopt;
    }
    // A step of its own knows what it hands.
    if (writes_unsafely(signature.unsafe_effects, callee)) {
        return "'" + qualified_name_of(callee) +
               "' has unsafe code that may write what it is handed, so a call to it requires a statement, "
               "initializer or assignment of its own (TRUST.md TCB-UNSAFE-004)";
    }
    // The object it returns may be one whose address that code kept, which
    // another such call may write before the expression reads it.
    if (!signature.clause && locals.unordered.has_value() && locals.unordered->several &&
        clang_getCanonicalType(clang_getCursorResultType(callee)).kind == CXType_Record &&
        signature.unsafe_effects->holds_result(callee)) {
        return "'" + qualified_name_of(callee) +
               "' has unsafe code that may keep the address of the object it returns, and this expression runs other "
               "unsafe code in an order C++ does not fix; initialize a local with the call (SPEC.md EXPR-002, TRUST.md "
               "TCB-UNSAFE-002)";
    }
    // What such code may change beside that is followed where the
    // full-expression the call stands in begins (`begin_unordered`).
    if (!signature.clause && !locals.unordered.has_value() && signature.unsafe_effects->of(callee)) {
        return "'" + qualified_name_of(callee) +
               "' runs unsafe code, and what it may change is not followed where this call stands; make the call a "
               "statement, initializer or assignment of its own (SPEC.md EXPR-002, TRUST.md TCB-UNSAFE-004)";
    }
    return std::nullopt;
}

std::optional<std::string> ended_capability(const Signature& signature, const Locals& locals, const Call& call,
                                            CXCursor callee) {
    if (signature.unsafe_effects == nullptr || !locals.revoked.has_value() || locals.revoked->why.empty()) {
        return std::nullopt;
    }
    for (std::size_t position = 0; position < call.arguments.size(); ++position) {
        // A pointer or a view the contract speaks of, or what either gives.
        // Storage this body owns is lent anew where the call is made.
        const Expr* handed = &call.arguments[position];
        using K = source::RepresentationKind;
        const K kind = handed->type.representation.kind;
        if (const auto* lent = std::get_if<Call>(&handed->node);
            lent != nullptr && lent->library.has_value() && lent->arguments.size() == 1) {
            handed = &lent->arguments.front();
        }
        const auto* named = std::get_if<ParameterRef>(&handed->node);
        if (named != nullptr && (kind == K::Pointer || source::is_sequence_view(kind)) &&
            signature.unsafe_effects->owes_capability(callee, static_cast<std::uint32_t>(position),
                                                      signature.verified)) {
            return "calling '" + call.callee_name + "' requires the memory capability its contract states of '" +
                   named->name + "', " + revocation(*locals.revoked);
        }
    }
    return std::nullopt;
}

void keep_referents(Locals& state) {
    // What an entry names or views stands before it.
    for (const Local& entry : std::views::reverse(state)) {
        if (!state.kept.contains(clang_hashCursor(entry.declaration))) {
            continue;
        }
        if (entry.referent.has_value() && *entry.referent < state.size()) {
            const Local& named = state[*entry.referent];
            (named.formed_at.has_value() ? state.kept.elements : state.kept.objects)
                .insert(clang_hashCursor(named.declaration));
        }
        if (const std::optional<Local::Sequence>& view = entry.sequence;
            view.has_value() && view->views.has_value() && *view->views < state.size()) {
            state.kept.elements.insert(clang_hashCursor(state[*view->views].declaration));
        }
    }
}

void keep_copies(const std::vector<CapturedCopy>& copies, Locals& state) {
    for (const CapturedCopy& captured : copies) {
        const unsigned name = clang_hashCursor(captured.name);
        const unsigned copy = clang_hashCursor(captured.copy);
        for (std::unordered_set<unsigned>* held : {&state.kept.objects, &state.kept.elements}) {
            if (held->contains(name) || held->contains(copy)) {
                held->insert({name, copy});
            }
        }
    }
}

std::optional<Locals> operands_before(const Locals& locals, CXCursor call) {
    if (!locals.unordered.has_value() || locals.unordered->before == nullptr ||
        clang_equalCursors(locals.unordered->first, call) == 0) {
        return std::nullopt;
    }
    Locals read = *locals.unordered->before;
    read.insert(read.end(), locals.begin() + static_cast<std::ptrdiff_t>(read.size()), locals.end());
    read.unordered = locals.unordered;
    read.unordered->first = clang_getNullCursor();
    read.unordered->before = nullptr;
    return read;
}

// What unsafe code that runs at this point of the path may have done, a block
// of the body or one a call runs: every place it reaches takes a version no
// earlier fact describes, which inherits nothing -- not even its declared
// refinement, since nothing charged the predicate at that code's writes
// (TRUST.md TCB-UNSAFE-003) -- and the path holds none of its contract's
// capabilities any more. The places it changed, or nothing where one of them is
// not modeled. `entered` holds the versions a call was made at: a place its own
// effects moved on from there holds what the call left in it.
std::optional<std::vector<std::size_t>> BodyLowering::unsafe_effect(const UnsafeRun& run, Locals& state,
                                                                    const std::vector<std::uint32_t>& entered) {
    // Whether a caller of this function is told it runs unsafe code is decided
    // before its body is lowered (unsafe_effects.cpp).
    if (!runs_unsafe) {
        return reject(run.what + " runs unsafe code that reading '" + qualified_name_of(function) +
                      "' for the calls it makes did not find, so its callers would not be told (TRUST.md "
                      "TCB-UNSAFE-004)");
    }
    const std::vector<std::size_t> reached = unsafe_reach(state);
    // A refined element type is a content invariant of the container's
    // storage, and nothing obliges the block to leave only such values in
    // it (STDMODEL-020, TCB-UNSAFE-003).
    for (std::size_t index = 0; index < state.size(); ++index) {
        if (const std::optional<Local::Sequence>& held = state[index].sequence;
            held.has_value() && !held->element.refinements.empty() &&
            (std::ranges::contains(reached, index) ||
             state.kept.elements.contains(clang_hashCursor(state[index].declaration)))) {
            return reject(run.what + " may write the elements of '" + state[index].spelling +
                          "', whose elements must satisfy '" + held->element.refinements.front().name + "'" +
                          (run.why.empty() ? std::string() : ": " + run.why) +
                          "; nothing obliges it to leave only such values there, so a container whose element type is "
                          "refined is not reached by an unsafe block (TRUST.md TCB-UNSAFE-003)");
        }
    }
    std::vector<std::size_t> changed;
    for (const std::size_t index : reached) {
        Local& place = state[index];
        if (constant_storage(place)) {
            continue;
        }
        if (index >= entered.size() || place.version == entered[index]) {
            // The code may have replaced or ended a container's storage: every
            // view of it formed before is stale (STDMODEL-015).
            const std::uint32_t before = place.version;
            new_generation(place, run.what);
            settle_reached({}, place, before);
            changed.push_back(index);
        }
        state_cause(place, run, index);
    }
    if (!state.revoked.has_value()) {
        state.revoked = run;
    }
    revoke_references(state);
    // An exception that ends the statement may leave after this code ran
    // (unwinding.cpp).
    for (Watch* watch : watches) {
        if (watch->active && !watch->ran.has_value()) {
            watch->ran = run;
        }
    }
    return changed;
}

// Records why nothing stated earlier of `place`, the entry `index`, holds of the
// version it is at now, for a claim that reads it and fails.
void BodyLowering::state_cause(const Local& place, const UnsafeRun& run, std::size_t index) {
    const std::string cause = change_by(run, "'" + place.spelling + "'");
    causes.insert_or_assign(place.version, cause);
    for (Watch* watch : watches) {
        if (watch->active) {
            watch->causes.emplace(index, cause);
        }
    }
}

// Leaves each place of `changed` at the version unsafe code gave it, for the
// statement being lowered to bind around whatever it leads to.
void BodyLowering::leave_unknown(const std::vector<std::size_t>& changed, const Locals& state) {
    for (const std::size_t index : changed) {
        Local left = state[index];
        left.left = place_of(state, index);
        formed_derefs.push_back(std::move(left));
        if (state.unordered.has_value()) {
            torn.insert(state[index].version);
        }
    }
}

// The unsafe code a call of `callee` at `at` runs, where it runs any: what it
// may have changed beside the places the call's own effects moved on from the
// versions `entered` it was made at.
bool BodyLowering::run_unsafely(CXCursor at, CXCursor callee, Locals& state,
                                const std::vector<std::uint32_t>& entered) {
    if (unsafe_effects == nullptr || signature.clause || !unsafe_effects->of(callee)) {
        return true;
    }
    const std::optional<std::vector<std::size_t>> changed =
        unsafe_effect(unsafe_effects->run_of(at, callee), state, entered);
    if (!changed.has_value()) {
        return false;
    }
    leave_unknown(*changed, state);
    return true;
}

// The storage whose address the calls in `evaluated` may have kept, which every
// later run of unsafe code on this path reaches (TRUST.md TCB-UNSAFE-002).
void BodyLowering::keep_handed(CXCursor evaluated, Locals& state) const {
    if (!runs_unsafe || signature.clause) {
        return;
    }
    unsafe_effects->kept_by(evaluated, state.kept);
    keep_referents(state);
    for (const InlineFrame* frame : inlines) {
        keep_copies(frame->copies, state);
    }
    for (Watch* watch : watches) {
        if (watch->active) {
            watch->kept.add(state.kept);
        }
    }
}

// The object `declaration` declares, handed to unsafe code as the object a
// constructor or a destructor runs on.
void BodyLowering::keep_object(CXCursor declaration, Locals& state) const {
    state.kept.objects.insert(clang_hashCursor(declaration));
    for (Watch* watch : watches) {
        if (watch->active) {
            watch->kept.objects.insert(clang_hashCursor(declaration));
        }
    }
}

// Whether unsafe code may hold the address of the object `declaration`
// declares, or of storage it owns, from where `initializer` makes it, and
// `locals` do not say so yet.
bool BodyLowering::held_where_made(CXCursor declaration, CXCursor initializer, const Locals& locals) const {
    if (!runs_unsafe || signature.clause || locals.kept.contains(clang_hashCursor(declaration))) {
        return false;
    }
    std::unordered_set<unsigned> held = locals.kept.declarations();
    held.insert(escaped.begin(), escaped.end());
    return unsafe_effects->holds_declared(declaration, initializer, held);
}

// The first unsafe code an iteration of the loop `header` runs, a block or a
// call's. What its calls hand such code is kept from `head` on, where a later
// iteration begins.
std::optional<UnsafeRun> BodyLowering::unsafe_in_loop(const LoopHeader& header, Locals& head) const {
    std::optional<UnsafeRun> found;
    const CXCursor none = clang_getNullCursor();
    for (const CXCursor part : {header.variable, header.range != nullptr ? header.range->variable : none,
                                header.condition, header.body, header.increment.value_or(none)}) {
        if (!runs_unsafe || clang_Cursor_isNull(part) != 0) {
            continue;
        }
        keep_handed(part, head);
        if (!found.has_value()) {
            found = unsafe_effects->run_in(part);
        }
    }
    return found;
}

// Readies `state` for the full-expression `expression`, where calls running
// unsafe code stand inside it, `whole` left out, which is lowered as a step of
// its own: C++ does not order them against what else it evaluates, so from here
// until it ends every read of a place they reach is a value of its own. The
// operands of the innermost call are read before any of them runs, so what
// they read and select is what holds here, unless a step may write it first.
bool BodyLowering::begin_unordered(CXCursor expression, CXCursor whole, Locals& state, Parts parts) {
    if (!runs_unsafe || signature.clause || state.unordered.has_value()) {
        return true;
    }
    RunningCalls running;
    running_calls(*unsafe_effects, chosen_arms, expression, whole, true, running, 0);
    if (running.calls.empty()) {
        return true;
    }
    Locals::Unordered unordered{unsafe_effects->run_of(running.calls.front().at, running.calls.front().function),
                                clang_getNullCursor(), nullptr, parts != Parts::One, running.calls.size() > 1};
    if (running.nested && parts != Parts::Steps) {
        if (!form_places(running.innermost, state)) {
            return false;
        }
        unordered.first = running.innermost;
        unordered.before = std::make_shared<const Locals>(state);
    }
    state.unordered = std::move(unordered);
    return stay_unordered(state);
}

// Any of the unordered calls may run at this point of the full-expression.
bool BodyLowering::stay_unordered(Locals& state) {
    if (!state.unordered.has_value()) {
        return true;
    }
    const std::optional<std::vector<std::size_t>> changed = unsafe_effect(state.unordered->run, state);
    if (!changed.has_value()) {
        return false;
    }
    leave_unknown(*changed, state);
    return true;
}

// The full-expression has ended: each place its calls reach holds one value
// again, which nothing states.
bool BodyLowering::end_unordered(Locals& state) {
    if (!state.unordered.has_value()) {
        return true;
    }
    const UnsafeRun run = std::move(state.unordered->run);
    state.unordered.reset();
    const std::optional<std::vector<std::size_t>> changed = unsafe_effect(run, state);
    if (!changed.has_value()) {
        return false;
    }
    leave_unknown(*changed, state);
    return true;
}

// `rest`, which runs once the full-expression being lowered, if there is one,
// has ended.
std::optional<Expr> BodyLowering::once_ordered(const Locals& locals, const Branch& rest) {
    if (!locals.unordered.has_value()) {
        return rest(locals);
    }
    Locals state = locals;
    return end_unordered(state) ? rest(state) : std::nullopt;
}

// The value of `operand`, which a statement evaluates before what it does to
// the storage it writes.
std::optional<Expr> BodyLowering::operand_value(CXCursor operand, Locals& state) {
    const bool last = !state.evaluates_more();
    if (!begin_unordered(operand, clang_getNullCursor(), state) || !materialize(operand, state)) {
        return std::nullopt;
    }
    Expr value = build_expression(operand, signature, state, 0);
    if (last && !end_unordered(state)) {
        return std::nullopt;
    }
    return value;
}

// Records the places formed in `state` from `from` on for the statement being
// lowered to bind. One an unordered call reaches, or selected by what such a
// call may change, is read anew each time.
void BodyLowering::await_binding(const Locals& state, std::size_t from) {
    for (std::size_t index = from; index < state.size(); ++index) {
        if (state[index].is_deref() || state[index].symbolic) {
            formed_derefs.push_back(state[index]);
            formed_derefs.back().held = state.kept.contains(clang_hashCursor(state[index].declaration));
        }
    }
    if (!state.unordered.has_value() || from == state.size()) {
        return;
    }
    for (const std::size_t index : unsafe_reach(state)) {
        if (index >= from) {
            torn.insert(state[index].version);
        }
    }
    for (std::size_t index = from; index < state.size(); ++index) {
        if (std::ranges::any_of(state[index].index_value, [&](const Expr& term) { return reads_one_of(term, torn); })) {
            torn.insert(state[index].version);
        }
    }
}

// Binds the version `entry` awaits around `body` as a value nothing states: one
// for all of its reads, or for a torn one a value of its own for each.
Expr BodyLowering::bind_left(const Local& entry, Expr body, CXCursor at) {
    const Place place = entry.left.has_value() ? *entry.left : place_of(Locals{entry}, 0);
    std::vector<std::uint32_t> versions{entry.version};
    if (torn.contains(entry.version)) {
        bool read = false;
        part_reads(body, entry.version, read, next_version, versions);
    }
    const auto known = causes.find(entry.version);
    const std::string cause = known == causes.end() ? std::string() : known->second;
    for (const std::uint32_t version : std::views::reverse(versions)) {
        Expr bound;
        bound.type = body.type;
        bound.location = presumed_location(clang_getCursorLocation(at));
        bound.node = UnknownVersion{version, place, entry.type, {std::move(body)}};
        body = std::move(bound);
        if (!cause.empty()) {
            causes.emplace(version, cause);
        }
    }
    return body;
}

} // namespace cppl::clangbridge::detail
