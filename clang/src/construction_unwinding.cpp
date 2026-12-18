#include "constructors.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "lowering.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <iterator>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// An exception leaving a construction (C++ [except.ctor], SPEC.md CLASS-004,
// CLASS-005, CLASS-020, EXCEPT-001). C++ then destroys each base, member and
// element already constructed, the last one first, and nothing else: an
// initializer that throws leaves the subobject it initializes unconstructed,
// and that subobject's own constructor destroys what it constructed. From the
// body every part is destroyed, and after a target a constructor delegated to
// has returned, the whole object. Each destructor owes its precondition at
// what its object holds there. All of it runs before a handler of the
// constructor's own function-try-block, and so do the destructors of the bases
// and members of an object whose destructor has one (function_try.cpp).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;

namespace {

// Whether `destruction` destroys `part`, or what it holds.
bool destroys(const BodyLowering::DestructionStep& destruction, const ConstructedPart& part) {
    return clang_equalCursors(destruction.declared, part.declared) != 0 &&
           destruction.object.size() >= part.object.size() &&
           std::equal(part.object.begin(), part.object.end(), destruction.object.begin());
}

} // namespace

// What an exception leaving the body of a constructor or a destructor destroys
// of its object: the `whole` of it where a constructor delegated, and otherwise
// its bases and members.
void BodyLowering::plan_unwinding(bool whole) {
    auto destroyed = destruction_plan(clang_getCursorType(signature.receiver->record), /*include_self=*/whole);
    if (destroyed) {
        body_unwinding.subobjects = std::move(*destroyed);
    } else {
        body_unwinding.refusal = std::move(destroyed.error());
    }
    unwinding = body_unwinding;
}

// What an exception leaving the step at `step` of `plan` destroys: each part
// the steps before it completed, in the order the whole object's are
// destroyed. One whose destruction the plan of the whole object does not name
// is refused, never left out.
BodyLowering::Unwinding BodyLowering::unwinding_at(const ConstructionPlan& plan, std::size_t step) const {
    if (step >= plan.steps.size()) {
        return body_unwinding;
    }
    std::vector<ConstructedPart> constructed;
    std::ranges::copy_if(plan.parts, std::back_inserter(constructed),
                         [&](const ConstructedPart& part) { return part.after <= step; });
    Unwinding here;
    std::ranges::copy_if(body_unwinding.subobjects, std::back_inserter(here.subobjects),
                         [&](const DestructionStep& destruction) {
                             return std::ranges::any_of(
                                 constructed, [&](const ConstructedPart& part) { return destroys(destruction, part); });
                         });
    const bool named = std::ranges::all_of(constructed, [&](const ConstructedPart& part) {
        return std::ranges::any_of(here.subobjects,
                                   [&](const DestructionStep& destruction) { return destroys(destruction, part); });
    });
    if (!named) {
        here.refusal = body_unwinding.refusal.value_or("the destruction of a base or a member already constructed is "
                                                       "not among those of the whole object");
    }
    return here;
}

// Whether an exception leaving here runs a destructor of the program's on a
// part of the object this function constructs.
bool BodyLowering::unwinds_object() const {
    return !unwinding.subobjects.empty() || unwinding.refusal.has_value();
}

// The destruction an exception leaving here makes of the parts of the object
// this function constructs, at `at` in the state `locals`, then `then`, in
// which nothing is left of the object: no later exit destroys a part of it, nor
// owes what its type states of the whole.
std::optional<Expr> BodyLowering::unwind_object(const Locals& locals, CXCursor at, const Branch& then) {
    if (unwinding.refusal.has_value()) {
        return reject("an exception leaving this constructor at line " +
                      std::to_string(presumed_location(clang_getCursorLocation(at)).line) +
                      " destroys the bases and members it constructed, which is not modeled: " + *unwinding.refusal +
                      " (SPEC.md CLASS-004, CLASS-020)");
    }
    const CXCursor object = signature.receiver.has_value() ? signature.receiver->record : clang_getNullCursor();
    const Unwinding destroyed = std::exchange(unwinding, Unwinding{{}, std::nullopt, true});
    std::optional<Expr> unwound =
        run_destruction(destroyed.subobjects, 0, object, locals, at, [&](const Locals& /*dead*/) {
            Locals left = locals;
            for (Local& entry : left) {
                if (clang_equalCursors(entry.declaration, object) != 0) {
                    entry.refinement_owed = entry.version;
                }
            }
            return then(left);
        });
    unwinding = destroyed;
    return unwound;
}

// Records the sites of the initializer of `step` where this body goes on from
// an exception leaving it: what is constructed, or a parameter, is destroyed,
// or a handler may catch it. One lowered with an exceptional continuation is
// taken back (`uncovered`); elaboration refuses any other that is not shown not
// to end by an exception (TRUST.md TCB-EXCEPT-003).
void BodyLowering::expose_initializer(const ConstructionStep& step, const Continuation& body, const Locals& locals) {
    const std::optional<std::string> alive = alive_destroyed(locals);
    const TryFrame* tried = catching(&body);
    const bool constructed = step.partial || unwinds_object();
    if (!constructed && !alive.has_value() && tried == nullptr) {
        return;
    }
    for (Function::ExposedCall& site : initializer_sites(step)) {
        if (constructed) {
            site.initialized = "an earlier base or member of the object it constructs";
        } else if (alive.has_value()) {
            site.local = *alive;
        } else {
            site.try_line = presumed_location(clang_getCursorLocation(tried->statement)).line;
        }
        exposed_calls.push_back(std::move(site));
    }
}

} // namespace cppl::clangbridge::detail
