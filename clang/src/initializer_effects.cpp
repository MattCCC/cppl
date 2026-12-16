#include "access.hpp"
#include "aggregate_values.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "unconstructed_members.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// The side effects inside a mem-initializer (C++ [class.base.init],
// [intro.execution], SPEC.md CLASS-004, EXPR-002). Each is a full-expression of
// its own, and each element of a braced list one sequenced before the next
// ([dcl.init.list]), so what it writes, the temporaries a verified constructor
// makes in it and the braced lists it passes are steps before the member takes
// its value, as they are inside a statement (nested_effects.cpp). What it
// writes of the object under construction must already hold a value: a member
// whose own initializer comes later is storage no object lives in yet
// ([basic.life]). So it is for what the initializer names of an empty class, and
// for a call that is the whole initializer, which is evaluated where the member
// takes its value rather than as a step before it.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;

std::optional<Expr> BodyLowering::lower_initializer_effects(const ConstructionStep& step, const Locals& locals,
                                                            const Branch& finish) {
    const std::optional<std::vector<EffectEvent>> events =
        value_effects(step.written, aggregates::copied_value(step.written), locals);
    if (!events.has_value()) {
        return std::nullopt;
    }
    const std::string here =
        " in the initializer at line " + std::to_string(presumed_location(clang_getCursorLocation(step.written)).line);
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    if (const std::optional<std::string> named = unconstructed_empty_member(step, *signature.receiver)) {
        return reject("'" + *named + "' is used" + here +
                      " before it is constructed: no object lives there yet, so a member function may not be called on "
                      "it and it may not be copied (C++ [basic.life], SPEC.md CLASS-004, DEFINEDBEHAVIOR-010)");
    }
    const bool calls = writes_of(unwrapped(aggregates::copied_value(step.written)), unsafe_effects).has_value();
    if (events->empty() && !calls) {
        return finish(locals);
    }
    // What a body writes is read from the constructor's definition, outside
    // which a default member initializer stands.
    if (!events->empty() && clang_getCursorKind(step.at) == CXCursor_FieldDecl) {
        return reject("a side effect" + here +
                      " stands in a default member initializer, which is not modeled; write it as a mem-initializer or "
                      "in the constructor's body (SPEC.md CLASS-004, EXPR-002)");
    }
    // A lambda written here stands outside the body, whose scans read what a
    // lambda's body runs.
    if (std::ranges::any_of(*events,
                            [](const EffectEvent& event) { return event.kind == EffectEvent::Kind::Closure; })) {
        return reject("a lambda called" + here +
                      " is not modeled; call it in the constructor's body (SPEC.md CLASS-004, CONSTRUCT-078)");
    }
    // Each member taking its part of one value would evaluate it again.
    if (!step.selected.empty()) {
        return reject("a side effect" + here +
                      " stands in a value several members take their parts of, which is not modeled; write it in the "
                      "constructor's body (SPEC.md CLASS-004, EXPR-002)");
    }
    Locals places;
    for (const ReceiverLeaf& leaf : signature.receiver->leaves) {
        places.push_back(Local{.declaration = signature.receiver->record,
                               .type = leaf.type,
                               .path = leaf.path,
                               .spelling = leaf.spelling});
    }
    std::vector<bool> written(places.size(), false);
    mark_writes(step.written, places, written);
    for (std::size_t leaf = 0; leaf < places.size(); ++leaf) {
        const std::optional<std::size_t> place =
            written[leaf] ? find_local(locals, signature.receiver->record, places[leaf].path) : std::nullopt;
        if (written[leaf] && (!place.has_value() || !locals[*place].assigned)) {
            return reject((events->empty() ? "the call" + here + " may write" : "a side effect" + here + " writes") +
                          " '" + places[leaf].spelling +
                          "' before the construction gives it a value: no object lives there yet, so the write is "
                          "undefined (C++ [basic.life], SPEC.md CLASS-004, DEFINEDBEHAVIOR-010)");
        }
    }
    return lower_effects(*events, 0, locals, 0, finish);
}

} // namespace cppl::clangbridge::detail
