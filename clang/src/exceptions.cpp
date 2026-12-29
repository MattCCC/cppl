#include "aggregate_values.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "thrown_objects.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// `throw` on a verified path (SPEC.md 33, EXCEPT-001, Annex K.1, K.3).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;

// `throw e;`: this path ends by an exception. Nothing after it is lowered,
// because nothing after it runs. The contract's postcondition describes normal
// return only, so it is not owed here (SPEC.md 33); evaluating the thrown
// value is, which is why a modeled value is kept as the operand. The value is
// evaluated before the exception leaves the scope of any local, so where a
// local whose destructor this body runs is alive, a `try` block is open, or the
// object under construction holds parts it destroys, it is bound first, and
// each such destructor then runs as the exception leaves, into a handler that
// catches it (Annex K.1, K.2, K.3, SPEC.md CLASS-004). An object no claim
// states the value of is thrown where making it runs no code of the program's
// (`unstated_object`), and one a braced list of its class makes holds what the
// list gives each member (`lower_braced`). A rethrow `throw;` in a handler throws again the
// exception that handler caught.
std::optional<Expr> BodyLowering::lower_throw(CXCursor thrown, const Continuation& next, const Locals& locals,
                                              unsigned depth) {
    const std::vector<CXCursor> operand = expressions_of(thrown);
    if (operand.empty()) {
        const std::expected<Thrown, std::string> again = rethrown(&next, locals);
        if (!again.has_value()) {
            return reject(again.error());
        }
        return unwind(locals, thrown, &next, *again, depth);
    }
    if (operand.size() != 1) {
        return reject("the operand of this 'throw' could not be resolved");
    }
    ExceptionalExit exit;
    Locals state = locals;
    const std::optional<UnstatedObject> unstated = unstated_object(operand.front(), refinements);
    if (!unstated.has_value()) {
        if (requires_program_destruction(clang_getCursorType(operand.front()))) {
            return reject("the value this 'throw' throws is not modeled: the exception object's destructor runs "
                          "program code (SPEC.md EXCEPTCONCUR-001)");
        }
        // A braced list of a class is a value where its members are bound, so
        // its members are bound here and the object thrown is what they hold.
        if (const CXCursor list = aggregates::braced_list(aggregates::copied_value(operand.front()));
            clang_Cursor_isNull(list) == 0 && clang_getCanonicalType(clang_getCursorType(list)).kind == CXType_Record) {
            return lower_braced(list, "the thrown value", locals, thrown, [&](Expr whole, const Locals& listed) {
                Thrown object;
                object.type = clang_getCursorType(operand.front());
                object.value.push_back(std::move(whole));
                return unwind(listed, thrown, &next, object, depth);
            });
        }
        std::vector<std::size_t> invalidated;
        auto value = evaluate(operand.front(), state, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (const auto* unsupported = std::get_if<Unsupported>(&value->node)) {
            return reject("the value this 'throw' throws is not modeled: " + unsupported->reason);
        }
        // A call can write before returning the value to throw. Its own
        // exceptional edge must forget those writes, whereas a successful
        // return carries the updated versions into cleanup and the handler.
        const auto* call = std::get_if<Call>(&value->node);
        // Code of the call outside its contract, an unsafe block's, may leave
        // new versions too, though the call itself records no write.
        if (!invalidated.empty() || (call && !call->effects.empty()) || state.versions() != locals.versions()) {
            Paused paused;
            observe(nullptr, state, paused);
            return sequence_evaluated(thrown, std::move(*value), anonymous_place("the thrown value"), state,
                                      invalidated, [&](const Locals& after, Expr read) {
                                          Thrown object;
                                          object.type = clang_getCursorType(operand.front());
                                          object.value.push_back(std::move(read));
                                          return unwind(after, thrown, &next, object, depth);
                                      });
        }
        exit.operands.push_back(std::move(*value));
    }
    if (excepting(next, state) || unwinding.refusal.has_value()) {
        Thrown object;
        object.type = clang_getCursorType(operand.front());
        object.allocates = unstated.has_value() && unstated->allocates;
        if (exit.operands.empty()) {
            return unwind(state, thrown, &next, object, depth);
        }
        const std::uint32_t version = next_version++;
        Expr read;
        read.type = exit.operands.front().type;
        read.location = exit.operands.front().location;
        read.node = PlaceRef{version, anonymous_place("the thrown value")};
        object.value.push_back(std::move(read));
        std::optional<Expr> unwound = unwind(state, thrown, &next, object, depth);
        if (!unwound) {
            return std::nullopt;
        }
        return bind(version, anonymous_place("the thrown value"), std::move(exit.operands.front()), std::move(*unwound),
                    thrown);
    }
    Expr ended;
    ended.type = outcome_type();
    ended.location = presumed_location(clang_getCursorLocation(thrown));
    ended.node = std::move(exit);
    return ended;
}

} // namespace cppl::clangbridge::detail
