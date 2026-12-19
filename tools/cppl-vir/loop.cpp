#include "cppl/json/json.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace cppl::interchange::detail {

// A tail loop over a tuple of scalar values. Allocate all versions locally.
// External producers cannot choose a place, version, back edge or proof flag.
vir::Expr Decoder::loop(const Value& body) {
    needs("loops");
    needs("branches");
    fields(body, {"kind", "at", "state", "invariants", "decreases", "while", "return"});
    require(field(body, "kind").as_string() == "loop", "unknown control flow");
    at = position(field(body, "at"));
    const auto& state = field(body, "state").as_array();
    const auto& invariants = field(body, "invariants").as_array();
    require(!state.empty() && state.size() <= 8 && !invariants.empty() && invariants.size() <= 8,
            "loop needs one to eight state values and invariants");

    const auto fresh = [&](const vir::Type& type) {
        require(expressions < 2048, "expression budget exhausted");
        vir::Expr expr;
        expr.id = vir::ExprId{++expressions};
        expr.provenance.range.begin = at;
        expr.type = type;
        return expr;
    };

    std::vector<vir::PlaceRef> before;
    std::vector<vir::PlaceRef> after;
    vir::Loop cycle;
    cycle.loop = 1;
    std::vector<vir::Expr> initial;
    for (const auto& item : state) {
        const auto& tuple = item.as_array();
        require(tuple.size() == 4, "expected state name, type, initial and next value");
        const auto name = identifier(tuple.front());
        require(name != "result" && !std::ranges::contains(scope, name, &vir::Parameter::name), "shadowed loop state");
        // No state binder is in scope in any initializer.
        auto value = expression(tuple.at(2));
        require(value.type == type(tuple.at(1)), "loop initializer type mismatch");
        const auto id = static_cast<std::uint32_t>(initial.size()) + 1;
        vir::Place place{{vir::PlaceRoot::Kind::Local, id, 0}, {}, name};
        const auto head = 3 * id - 1;
        cycle.heads.push_back(head);
        cycle.places.push_back(place);
        auto reference = fresh(value.type);
        reference.node = before.emplace_back(head - 1, place);
        cycle.operands.push_back(std::move(reference));
        initial.push_back(std::move(value));
    }
    for (std::size_t i = 0; i < state.size(); ++i) {
        const auto& place = cycle.places[i];
        auto binding = fresh(initial[i].type);
        binding.node = vir::PlaceRef{cycle.heads[i], place};
        require(locals.emplace(place.spelling, std::move(binding)).second, "duplicate loop state");
    }

    executable = false;
    for (const auto& invariant : invariants)
        cycle.operands.push_back(predicate(invariant));
    cycle.invariants = static_cast<std::uint32_t>(invariants.size());
    const auto& measure = field(body, "decreases");
    if (!measure.is_null()) {
        auto term = expression(measure);
        require(term.type.is_integer() && !term.type.integer_type().is_signed, "loop measure needs N or unsigned");
        cycle.measures = 1;
        cycle.operands.push_back(std::move(term));
    }
    executable = true;
    auto condition = expression(field(body, "while"));
    require(condition.type.is_boolean(), "expected Boolean loop condition");
    auto exit = expression(field(body, "return"));
    const auto result_type = exit.type;
    require(!result_type.is_proposition(), "expected loop result value");

    // Every update reads the same head, including swaps. Bind the actual
    // computations before Iterate so the ordinary execution walk checks
    // definedness even for state unused in invariants or the return value.
    vir::Iterate next{cycle.loop, {}};
    std::vector<vir::Expr> updates;
    for (std::size_t i = 0; i < state.size(); ++i) {
        auto value = expression(state[i].as_array().back());
        require(value.type == initial[i].type, "loop update type mismatch");
        auto reference = fresh(value.type);
        reference.node = after.emplace_back(cycle.heads[i] + 1, cycle.places[i]);
        next.operands.push_back(std::move(reference));
        updates.push_back(std::move(value));
    }
    locals.clear();

    const auto bind = [&](vir::Expr continuation, std::vector<vir::Expr>& values,
                          const std::vector<vir::PlaceRef>& references) {
        for (auto i = values.size(); i > 0; --i) {
            const auto index = i - 1;
            const auto& target = references[index];
            vir::PlaceVersion write{target.version, target.place, {}, values[index].type};
            write.operands.push_back(std::move(values[index]));
            write.operands.push_back(std::move(continuation));
            continuation = fresh(result_type);
            continuation.provenance.range = write.operands.front().provenance.range;
            continuation.node = std::move(write);
        }
        return continuation;
    };
    auto back = fresh(result_type);
    back.node = std::move(next);
    vir::Conditional branch;
    branch.operands.push_back(std::move(condition));
    branch.operands.push_back(bind(std::move(back), updates, after));
    branch.operands.push_back(std::move(exit));
    auto head = fresh(result_type);
    head.node = std::move(branch);
    cycle.operands.push_back(std::move(head));
    auto loop_node = fresh(result_type);
    loop_node.node = std::move(cycle);
    return bind(std::move(loop_node), initial, before);
}

} // namespace cppl::interchange::detail
