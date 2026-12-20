#include "cppl/json/json.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace cppl::interchange::detail {
namespace {
using Environment = std::map<std::string, vir::Expr>;

// A frame exists only while lowering its own body. Its exit continuation
// can see the final state of this loop, but jumps there target the parent.
struct Frame {
    const Frame* parent;
    const vir::Loop& cycle;
    const Value& after;
    Environment head;
    std::size_t level;
};

class Control {
    Decoder& decoder_;
    const vir::Type& returned_;
    std::uint32_t loops_ = 0;
    std::uint32_t places_ = 0;
    std::uint32_t versions_ = 0;
    std::size_t expanded_ = 0;

    vir::Expr branch(vir::Expr test, vir::Expr yes, vir::Expr no) {
        vir::Conditional selected;
        selected.operands.push_back(std::move(test));
        selected.operands.push_back(std::move(yes));
        selected.operands.push_back(std::move(no));
        auto expr = decoder_.fresh(returned_);
        expr.node = std::move(selected);
        return expr;
    }

    vir::Expr condition(const Value& term) {
        require(decoder_.branches < 8, "loop branch budget exceeded");
        ++decoder_.branches;
        auto test = decoder_.expression(term);
        require(test.type.is_boolean(), "expected Boolean control condition");
        return test;
    }

    vir::Expr jump(const Value& node, const Frame& frame, bool continuing) {
        const auto* args = node.find("values");
        if (args)
            fields(node, {"kind", "at", "values"});
        else
            fields(node, {"kind", "at"});
        const auto& cycle = frame.cycle;
        if (args)
            require(args->as_array().size() == cycle.places.size(), "wrong jump state arity");

        // All updates see the same pre-edge state. In particular a jump in
        // an inner loop's after block can pass that loop's result outwards.
        auto target = frame.head;
        vir::Iterate next{cycle.loop, {}};
        std::vector<vir::Expr> values;
        std::vector<vir::PlaceRef> writes;
        for (std::size_t i = 0; i < cycle.places.size(); ++i) {
            const auto& place = cycle.places[i];
            auto& current = target.at(place.spelling);
            if (args) {
                auto value = decoder_.expression(args->as_array().at(i));
                require(value.type == current.type, "jump state type mismatch");
                values.push_back(std::move(value));
                current.node = writes.emplace_back(++versions_, place);
            }
            if (continuing) {
                auto reference = decoder_.fresh(current.type);
                reference.node = current.node;
                next.operands.push_back(std::move(reference));
            }
        }
        auto continuation = decoder_.fresh(returned_);
        if (continuing) {
            continuation.node = std::move(next);
        } else {
            // A break path never traverses the false arm of the condition.
            // Re-lower after in its own lexical environment on this path.
            decoder_.locals.swap(target);
            continuation = path(frame.after, frame.parent);
            decoder_.locals.swap(target);
        }
        return decoder_.bind_values(std::move(continuation), values, writes);
    }

    vir::Expr loop(const Value& node, const Frame* outer) {
        fields(node, {"kind", "at", "state", "invariants", "decreases", "while", "body", "after"});
        const auto level = outer ? outer->level + 1 : 1;
        require(level <= 4, "loop nesting budget exceeded");
        const auto& state = field(node, "state").as_array();
        const auto& invariants = field(node, "invariants").as_array();
        require(!state.empty() && state.size() <= 8 && !invariants.empty() && invariants.size() <= 8,
                "loop needs one to eight state values and invariants");
        vir::Loop cycle;
        cycle.loop = ++loops_;
        std::vector<vir::Expr> initial;
        std::vector<vir::PlaceRef> writes;
        auto head = decoder_.locals;
        for (const auto& entry : state) {
            const auto& triple = entry.as_array();
            require(triple.size() == 3, "expected state name, type and initializer");
            const auto name = identifier(triple.front());
            require(name != "result" && !head.contains(name) &&
                        !std::ranges::contains(decoder_.scope, name, &vir::Parameter::name),
                    "shadowed loop state");
            const auto type = decoder_.type(triple.at(1));
            auto value = decoder_.expression(triple.back());
            require(value.type == type, "loop initializer type mismatch");
            initial.push_back(std::move(value));
            const vir::Place place{{vir::PlaceRoot::Kind::Local, ++places_, 0}, {}, name};
            cycle.places.push_back(place);
            auto before = decoder_.fresh(type);
            before.node = writes.emplace_back(++versions_, place);
            cycle.operands.push_back(std::move(before));
            auto reference = decoder_.fresh(type);
            reference.node = vir::PlaceRef{++versions_, place};
            cycle.heads.push_back(versions_);
            head.emplace(name, std::move(reference));
        }
        decoder_.locals.swap(head);
        decoder_.executable = false;
        for (const auto& invariant : invariants)
            cycle.operands.push_back(decoder_.predicate(invariant));
        cycle.invariants = static_cast<std::uint32_t>(invariants.size());
        const auto& measure = field(node, "decreases");
        if (!measure.is_null()) {
            auto term = decoder_.expression(measure);
            require(term.type.is_integer() && !term.type.integer_type().is_signed, "loop measure needs N or unsigned");
            cycle.measures = 1;
            cycle.operands.push_back(std::move(term));
        }
        decoder_.executable = true;
        auto test = condition(field(node, "while"));
        const Frame frame{outer, cycle, field(node, "after"), decoder_.locals, level};
        auto body = path(field(node, "body"), &frame);
        auto exit = path(frame.after, outer);
        cycle.operands.push_back(branch(std::move(test), std::move(body), std::move(exit)));
        decoder_.locals.swap(head);
        auto result = decoder_.fresh(returned_);
        result.node = std::move(cycle);
        return decoder_.bind_values(std::move(result), initial, writes);
    }

    vir::Expr lower(const Value& node, const Frame* frame) {
        const auto& kind = field(node, "kind").as_string();
        if (kind == "loop")
            return loop(node, frame);
        if (kind == "if") {
            fields(node, {"kind", "at", "condition", "then", "else"});
            auto test = condition(field(node, "condition"));
            auto yes = path(field(node, "then"), frame);
            auto no = path(field(node, "else"), frame);
            return branch(std::move(test), std::move(yes), std::move(no));
        }
        if (kind == "break" || kind == "continue") {
            require(frame != nullptr, "jump outside loop body");
            return jump(node, *frame, kind == "continue");
        }
        require(kind == "return", "unknown loop control node");
        fields(node, {"kind", "at", "value"});
        auto value = decoder_.expression(field(node, "value"), 0, true);
        require(value.type == returned_, "loop return type mismatch");
        return value;
    }

  public:
    Control(Decoder& decoder, const vir::Type& returned) : decoder_(decoder), returned_(returned) {}
    vir::Expr path(const Value& node, const Frame* frame) {
        require(++expanded_ <= 64, "expanded control budget exceeded");
        const auto previous = decoder_.at;
        decoder_.at = position(field(node, "at"));
        auto result = lower(node, frame);
        decoder_.at = previous;
        return result;
    }
};
} // namespace

vir::Expr Decoder::structured_loop(const Value& body, const vir::Type& returned) {
    needs("loops");
    needs("loopControl");
    needs("branches");
    require(field(body, "kind").as_string() == "loop", "expected structured loop");
    return Control(*this, returned).path(body, nullptr);
}
} // namespace cppl::interchange::detail
