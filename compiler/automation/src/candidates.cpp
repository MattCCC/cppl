#include "candidates.hpp"

#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <ranges>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

// Terms are walked with an explicit stack, so a deep term costs memory, not
// stack.
void collect_literals(const kernel::Term& root, Literals& literals) {
    std::vector<const kernel::Term*> pending{&root};
    while (!pending.empty()) {
        const kernel::Term* term = pending.back();
        pending.pop_back();
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, kernel::Literal>) {
                    literals.integers.push_back(node);
                } else if constexpr (std::is_same_v<Node, kernel::FloatLiteral>) {
                    literals.floats.push_back(node);
                } else if constexpr (!std::is_same_v<Node, kernel::Var>) {
                    for (const kernel::Term& argument : std::views::reverse(node.arguments)) {
                        pending.push_back(&argument);
                    }
                }
            },
            term->node);
    }
}

// The values an integer is tried at, the likeliest to refute a claim about
// machine integers first: small values and the edges of the type, then every
// literal of the type the goal mentions and its neighbours.
std::vector<kernel::Wide> integer_candidates(const kernel::Type& type, const std::vector<kernel::Literal>& literals,
                                             std::size_t most) {
    std::vector<kernel::Wide> candidates;
    for (const int value : {0, 1, 2, -1, -2}) {
        offer(candidates, type, value, most);
    }
    const kernel::IntType& integer = type.integer_type();
    if (kernel::is_machine(integer)) {
        const auto least = kernel::minimum_value(integer);
        const auto greatest = kernel::maximum_value(integer);
        for (const auto value : {least, least + 1, greatest, greatest - 1}) {
            offer(candidates, type, value, most);
        }
    }
    for (const kernel::Literal& literal : literals) {
        // A literal outside its type is malformed, and has no neighbours.
        if (literal.type == integer && kernel::is_representable(integer, literal.value)) {
            offer(candidates, type, literal.value, most);
            if (literal.value > -kernel::kUnboundedMagnitude) {
                offer(candidates, type, literal.value - 1, most);
            }
            if (literal.value < kernel::kUnboundedMagnitude) {
                offer(candidates, type, literal.value + 1, most);
            }
        }
    }
    // Conversions often put the comparison's literal at a different
    // width than the parameter. Try those after the original candidates.
    for (const auto& literal : literals) {
        if (literal.type != integer && kernel::is_representable(literal.type, literal.value)) {
            offer(candidates, type, literal.value, most);
        }
    }
    return candidates;
}

// SPEC: FLOAT-001. Work entirely on encodings. Each proposed value,
// including neighbours of source literals, must be a canonical core literal.
std::vector<kernel::Wide> float_candidates(kernel::FloatFormat format,
                                           const std::vector<kernel::FloatLiteral>& literals, std::size_t most) {
    using Bits = std::uint64_t;
    const bool single = format == kernel::FloatFormat::Binary32;
    const Bits sign = Bits{1} << (single ? 31U : 63U);
    const Bits infinity = single ? 0x7f800000ULL : 0x7ff0000000000000ULL;
    const Bits one = single ? 0x3f800000ULL : 0x3ff0000000000000ULL;
    const Bits normal = Bits{1} << (single ? 23U : 52U);
    const auto type = kernel::Type::floating(format);
    std::vector<kernel::Wide> candidates;
    for (const auto magnitude : {Bits{0}, one, infinity, infinity - 1, Bits{1}, normal, normal - 1}) {
        offer(candidates, type, magnitude, most);
        offer(candidates, type, sign | magnitude, most);
    }
    offer(candidates, type, infinity | (normal >> 1U), most);
    for (const auto& literal : literals) {
        if (literal.format == format && kernel::float_literal_type(literal)) {
            offer(candidates, type, literal.bits, most);
            if (literal.bits > 0) {
                offer(candidates, type, literal.bits - 1, most);
            }
            if (literal.bits < std::numeric_limits<Bits>::max()) {
                offer(candidates, type, literal.bits + 1, most);
            }
        }
    }
    return candidates;
}

} // namespace

void collect_literals(const kernel::Proposition& root, Literals& literals) {
    std::vector<const kernel::Proposition*> pending{&root};
    while (!pending.empty()) {
        const kernel::Proposition* proposition = pending.back();
        pending.pop_back();
        if (const auto* equality = std::get_if<kernel::Eq>(&proposition->node)) {
            collect_literals(equality->lhs, literals);
            collect_literals(equality->rhs, literals);
        } else if (const auto* quantified = std::get_if<kernel::Forall>(&proposition->node)) {
            pending.push_back(&*quantified->body);
        } else if (const auto* witnessed = std::get_if<kernel::Exists>(&proposition->node)) {
            pending.push_back(&*witnessed->body);
        } else if (const auto* implication = std::get_if<kernel::Implies>(&proposition->node)) {
            pending.push_back(&*implication->conclusion);
            pending.push_back(&*implication->premise);
        } else if (const auto* conjunction = std::get_if<kernel::And>(&proposition->node)) {
            pending.push_back(&*conjunction->right);
            pending.push_back(&*conjunction->left);
        } else if (const auto* disjunction = std::get_if<kernel::Or>(&proposition->node)) {
            pending.push_back(&*disjunction->right);
            pending.push_back(&*disjunction->left);
        }
    }
}

std::optional<kernel::Term> literal_at(const kernel::Type& type, kernel::Wide value) {
    if (type.is_integer() && kernel::is_representable(type.integer_type(), value)) {
        return kernel::Term::literal(type.integer_type(), value);
    }
    if (const auto* floating = std::get_if<kernel::FloatType>(&type.node);
        floating != nullptr && value >= 0 && value <= std::numeric_limits<std::uint64_t>::max()) {
        const auto bits = static_cast<std::uint64_t>(value);
        if (kernel::float_literal_type({floating->format, bits})) {
            return kernel::Term::float_literal(floating->format, bits);
        }
    }
    return std::nullopt;
}

std::optional<kernel::Wide> value_of_literal(const kernel::Term& literal) {
    if (const auto* integer = std::get_if<kernel::Literal>(&literal.node)) {
        return integer->value;
    }
    if (const auto* floating = std::get_if<kernel::FloatLiteral>(&literal.node)) {
        return kernel::Wide{floating->bits};
    }
    return std::nullopt;
}

void offer(std::vector<kernel::Wide>& candidates, const kernel::Type& type, kernel::Wide value, std::size_t most) {
    if (candidates.size() < most && literal_at(type, value) && !std::ranges::contains(candidates, value)) {
        candidates.push_back(value);
    }
}

std::vector<kernel::Wide> candidates_for(const kernel::Type& type, const Literals& literals, std::size_t most) {
    if (const auto* floating = std::get_if<kernel::FloatType>(&type.node)) {
        return float_candidates(floating->format, literals.floats, most);
    }
    if (type.is_integer()) {
        return integer_candidates(type, literals.integers, most);
    }
    return {};
}

} // namespace cppl::automation
