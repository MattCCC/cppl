#include "cppl/testing/kernel_model.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/host_float.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::testing::kernel_model {

namespace k = kernel;

namespace {

// Calls nest at most this deep before evaluation gives up. Definitions cannot
// recurse, so only a very long chain of them reaches it.
constexpr std::size_t kMaxDepth = 4096;

bool supported(const k::IntType& type) {
    return type.width >= 1 && type.width <= 64 &&
           (type.signedness == k::Signedness::Signed || type.signedness == k::Signedness::Unsigned);
}

// `@Z`, the integer type of width 0, signed (docs/KERNEL.md 3): its values are
// the integers themselves. The model computes them exactly in 128 bits and
// gives up, never wraps, where a result would leave them.
bool mathematical(const k::IntType& type) {
    return type.width == 0 && type.signedness == k::Signedness::Signed;
}

// 2^width, which every supported width keeps well inside a Wide.
Wide modulus(const k::IntType& type) {
    return Wide{1} << type.width;
}

// The low 64 bits of `value`'s two's-complement form.
std::uint64_t low_bits(Wide value) {
    return static_cast<std::uint64_t>(static_cast<k::WideUnsigned>(value));
}

// |value| for any value of a supported type: at most 2^64 - 1.
std::uint64_t magnitude(Wide value) {
    return value < 0 ? low_bits(-value) : low_bits(value);
}

std::uint64_t mix(std::uint64_t state, std::uint64_t value) {
    // SplitMix64's finalizer over the running state: deterministic and
    // platform independent, which is all an interpretation needs.
    state ^= value + 0x9e3779b97f4a7c15ULL + (state << 6) + (state >> 2);
    state ^= state >> 30;
    state *= 0xbf58476d1ce4e5b9ULL;
    state ^= state >> 27;
    state *= 0x94d049bb133111ebULL;
    state ^= state >> 31;
    return state;
}

std::uint64_t name_of(const k::Type& type) {
    std::uint64_t hash = 0xcbf29ce484222325ULL;
    for (const char c : k::describe(type)) {
        hash ^= static_cast<std::uint8_t>(c);
        hash *= 0x100000001b3ULL;
    }
    return hash;
}

bool is_boolean_value(Value value) {
    return value == 0 || value == 1;
}

} // namespace

std::string describe(Truth truth) {
    switch (truth) {
        case Truth::False:
            return "false";
        case Truth::True:
            return "true";
        case Truth::Unknown:
            return "unknown";
    }
    return "invalid";
}

namespace machine {

Wide lowest(const k::IntType& type) {
    return type.signedness == k::Signedness::Signed ? -(modulus(type) / 2) : Wide{0};
}

Wide highest(const k::IntType& type) {
    return type.signedness == k::Signedness::Signed ? modulus(type) / 2 - 1 : modulus(type) - 1;
}

Wide wrap(const k::IntType& type, Wide value) {
    const auto residue =
        static_cast<Wide>(static_cast<k::WideUnsigned>(value) & static_cast<k::WideUnsigned>(modulus(type) - 1));
    return residue > highest(type) ? residue - modulus(type) : residue;
}

Wide add(const k::IntType& type, Wide lhs, Wide rhs) {
    return wrap(type, lhs + rhs);
}

Wide subtract(const k::IntType& type, Wide lhs, Wide rhs) {
    return wrap(type, lhs - rhs);
}

Wide multiply(const k::IntType& type, Wide lhs, Wide rhs) {
    // Unsigned 64-bit multiplication is exact modulo 2^64, and so modulo
    // 2^width for every supported width.
    const std::uint64_t product = low_bits(lhs) * low_bits(rhs);
    return wrap(type, static_cast<Wide>(product));
}

Wide quotient(const k::IntType& type, Wide lhs, Wide rhs) {
    if (rhs == 0) {
        return 0;
    }
    const Wide exact{magnitude(lhs) / magnitude(rhs)};
    return wrap(type, (lhs < 0) != (rhs < 0) ? -exact : exact);
}

Wide remainder(Wide lhs, Wide rhs) {
    if (rhs == 0) {
        return lhs;
    }
    const Wide rest{magnitude(lhs) % magnitude(rhs)};
    return lhs < 0 ? -rest : rest;
}

bool fits(const k::IntType& type, k::PrimOp op, Wide lhs, Wide rhs) {
    Wide exact = 0;
    switch (op) {
        case k::PrimOp::AddFits:
            exact = lhs + rhs;
            break;
        case k::PrimOp::SubFits:
            exact = lhs - rhs;
            break;
        case k::PrimOp::MulFits:
            // A product too large for 128 bits is far outside every type.
            if (__builtin_mul_overflow(lhs, rhs, &exact)) {
                return false;
            }
            break;
        default:
            return false;
    }
    return exact >= lowest(type) && exact <= highest(type);
}

} // namespace machine

namespace {

// The primitives at `@Z`, by the arithmetic of the integers: exact sums,
// differences and products, the quotient truncated toward zero with `x / 0`
// equal to 0, and the remainder `x` less the quotient times the divisor. A
// result beyond 128 bits is unknown. Representability and negation are not
// primitives of `@Z`, so they have no value there.
std::optional<Wide> integer_primitive(k::PrimOp op, std::span<const Value> operands) {
    Wide out = 0;
    if (op == k::PrimOp::Convert) {
        return operands.size() == 1 ? std::optional{operands[0]} : std::nullopt;
    }
    if (operands.size() != 2) {
        return std::nullopt;
    }
    const Wide lhs = operands[0];
    const Wide rhs = operands[1];
    switch (op) {
        case k::PrimOp::AddWrap:
            return __builtin_add_overflow(lhs, rhs, &out) ? std::nullopt : std::optional{out};
        case k::PrimOp::SubWrap:
            return __builtin_sub_overflow(lhs, rhs, &out) ? std::nullopt : std::optional{out};
        case k::PrimOp::MulWrap:
            return __builtin_mul_overflow(lhs, rhs, &out) ? std::nullopt : std::optional{out};
        case k::PrimOp::Quotient:
            if (rhs == 0) {
                return Wide{0};
            }
            if (rhs == -1) {
                return __builtin_sub_overflow(Wide{0}, lhs, &out) ? std::nullopt : std::optional{out};
            }
            return lhs / rhs;
        case k::PrimOp::Remainder:
            if (rhs == 0) {
                return lhs;
            }
            return rhs == -1 ? Wide{0} : lhs % rhs;
        default:
            return std::nullopt;
    }
}

} // namespace

Evaluator::Evaluator(const k::Context& context, Model model) : context_(context), model_(model) {}

std::optional<Value> Evaluator::value(const k::Term& term, std::span<const Value> environment) {
    return evaluate(term, environment, 0);
}

std::optional<Value> Evaluator::observe(const k::Type& domain, std::uint64_t selector, Value subject,
                                        const k::Type& result) const {
    std::uint64_t hash = mix(model_.seed, name_of(domain));
    hash = mix(hash, selector);
    hash = mix(hash, low_bits(subject));
    if (result.is_integer()) {
        const k::IntType& type = result.integer_type();
        if (mathematical(type)) {
            return Wide{static_cast<std::int64_t>(hash)};
        }
        if (!supported(type)) {
            return std::nullopt;
        }
        return machine::wrap(type, Wide{hash});
    }
    if (model_.abstract_carrier == 0) {
        return std::nullopt;
    }
    return Wide{hash % model_.abstract_carrier};
}

namespace {

bool host_canonical(k::FloatFormat format, std::uint64_t bits) {
    const unsigned fraction = format == k::FloatFormat::Binary32 ? 23 : 52;
    const std::uint64_t top = format == k::FloatFormat::Binary32 ? 0xFF : 0x7FF;
    const unsigned width = format == k::FloatFormat::Binary32 ? 32 : 64;
    if (width == 32 && (bits >> 32U) != 0) {
        return false;
    }
    const bool special = ((bits >> fraction) & top) == top;
    const bool payload = (bits & ((std::uint64_t{1} << fraction) - 1)) != 0;
    return !special || !payload || bits == host_float::nan_bits(format);
}

// A float primitive by the host's IEEE 754 hardware: an oracle apart from the
// kernel's evaluation. A truncation or conversion does not say its operand's
// format, so the model leaves both undecided.
std::optional<Value> host_primitive(const k::FloatPrim& node, std::span<const Value> operands) {
    if (node.arguments.size() != k::arity(node.op) || node.op == k::FloatOp::FTrunc ||
        node.op == k::FloatOp::FConvert || !node.type.is_float()) {
        return std::nullopt;
    }
    const k::FloatFormat format = std::get<k::FloatType>(node.type.node).format;
    if (node.op == k::FloatOp::FOfInt) {
        return Wide{host_float::of_int(format, operands[0])};
    }
    const auto x = static_cast<std::uint64_t>(operands[0]);
    const auto y = operands.size() == 2 ? static_cast<std::uint64_t>(operands[1]) : x;
    if (k::yields_boolean(node.op)) {
        return Wide{host_float::predicate(node.op, format, x, y) ? 1 : 0};
    }
    return Wide{host_float::apply(node.op, format, x, y)};
}

// Floats a quantifier is tried at: the zeros, ones, the least subnormal, the
// greatest finite value, the infinities and NaN, and a few between.
std::vector<Value> float_samples(k::FloatFormat format) {
    const bool narrow = format == k::FloatFormat::Binary32;
    const std::uint64_t sign = narrow ? 0x8000'0000U : 0x8000'0000'0000'0000U;
    const std::uint64_t one = narrow ? 0x3F80'0000U : 0x3FF0'0000'0000'0000U;
    const std::uint64_t largest = narrow ? 0x7F7F'FFFFU : 0x7FEF'FFFF'FFFF'FFFFU;
    const std::uint64_t infinity = narrow ? 0x7F80'0000U : 0x7FF0'0000'0000'0000U;
    const std::uint64_t three_halves = narrow ? 0x3FC0'0000U : 0x3FF8'0000'0000'0000U;
    std::vector<Value> values;
    for (const std::uint64_t magnitude : {std::uint64_t{0}, one, std::uint64_t{1}, largest, infinity, three_halves}) {
        values.emplace_back(Wide{magnitude});
        values.emplace_back(Wide{magnitude | sign});
    }
    values.emplace_back(Wide{host_float::nan_bits(format)});
    return values;
}

} // namespace

std::optional<Value> Evaluator::evaluate(const k::Term& term, std::span<const Value> environment, std::size_t depth) {
    if (spent_ == model_.budget) {
        exhausted_ = true;
        return std::nullopt;
    }
    ++spent_;
    if (depth > kMaxDepth) {
        return std::nullopt;
    }

    return std::visit(
        [&](const auto& node) -> std::optional<Value> {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, k::Var>) {
                if (node.index.value >= environment.size()) {
                    return std::nullopt;
                }
                return environment[environment.size() - 1 - node.index.value];

            } else if constexpr (std::is_same_v<Node, k::Literal>) {
                if (mathematical(node.type)) {
                    return node.value;
                }
                if (!supported(node.type) || node.value < machine::lowest(node.type) ||
                    node.value > machine::highest(node.type)) {
                    return std::nullopt;
                }
                return node.value;

            } else if constexpr (std::is_same_v<Node, k::Call>) {
                const k::Definition* definition = context_.lookup(node.callee);
                if (definition == nullptr || definition->parameters.size() != node.arguments.size()) {
                    return std::nullopt;
                }
                std::vector<Value> arguments;
                arguments.reserve(node.arguments.size());
                for (const k::Term& argument : node.arguments) {
                    auto evaluated = evaluate(argument, environment, depth + 1);
                    if (!evaluated) {
                        return std::nullopt;
                    }
                    arguments.push_back(*evaluated);
                }
                // Parameters are bound outermost first, exactly as an
                // environment lists binders.
                return evaluate(definition->body, arguments, depth + 1);

            } else if constexpr (std::is_same_v<Node, k::Projection>) {
                if (!node.domain.is_value() || node.arguments.size() != 1) {
                    return std::nullopt;
                }
                const auto& signature = std::get<k::ValueType>(node.domain.node);
                if (node.index >= signature.projections.size()) {
                    return std::nullopt;
                }
                auto subject = evaluate(node.arguments[0], environment, depth + 1);
                if (!subject) {
                    return std::nullopt;
                }
                return observe(node.domain, node.index, *subject, signature.projections[node.index]);

            } else if constexpr (std::is_same_v<Node, k::Element>) {
                if (node.arguments.size() != 2) {
                    return std::nullopt;
                }
                // RFC 0036. The kernel checks the key's type. The independent
                // model supplies a total function of the subject and key.
                const k::Type* result = nullptr;
                if (const auto* indexed = std::get_if<k::IndexedType>(&node.domain.node);
                    indexed && indexed->element.size() == 1) {
                    result = &indexed->element.front();
                } else if (const auto* keyed = std::get_if<k::ValueType>(&node.domain.node);
                           keyed && keyed->identity == "cppl:math:lookup" && keyed->projections.size() == 2) {
                    result = &keyed->projections.back();
                } else {
                    return std::nullopt;
                }
                auto subject = evaluate(node.arguments[0], environment, depth + 1);
                auto index = evaluate(node.arguments[1], environment, depth + 1);
                if (!subject || !index) {
                    return std::nullopt;
                }
                // An element is a function of the index's value, whatever term
                // denotes it: 128 bits of it are folded into the selector.
                const auto bits = static_cast<k::WideUnsigned>(*index);
                const std::uint64_t selector =
                    mix(static_cast<std::uint64_t>(bits), static_cast<std::uint64_t>(bits >> 64));
                return observe(node.domain, selector, *subject, *result);

            } else if constexpr (std::is_same_v<Node, k::FloatLiteral>) {
                // A float is its encoding, a NaN only the one NaN (RFC 0030).
                if (!host_canonical(node.format, node.bits)) {
                    return std::nullopt;
                }
                return Wide{node.bits};

            } else {
                static_assert(std::is_same_v<Node, k::Prim> || std::is_same_v<Node, k::FloatPrim>);
                // Select is ternary. All other primitives take one or two
                // arguments. Keep operands on the stack across assignments.
                std::array<Value, 3> buffer{};
                if (node.arguments.size() > buffer.size())
                    return std::nullopt;
                auto operands = std::span{buffer}.first(node.arguments.size());
                for (std::size_t i = 0; i < operands.size(); ++i) {
                    auto evaluated = evaluate(node.arguments[i], environment, depth + 1);
                    if (!evaluated) {
                        return std::nullopt;
                    }
                    operands[i] = *evaluated;
                }
                if constexpr (std::is_same_v<Node, k::FloatPrim>) {
                    return host_primitive(node, operands);
                } else {
                    const k::IntType& type = node.type;
                    if (!supported(type) && !mathematical(type))
                        return std::nullopt;
                    const auto binary = [&]() {
                        return operands.size() == 2;
                    };
                    const bool ordered = node.op == k::PrimOp::Equal || node.op == k::PrimOp::NotEqual ||
                                         node.op == k::PrimOp::Less || node.op == k::PrimOp::LessEqual ||
                                         node.op == k::PrimOp::Greater || node.op == k::PrimOp::GreaterEqual ||
                                         node.op == k::PrimOp::Select;
                    if (mathematical(type) && !ordered) {
                        return integer_primitive(node.op, operands);
                    }
                    switch (node.op) {
                        case k::PrimOp::AddWrap:
                            return binary() ? std::optional{machine::add(type, operands[0], operands[1])}
                                            : std::nullopt;
                        case k::PrimOp::SubWrap:
                            return binary() ? std::optional{machine::subtract(type, operands[0], operands[1])}
                                            : std::nullopt;
                        case k::PrimOp::MulWrap:
                            return binary() ? std::optional{machine::multiply(type, operands[0], operands[1])}
                                            : std::nullopt;
                        case k::PrimOp::Equal:
                            return binary() ? std::optional{Wide{operands[0] == operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::NotEqual:
                            return binary() ? std::optional{Wide{operands[0] != operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::Less:
                            return binary() ? std::optional{Wide{operands[0] < operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::LessEqual:
                            return binary() ? std::optional{Wide{operands[0] <= operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::Greater:
                            return binary() ? std::optional{Wide{operands[0] > operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::GreaterEqual:
                            return binary() ? std::optional{Wide{operands[0] >= operands[1] ? 1 : 0}} : std::nullopt;
                        case k::PrimOp::Not:
                            if (operands.size() != 1 || !is_boolean_value(operands[0])) {
                                return std::nullopt;
                            }
                            return Wide{1} - operands[0];
                        case k::PrimOp::Select:
                            if (operands.size() != 3 || !is_boolean_value(operands[0])) {
                                return std::nullopt;
                            }
                            return operands[0] == 1 ? operands[1] : operands[2];
                        case k::PrimOp::AddFits:
                        case k::PrimOp::SubFits:
                        case k::PrimOp::MulFits:
                            return binary()
                                       ? std::optional{Wide{machine::fits(type, node.op, operands[0], operands[1])}}
                                       : std::nullopt;
                        case k::PrimOp::Quotient:
                            return binary() ? std::optional{machine::quotient(type, operands[0], operands[1])}
                                            : std::nullopt;
                        case k::PrimOp::Remainder:
                            return binary() ? std::optional{machine::remainder(operands[0], operands[1])}
                                            : std::nullopt;
                        case k::PrimOp::Convert:
                            if (operands.size() != 1) {
                                return std::nullopt;
                            }
                            return machine::wrap(type, operands[0]);
                    }
                    return std::nullopt;
                }
            }
        },
        term.node);
}

std::vector<Value> Evaluator::domain(const k::Type& type, bool& exhaustive) const {
    std::vector<Value> values;
    if (type.is_float()) {
        // Sampled, so a quantifier over floats is refuted or undecided.
        exhaustive = false;
        return float_samples(std::get<k::FloatType>(type.node).format);
    }
    if (!type.is_integer()) {
        exhaustive = true;
        for (std::uint32_t element = 0; element < model_.abstract_carrier; ++element) {
            values.emplace_back(element);
        }
        return values;
    }
    const k::IntType& integer = type.integer_type();
    if (mathematical(integer)) {
        // The integers are sampled: around zero, at every machine type's
        // edges, beyond them, and at a few seeded values of varying size.
        exhaustive = false;
        const Wide two64 = Wide{1} << 64;
        values = {
            -(Wide{1} << 100), -two64, -two64 / 2 - 1, -256, -129, -128, -2, -1, 0, 1, 2, 127, 128, 255, 256, two64 / 2,
            two64 - 1,         two64,  Wide{1} << 100};
        std::uint64_t state = mix(model_.seed, name_of(type));
        for (int sample = 0; sample < 4; ++sample) {
            state = mix(state, static_cast<std::uint64_t>(sample));
            const auto shift = static_cast<unsigned>(state % 64U);
            values.push_back(static_cast<Wide>(static_cast<std::int64_t>(state)) >> shift);
        }
        std::ranges::sort(values);
        const auto [first, last] = std::ranges::unique(values);
        values.erase(first, last);
        return values;
    }
    if (!supported(integer)) {
        exhaustive = false;
        return values;
    }
    const Wide least = machine::lowest(integer);
    const Wide greatest = machine::highest(integer);
    if (integer.width <= model_.enumerated_width) {
        exhaustive = true;
        for (Wide value = least; value <= greatest; ++value) {
            values.push_back(value);
        }
        return values;
    }
    exhaustive = false;
    for (const Wide candidate : {least, least + 1, Wide{-1}, Wide{0}, Wide{1}, Wide{2}, greatest - 1, greatest}) {
        if (candidate >= least && candidate <= greatest) {
            values.push_back(candidate);
        }
    }
    std::uint64_t state = mix(model_.seed, name_of(type));
    for (int sample = 0; sample < 4; ++sample) {
        state = mix(state, static_cast<std::uint64_t>(sample));
        values.push_back(machine::wrap(integer, Wide{state}));
    }
    std::ranges::sort(values);
    const auto [first, last] = std::ranges::unique(values);
    values.erase(first, last);
    return values;
}

namespace {

// Independent of the kernel's substitution code. A call reads its caller
// only through the actual arguments. Descending under a quantifier shifts
// the variable being tracked, including in an existential's body.
bool reads(const k::Term& term, std::size_t target) {
    return std::visit(
        [target](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, k::Var>)
                return node.index.value == target;
            else if constexpr (requires { node.arguments; })
                return std::ranges::any_of(node.arguments,
                                           [target](const auto& child) { return reads(child, target); });
            else {
                static_assert(std::is_same_v<Node, k::Literal> || std::is_same_v<Node, k::FloatLiteral>);
                return false;
            }
        },
        term.node);
}

bool reads(const k::Proposition& proposition, std::size_t target) {
    return std::visit(
        [target](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, k::Eq>)
                return reads(node.lhs, target) || reads(node.rhs, target);
            else if constexpr (std::is_same_v<Node, k::Forall> || std::is_same_v<Node, k::Exists>)
                return reads(*node.body, target + 1);
            else if constexpr (std::is_same_v<Node, k::Implies>)
                return reads(*node.premise, target) || reads(*node.conclusion, target);
            else if constexpr (std::is_same_v<Node, k::And> || std::is_same_v<Node, k::Or>)
                return reads(*node.left, target) || reads(*node.right, target);
            else {
                static_assert(std::is_same_v<Node, k::Falsity>);
                return false;
            }
        },
        proposition.node);
}

} // namespace

// Keep allocations local to a single traversal. A nested quantifier is
// visited once per assignment of the outer variables. Its finite domain
// stays fixed, but its environment must be refreshed on every visit.
class Evaluator::TruthEvaluation {
  public:
    explicit TruthEvaluation(Evaluator& evaluator) : evaluator_(evaluator) {}

    Truth truth(const k::Proposition& proposition, std::span<const Value> environment);

  private:
    struct Frame {
        std::vector<Value> values;
        std::vector<Value> extended;
        bool exhaustive = false;
        bool independent = false;
    };

    Truth quantify(const k::Type& binder, const k::Proposition& body, std::span<const Value> environment,
                   Truth decisive) {
        // The proposition tree owns the binders throughout this traversal.
        // Inserting a nested frame must leave the outer frame valid.
        auto [position, fresh] = frames_.try_emplace(&binder);
        auto& frame = position->second;
        if (fresh) {
            ++evaluator_.domains_;
            frame.values = evaluator_.domain(binder, frame.exhaustive);
            frame.independent = frame.values.size() > 1 && !reads(body, 0);
        }
        frame.extended.resize(environment.size() + 1);
        std::ranges::copy(environment, frame.extended.begin());
        bool certain = frame.exhaustive;
        for (std::size_t i = 0; i < frame.values.size(); ++i) {
            ++evaluator_.assignments_;
            frame.extended.back() = frame.values[i];
            const auto before = evaluator_.spent_;
            const auto result = truth(body, frame.extended);
            if (result == decisive)
                return decisive;
            if (result == Truth::Unknown)
                certain = false;
            if (evaluator_.exhausted())
                return Truth::Unknown;
            if (frame.independent) {
                // Every remaining complete iteration follows the same
                // path. Charge each of them. Evaluate a final incomplete
                // iteration normally, including its short circuits.
                const auto cost = evaluator_.spent_ - before;
                if (cost == 0)
                    break;
                const auto repeats = (evaluator_.model_.budget - evaluator_.spent_) / cost;
                const auto skip = std::min<std::uint64_t>(repeats, frame.values.size() - i - 1);
                evaluator_.spent_ += skip * cost;
                i += static_cast<std::size_t>(skip);
            }
        }
        if (!certain)
            return Truth::Unknown;
        return decisive == Truth::False ? Truth::True : Truth::False;
    }

    Evaluator& evaluator_;
    std::map<const k::Type*, Frame> frames_;
};

Truth Evaluator::TruthEvaluation::truth(const k::Proposition& proposition, std::span<const Value> environment) {
    if (evaluator_.exhausted()) {
        return Truth::Unknown;
    }

    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        const auto lhs = evaluator_.value(equality->lhs, environment);
        const auto rhs = evaluator_.value(equality->rhs, environment);
        if (!lhs || !rhs) {
            return Truth::Unknown;
        }
        return *lhs == *rhs ? Truth::True : Truth::False;
    }

    if (const auto* quantified = std::get_if<k::Forall>(&proposition.node)) {
        return quantify(quantified->binder, *quantified->body, environment, Truth::False);
    }

    if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        const Truth premise = truth(*implication->premise, environment);
        if (premise == Truth::False) {
            return Truth::True;
        }
        const Truth conclusion = truth(*implication->conclusion, environment);
        if (conclusion == Truth::True) {
            return Truth::True;
        }
        if (premise == Truth::True && conclusion == Truth::False) {
            return Truth::False;
        }
        return Truth::Unknown;
    }

    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        const Truth left = truth(*conjunction->left, environment);
        if (left == Truth::False) {
            return Truth::False;
        }
        const Truth right = truth(*conjunction->right, environment);
        if (right == Truth::False) {
            return Truth::False;
        }
        return left == Truth::True && right == Truth::True ? Truth::True : Truth::Unknown;
    }

    if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        const Truth left = truth(*disjunction->left, environment);
        if (left == Truth::True) {
            return Truth::True;
        }
        const Truth right = truth(*disjunction->right, environment);
        if (right == Truth::True) {
            return Truth::True;
        }
        return left == Truth::False && right == Truth::False ? Truth::False : Truth::Unknown;
    }

    // An existential holds when some value of its binder satisfies the body,
    // and fails only when every value is known to falsify it.
    if (const auto* existential = std::get_if<k::Exists>(&proposition.node)) {
        return quantify(existential->binder, *existential->body, environment, Truth::True);
    }

    static_assert(std::variant_size_v<decltype(k::Proposition::node)> == 7,
                  "a proposition former was added: give it a meaning in the kernel model");
    if (std::holds_alternative<k::Falsity>(proposition.node)) {
        return Truth::False;
    }
    return Truth::Unknown;
}

Truth Evaluator::truth(const k::Proposition& proposition, std::span<const Value> environment) {
    return TruthEvaluation(*this).truth(proposition, environment);
}

} // namespace cppl::testing::kernel_model
