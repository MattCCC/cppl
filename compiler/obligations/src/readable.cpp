#include "cppl/obligations/readable.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/math_domain.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <system_error>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

namespace k = kernel;

// A description deeper than this is elided; the kernel's own is complete.
constexpr unsigned kMaxDepth = 256;

// How tightly a phrase binds, weakest first, in C++'s order.
enum class Strength : std::uint8_t {
    Quantified,
    Implication,
    Choice,
    Either,
    Both,
    Equality,
    Order,
    Sum,
    Product,
    Unary,
    Whole,
};

struct Phrase {
    std::string text;
    Strength strength = Strength::Whole;
};

std::string_view infix(k::PrimOp op) {
    switch (op) {
        case k::PrimOp::AddWrap:
        case k::PrimOp::AddFits:
            return " + ";
        case k::PrimOp::SubWrap:
        case k::PrimOp::SubFits:
            return " - ";
        case k::PrimOp::MulWrap:
        case k::PrimOp::MulFits:
            return " * ";
        case k::PrimOp::Quotient:
            return " / ";
        case k::PrimOp::Remainder:
            return " % ";
        case k::PrimOp::Equal:
            return " == ";
        case k::PrimOp::NotEqual:
            return " != ";
        case k::PrimOp::Less:
            return " < ";
        case k::PrimOp::LessEqual:
            return " <= ";
        case k::PrimOp::Greater:
            return " > ";
        case k::PrimOp::GreaterEqual:
            return " >= ";
        case k::PrimOp::Not:
        case k::PrimOp::Select:
        case k::PrimOp::Convert:
            break;
    }
    return "";
}

k::PrimOp opposite(k::PrimOp op) {
    switch (op) {
        case k::PrimOp::Equal:
            return k::PrimOp::NotEqual;
        case k::PrimOp::NotEqual:
            return k::PrimOp::Equal;
        case k::PrimOp::Less:
            return k::PrimOp::GreaterEqual;
        case k::PrimOp::GreaterEqual:
            return k::PrimOp::Less;
        case k::PrimOp::LessEqual:
            return k::PrimOp::Greater;
        case k::PrimOp::Greater:
            return k::PrimOp::LessEqual;
        default:
            return op;
    }
}

bool boolean(const k::Type& type) {
    return type == k::Type{k::kBoolean};
}

const k::Literal* truth(const k::Term& term) {
    const auto* literal = std::get_if<k::Literal>(&term.node);
    return literal != nullptr && literal->type == k::kBoolean ? literal : nullptr;
}

template <typename Number> std::string decimal(Number value) {
    std::array<char, 64> text{};
    const std::to_chars_result written = std::to_chars(text.data(), text.data() + text.size(), value);
    std::string spelled(text.data(), written.ptr);
    if (spelled.find_first_of(".ein") == std::string::npos) {
        spelled += ".0";
    }
    return spelled;
}

class Writer {
  public:
    Writer(const k::Context& context, const Observations& observations, std::vector<std::string> names)
        : context_(context),
          observations_(observations),
          names_(std::move(names)) {}

    std::string claim(const k::Proposition& proposition) {
        return stated(proposition, 0).text;
    }

  private:
    static std::string within(Phrase phrase, Strength least) {
        return phrase.strength < least ? "(" + std::move(phrase.text) + ")" : std::move(phrase.text);
    }

    static Strength above(Strength strength) {
        return static_cast<Strength>(static_cast<std::uint8_t>(strength) + 1);
    }

    // `a op b` for an operator that groups to the left.
    static Phrase joined(Phrase left, std::string_view between, Phrase right, Strength strength) {
        std::string text = within(std::move(left), strength);
        text += between;
        text += within(std::move(right), above(strength));
        return Phrase{std::move(text), strength};
    }

    static Phrase negated(Phrase phrase) {
        return Phrase{"!" + within(std::move(phrase), Strength::Unary), Strength::Unary};
    }

    Phrase applied(std::string text, const std::vector<k::Term>& arguments, unsigned depth) {
        text += "(";
        for (std::size_t index = 0; index < arguments.size(); ++index) {
            text += (index == 0 ? "" : ", ") + value(arguments[index], depth).text;
        }
        return Phrase{text + ")", Strength::Whole};
    }

    // What holds where the boolean `term` is `positive`.
    Phrase condition(const k::Term& term, bool positive, unsigned depth) {
        if (depth > kMaxDepth) {
            return Phrase{"...", Strength::Whole};
        }
        if (const auto* literal = truth(term)) {
            return Phrase{(literal->value != 0) == positive ? "true" : "false", Strength::Whole};
        }
        if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
            const std::vector<k::Term>& arguments = primitive->arguments;
            if (primitive->op == k::PrimOp::Not && arguments.size() == 1) {
                return condition(arguments.front(), !positive, depth + 1);
            }
            if (k::is_comparison(primitive->op) && arguments.size() == 2) {
                const k::PrimOp op = positive ? primitive->op : opposite(primitive->op);
                const bool equality = op == k::PrimOp::Equal || op == k::PrimOp::NotEqual;
                return joined(value(arguments[0], depth + 1), infix(op), value(arguments[1], depth + 1),
                              equality ? Strength::Equality : Strength::Order);
            }
            if (k::is_representability(primitive->op) && arguments.size() == 2) {
                const Strength strength = primitive->op == k::PrimOp::MulFits ? Strength::Product : Strength::Sum;
                return Phrase{joined(value(arguments[0], depth + 1), infix(primitive->op),
                                     value(arguments[1], depth + 1), strength)
                                      .text +
                                  (positive ? " fits " : " does not fit ") + k::describe(primitive->type),
                              Strength::Equality};
            }
            if (primitive->op == k::PrimOp::Select && arguments.size() == 3) {
                return chosen(arguments, positive, depth);
            }
        }
        if (const auto* floating = std::get_if<k::FloatPrim>(&term.node); floating != nullptr && !positive) {
            return negated(compared(*floating, depth));
        }
        Phrase phrase = value(term, depth);
        return positive ? std::move(phrase) : negated(std::move(phrase));
    }

    // A choice between two booleans, as `&&` and `||` where it is one.
    Phrase chosen(const std::vector<k::Term>& arguments, bool positive, unsigned depth) {
        const k::Literal* taken = truth(arguments[1]);
        const k::Literal* otherwise = truth(arguments[2]);
        if (otherwise != nullptr && taken == nullptr) {
            // `c ? a : false` is `c && a`, and `c ? a : true` is `!c || a`.
            const bool both = otherwise->value == 0;
            Phrase phrase = both ? joined(condition(arguments[0], true, depth + 1), " && ",
                                          condition(arguments[1], true, depth + 1), Strength::Both)
                                 : joined(condition(arguments[0], false, depth + 1), " || ",
                                          condition(arguments[1], true, depth + 1), Strength::Either);
            return positive ? std::move(phrase) : negated(std::move(phrase));
        }
        if (taken != nullptr && otherwise == nullptr) {
            // `c ? true : a` is `c || a`, and `c ? false : a` is `!c && a`.
            const bool either = taken->value != 0;
            Phrase phrase = either ? joined(condition(arguments[0], true, depth + 1), " || ",
                                            condition(arguments[2], true, depth + 1), Strength::Either)
                                   : joined(condition(arguments[0], false, depth + 1), " && ",
                                            condition(arguments[2], true, depth + 1), Strength::Both);
            return positive ? std::move(phrase) : negated(std::move(phrase));
        }
        if (taken != nullptr && otherwise != nullptr && taken->value != otherwise->value) {
            return condition(arguments[0], (taken->value != 0) == positive, depth + 1);
        }
        Phrase phrase = selected(condition(arguments[0], true, depth + 1), condition(arguments[1], true, depth + 1),
                                 condition(arguments[2], true, depth + 1));
        return positive ? std::move(phrase) : negated(std::move(phrase));
    }

    static Phrase selected(Phrase on, Phrase taken, Phrase otherwise) {
        return Phrase{within(std::move(on), Strength::Either) + " ? " + std::move(taken.text) + " : " +
                          within(std::move(otherwise), Strength::Choice),
                      Strength::Choice};
    }

    Phrase compared(const k::FloatPrim& floating, unsigned depth) {
        const std::vector<k::Term>& arguments = floating.arguments;
        const auto between = [&](std::string_view op, Strength strength) {
            return joined(value(arguments[0], depth + 1), op, value(arguments[1], depth + 1), strength);
        };
        if (arguments.size() != k::arity(floating.op)) {
            return applied(k::describe(floating.op), arguments, depth + 1);
        }
        switch (floating.op) {
            case k::FloatOp::FAdd:
                return between(" + ", Strength::Sum);
            case k::FloatOp::FSub:
                return between(" - ", Strength::Sum);
            case k::FloatOp::FMul:
                return between(" * ", Strength::Product);
            case k::FloatOp::FDiv:
                return between(" / ", Strength::Product);
            case k::FloatOp::FEq:
                return between(" == ", Strength::Equality);
            case k::FloatOp::FLt:
                return between(" < ", Strength::Order);
            case k::FloatOp::FLe:
                return between(" <= ", Strength::Order);
            case k::FloatOp::FNeg:
                return Phrase{"-" + within(value(arguments[0], depth + 1), Strength::Whole), Strength::Unary};
            case k::FloatOp::FUnord:
                return applied("std::isunordered", arguments, depth + 1);
            case k::FloatOp::IsNan:
                return applied("std::isnan", arguments, depth + 1);
            case k::FloatOp::IsInf:
                return applied("std::isinf", arguments, depth + 1);
            case k::FloatOp::IsFinite:
                return applied("std::isfinite", arguments, depth + 1);
            case k::FloatOp::Signbit:
                return applied("std::signbit", arguments, depth + 1);
            case k::FloatOp::FOfInt:
            case k::FloatOp::FTrunc:
            case k::FloatOp::FConvert:
                return applied(k::describe(floating.type), arguments, depth + 1);
        }
        return applied(k::describe(floating.op), arguments, depth + 1);
    }

    Phrase value(const k::Term& term, unsigned depth) {
        if (depth > kMaxDepth) {
            return Phrase{"...", Strength::Whole};
        }
        return std::visit(
            [&](const auto& node) -> Phrase {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, k::Var>) {
                    const std::size_t index = node.index.value;
                    return Phrase{index < names_.size() ? names_[names_.size() - 1 - index] : k::describe(term),
                                  Strength::Whole};
                } else if constexpr (std::is_same_v<Node, k::Literal>) {
                    if (node.type == k::kBoolean) {
                        return Phrase{node.value != 0 ? "true" : "false", Strength::Whole};
                    }
                    return Phrase{k::describe(node.value), node.value < 0 ? Strength::Unary : Strength::Whole};
                } else if constexpr (std::is_same_v<Node, k::Call>) {
                    const k::Definition* callee = context_.lookup(node.callee);
                    return applied(callee == nullptr ? "def#" + std::to_string(node.callee.value) : callee->name,
                                   node.arguments, depth + 1);
                } else if constexpr (std::is_same_v<Node, k::Prim>) {
                    return computed(term, node, depth);
                } else if constexpr (std::is_same_v<Node, k::Projection>) {
                    if (node.arguments.size() != 1) {
                        return Phrase{k::describe(term), Strength::Whole};
                    }
                    return Phrase{observed(observations_,
                                           within(value(node.arguments.front(), depth + 1), Strength::Whole),
                                           node.domain, node.index),
                                  Strength::Whole};
                } else if constexpr (std::is_same_v<Node, k::Element>) {
                    return element(term, node, depth);
                } else if constexpr (std::is_same_v<Node, k::FloatLiteral>) {
                    const std::string spelled =
                        node.format == k::FloatFormat::Binary32
                            ? decimal(std::bit_cast<float>(static_cast<std::uint32_t>(node.bits)))
                            : decimal(std::bit_cast<double>(node.bits));
                    return Phrase{spelled, spelled.starts_with("-") ? Strength::Unary : Strength::Whole};
                } else {
                    return compared(node, depth);
                }
            },
            term.node);
    }

    Phrase computed(const k::Term& term, const k::Prim& node, unsigned depth) {
        const std::vector<k::Term>& arguments = node.arguments;
        const bool division = node.op == k::PrimOp::Quotient || node.op == k::PrimOp::Remainder;
        if ((k::is_arithmetic(node.op) || division) && arguments.size() == 2) {
            const bool sum = node.op == k::PrimOp::AddWrap || node.op == k::PrimOp::SubWrap;
            return joined(value(arguments[0], depth + 1), infix(node.op), value(arguments[1], depth + 1),
                          sum ? Strength::Sum : Strength::Product);
        }
        if (node.op == k::PrimOp::Convert && arguments.size() == 1) {
            return applied(k::describe(node.type), arguments, depth + 1);
        }
        if (node.op == k::PrimOp::Select && arguments.size() == 3 && node.type != k::kBoolean) {
            return selected(condition(arguments[0], true, depth + 1), value(arguments[1], depth + 1),
                            value(arguments[2], depth + 1));
        }
        if (arguments.size() != k::arity(node.op)) {
            return Phrase{k::describe(term), Strength::Whole};
        }
        return condition(term, true, depth + 1);
    }

    // One element of an array, or what a mathematical collection holds at a
    // key: its membership and its values are two tables over the same keys.
    Phrase element(const k::Term& term, const k::Element& node, unsigned depth) {
        if (node.arguments.size() != 2) {
            return Phrase{k::describe(term), Strength::Whole};
        }
        const std::string index = value(node.arguments[1], depth + 1).text;
        if (const auto* table = std::get_if<k::Projection>(&node.arguments[0].node);
            table != nullptr && table->arguments.size() == 1 && table->domain.is_value()) {
            const auto family = source::math_domain(std::get<k::ValueType>(table->domain.node).identity);
            if (family == source::MathDomain::Sequence || family == source::MathDomain::Set ||
                family == source::MathDomain::Map) {
                const bool membership = family != source::MathDomain::Sequence && table->index == 0;
                return Phrase{(membership ? "contains(" : "at(") + value(table->arguments.front(), depth + 1).text +
                                  ", " + index + ")",
                              Strength::Whole};
            }
        }
        return Phrase{within(value(node.arguments[0], depth + 1), Strength::Whole) + "[" + index + "]",
                      Strength::Whole};
    }

    Phrase quantified(std::string_view quantifier, const k::Type& binder, const k::Proposition& body, unsigned depth) {
        std::string name;
        for (std::size_t number = names_.size(); name.empty() || std::ranges::contains(names_, name); ++number) {
            name = "v" + std::to_string(number);
        }
        std::string text = std::string(quantifier) + " (" + k::describe(binder) + " " + name + ") { ";
        names_.push_back(std::move(name));
        text += stated(body, depth + 1).text + " }";
        names_.pop_back();
        return Phrase{std::move(text), Strength::Whole};
    }

    Phrase stated(const k::Proposition& proposition, unsigned depth) {
        if (depth > kMaxDepth) {
            return Phrase{"...", Strength::Whole};
        }
        return std::visit(
            [&](const auto& node) -> Phrase {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, k::Eq>) {
                    if (boolean(node.type)) {
                        if (const auto* literal = truth(node.rhs)) {
                            return condition(node.lhs, literal->value != 0, depth + 1);
                        }
                    }
                    return joined(value(node.lhs, depth + 1), " == ", value(node.rhs, depth + 1), Strength::Equality);
                } else if constexpr (std::is_same_v<Node, k::Forall>) {
                    return quantified("forall", node.binder, *node.body, depth);
                } else if constexpr (std::is_same_v<Node, k::Exists>) {
                    return quantified("exists", node.binder, *node.body, depth);
                } else if constexpr (std::is_same_v<Node, k::Implies>) {
                    return Phrase{within(stated(*node.premise, depth + 1), Strength::Choice) + " ==> " +
                                      within(stated(*node.conclusion, depth + 1), Strength::Implication),
                                  Strength::Implication};
                } else if constexpr (std::is_same_v<Node, k::And>) {
                    return joined(stated(*node.left, depth + 1), " && ", stated(*node.right, depth + 1),
                                  Strength::Both);
                } else if constexpr (std::is_same_v<Node, k::Or>) {
                    return joined(stated(*node.left, depth + 1), " || ", stated(*node.right, depth + 1),
                                  Strength::Either);
                } else {
                    static_assert(std::is_same_v<Node, k::Falsity>);
                    return Phrase{"false", Strength::Whole};
                }
            },
            proposition.node);
    }

    const k::Context& context_;
    const Observations& observations_;
    std::vector<std::string> names_; // outermost first
};

// Each conjunct `premise` supposes, apart.
void suppose(const k::Proposition& premise, Writer& writer, std::vector<std::string>& assumptions) {
    if (const auto* both = std::get_if<k::And>(&premise.node)) {
        suppose(*both->left, writer, assumptions);
        suppose(*both->right, writer, assumptions);
        return;
    }
    // `c ? a : false`, as C++'s `c && a` is stated.
    if (const auto* equation = std::get_if<k::Eq>(&premise.node); equation != nullptr && boolean(equation->type)) {
        const k::Literal* truthful = truth(equation->rhs);
        const auto* choice = std::get_if<k::Prim>(&equation->lhs.node);
        if (truthful != nullptr && truthful->value == 1 && choice != nullptr && choice->op == k::PrimOp::Select &&
            choice->arguments.size() == 3) {
            const k::Literal* otherwise = truth(choice->arguments[2]);
            if (otherwise != nullptr && otherwise->value == 0) {
                suppose(k::predicate(choice->arguments[0], true), writer, assumptions);
                suppose(k::predicate(choice->arguments[1], true), writer, assumptions);
                return;
            }
        }
    }
    assumptions.push_back(writer.claim(premise));
}

} // namespace

std::string display_collections(std::string text) {
    if (!text.contains("cppl:math:"))
        return text;
    // Core type names are length-prefixed. In particular a template
    // argument may itself contain brackets. Only abbreviate the identity
    // field, never an expression, component or user binding.
    constexpr std::string_view prefix = "value[";
    const std::string_view input = text;
    std::string output;
    std::size_t start = 0;
    for (auto at = input.find(prefix); at != std::string_view::npos; at = input.find(prefix, at)) {
        const auto header = at;
        at += prefix.size();
        std::size_t length = 0;
        const auto* end = input.data() + input.size();
        const auto [separator, ec] = std::from_chars(input.data() + at, end, length);
        if (ec != std::errc{} || separator == end || *separator != ':')
            continue;
        const auto offset = static_cast<std::size_t>(separator - input.data()) + 1;
        if (length >= input.size() - offset || input[offset + length] != ']')
            continue;
        const auto identity = input.substr(offset, length);
        at = offset + length + 1;
        if (!source::is_math_collection(identity))
            continue;
        const auto family = source::math_domain(identity);
        output.append(input.substr(start, header - start));
        if (family == source::MathDomain::Map)
            output += "@Map";
        else if (family == source::MathDomain::Set)
            output += "@Set";
        else
            output += "@Seq";
        output += "[" + source::hash_bytes(identity).to_hex().substr(0, 16) + "]";
        start = at;
    }
    if (!start)
        return text;
    output.append(input.substr(start));
    return output;
}

std::string binder_name(const std::vector<std::string>& names, std::size_t position) {
    return position < names.size() && !names[position].empty() ? names[position]
                                                               : "binder " + std::to_string(position + 1);
}

std::string observed(const Observations& observations, const std::string& value, const kernel::Type& domain,
                     std::uint64_t index) {
    if (const auto* record = std::get_if<k::ValueType>(&domain.node)) {
        if (const auto found = observations.find(record->identity);
            found != observations.end() && index < found->second.size()) {
            const Observation& spelled = found->second[static_cast<std::size_t>(index)];
            return spelled.before + value + spelled.after;
        }
        return value + "." + std::to_string(index);
    }
    return value + "[" + std::to_string(index) + "]";
}

ReadableGoal readable(const kernel::Context& context, const kernel::Proposition& goal,
                      const std::vector<std::string>& names, const Observations& observations) {
    ReadableGoal result;
    std::vector<std::string> bound;
    const k::Proposition* body = &goal;
    while (true) {
        if (const auto* quantified = std::get_if<k::Forall>(&body->node)) {
            bound.push_back(binder_name(names, bound.size()));
            result.binders.push_back({bound.back(), display_collections(k::describe(quantified->binder))});
            body = &*quantified->body;
            continue;
        }
        const auto* implication = std::get_if<k::Implies>(&body->node);
        if (implication == nullptr) {
            break;
        }
        Writer writer(context, observations, bound);
        suppose(*implication->premise, writer, result.assumptions);
        body = &*implication->conclusion;
    }
    for (auto& premise : result.assumptions)
        premise = display_collections(std::move(premise));
    result.claim = display_collections(Writer(context, observations, std::move(bound)).claim(*body));
    return result;
}

std::string readable_under(const kernel::Context& context, const kernel::Proposition& proposition,
                           const std::vector<std::string>& names, const Observations& observations) {
    return display_collections(Writer(context, observations, names).claim(proposition));
}

} // namespace cppl::obligations
