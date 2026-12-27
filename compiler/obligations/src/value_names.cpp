#include "value_names.hpp"

#include "cppl/obligations/readable.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::names {

namespace {

// A call's arguments longer than this together are left out of its name.
constexpr std::size_t kMaxArgumentText = 60;

// An argument as short as it is written: a name, a number, or "...".
std::string brief(const vir::Expr& expression) {
    const vir::Expr* current = &expression;
    std::string sign;
    while (true) {
        if (const auto* conversion = std::get_if<vir::Conversion>(&current->node);
            conversion != nullptr && conversion->operands.size() == 1) {
            current = &conversion->operands.front();
            continue;
        }
        if (const auto* minus = std::get_if<vir::Minus>(&current->node);
            minus != nullptr && minus->operands.size() == 1 && sign.empty()) {
            sign = "-";
            current = &minus->operands.front();
            continue;
        }
        break;
    }
    if (const auto* parameter = std::get_if<vir::ParameterRef>(&current->node);
        parameter != nullptr && !parameter->name.empty()) {
        return sign + parameter->name;
    }
    if (const auto* literal = std::get_if<vir::IntLiteral>(&current->node)) {
        if (current->type.is_boolean()) {
            return literal->value != 0 ? "true" : "false";
        }
        return sign + std::to_string(literal->value);
    }
    if (const auto* read = std::get_if<vir::PlaceRef>(&current->node)) {
        return sign + vir::describe(read->place);
    }
    return "...";
}

std::string member_name(const source::Component& component, std::size_t index) {
    return "." + (component.name.empty() ? std::to_string(index) : component.name);
}

std::vector<Observation> spellings_of(const vir::Type& type) {
    using Kind = source::RepresentationKind;
    const vir::Representation& representation = type.representation;
    const std::size_t count = std::get<vir::ValueType>(type.node).projections.size();
    const auto element_of = [](std::size_t index) {
        return Observation{"std::get<" + std::to_string(index) + ">(", ")"};
    };
    std::vector<Observation> observations;
    observations.reserve(count);
    for (std::size_t index = 0; index < count; ++index) {
        Observation observation{{}, "." + std::to_string(index)};
        if (index == 0 && source::math_domain(representation.identity) == source::MathDomain::Sequence) {
            observation = Observation{"size(", ")"};
        }
        switch (representation.kind) {
            case Kind::Record:
            case Kind::Pair:
                if (index < representation.components.size()) {
                    observation.after = member_name(representation.components[index], index);
                }
                break;
            case Kind::Array:
            case Kind::StdArray:
                observation.after = "[" + std::to_string(index) + "]";
                break;
            case Kind::Tuple:
                observation = element_of(index);
                break;
            case Kind::Vector:
            case Kind::String:
            case Kind::Span:
            case Kind::StringView:
                observation.after = ".size()";
                break;
            case Kind::Optional:
                observation.after = index == 0 ? ".has_value()" : ".value()";
                break;
            case Kind::Expected:
                if (index < 3) {
                    constexpr std::array<std::string_view, 3> kParts{".has_value()", ".value()", ".error()"};
                    observation.after = kParts[index];
                }
                break;
            case Kind::Variant:
                observation = index == 0 ? Observation{{}, ".index()"} : element_of(index - 1);
                break;
            case Kind::UniquePtr:
                observation = index == 0 ? Observation{"bool(", ")"} : Observation{"*", " (when present)"};
                break;
            case Kind::Pointer:
                observation = Observation{"(", " == nullptr)"};
                break;
            case Kind::None:
            case Kind::ScopedEnum:
            case Kind::Clamp:
            case Kind::Min:
            case Kind::Max:
            case Kind::Midpoint:
            case Kind::IsNan:
            case Kind::IsInf:
            case Kind::IsFinite:
            case Kind::Magnitude:
            case Kind::CmpEqual:
            case Kind::CmpNotEqual:
            case Kind::CmpLess:
            case Kind::CmpLessEqual:
            case Kind::CmpGreater:
            case Kind::CmpGreaterEqual:
            case Kind::InRange:
            case Kind::IsLess:
            case Kind::IsLessEqual:
            case Kind::IsGreater:
            case Kind::IsGreaterEqual:
            case Kind::IsLessGreater:
            case Kind::IsUnordered:
            case Kind::Count:
            case Kind::Equal:
            case Kind::IsSorted:
            case Kind::LexicographicalCompare:
            case Kind::SharedPtr:
            case Kind::WeakPtr:
            case Kind::Libcxx16:
            case Kind::Libcxx17:
            case Kind::Libcxx18:
            case Kind::Libcxx19:
            case Kind::Libcxx20:
            case Kind::Libcxx21:
            case Kind::Libcxx22:
            case Kind::HasSingleBit:
            case Kind::BitWidth:
            case Kind::BitFloor:
            case Kind::Popcount:
            case Kind::CountlZero:
            case Kind::CountlOne:
            case Kind::CountrZero:
            case Kind::CountrOne:
            case Kind::RangesCount:
            case Kind::RangesEqual:
            case Kind::RangesIsSorted:
            case Kind::RangesLexicographicalCompare:
            case Kind::RangesContains:
            case Kind::RangesStartsWith:
            case Kind::RangesEndsWith:
            case Kind::PrefixEqual:
            case Kind::RotateLeft:
            case Kind::RotateRight:
            case Kind::ByteSwap:
            case Kind::BitCeil:
            case Kind::Gcd:
            case Kind::Exchange:
            case Kind::Swap:
                break;
        }
        observations.push_back(std::move(observation));
    }
    return observations;
}

class Collector {
  public:
    void add_type(const vir::Type& type) {
        if (!type.is_value() || type.representation.identity.empty() || found_.contains(type.representation.identity)) {
            return;
        }
        found_.emplace(type.representation.identity, spellings_of(type));
        for (const vir::Type& component : std::get<vir::ValueType>(type.node).projections) {
            add_type(component);
        }
    }

    void add_signature(const std::vector<vir::Parameter>& parameters) {
        for (const vir::Parameter& parameter : parameters) {
            add_type(parameter.type);
        }
    }

    void add_expression(const vir::Expr& expression) {
        add_type(expression.type);
        const auto visit = [this](const std::vector<vir::Expr>& operands) {
            for (const vir::Expr& operand : operands) {
                add_expression(operand);
            }
        };
        std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.operands; }) {
                    visit(node.operands);
                }
                if constexpr (requires { node.arguments; }) {
                    visit(node.arguments);
                }
                if constexpr (requires { node.binders; }) {
                    for (const vir::Type& binder : node.binders) {
                        add_type(binder);
                    }
                    visit(node.body);
                }
                if constexpr (requires { node.extent; }) {
                    visit(node.extent);
                }
                if constexpr (requires { node.value_type; }) {
                    add_type(node.value_type);
                }
            },
            expression.node);
    }

    [[nodiscard]] Observations take() && {
        return std::move(found_);
    }

  private:
    Observations found_;
};

} // namespace

std::string of_call(const vir::Call& call) {
    std::string arguments;
    for (const vir::Expr& argument : call.arguments) {
        arguments += (arguments.empty() ? "" : ", ") + brief(argument);
    }
    return call.callee_name + "(" + (arguments.size() > kMaxArgumentText ? "..." : arguments) + ")";
}

std::string after_call(const vir::Call& call, std::uint32_t argument) {
    const std::string object = argument < call.arguments.size() ? brief(call.arguments[argument]) : "...";
    return (object == "..." ? "argument " + std::to_string(argument + 1) : object) + " after " + of_call(call);
}

std::string of_place(const vir::Place& place, const source::SourceLocation& location) {
    return vir::describe(place) + " at line " + std::to_string(location.line);
}

std::string of_aggregate(const vir::Expr& site) {
    return vir::spelled(site.type) + "{...}";
}

Observations observations_of(const vir::Module& module) {
    Collector collector;
    for (const vir::Function& function : module.functions) {
        collector.add_signature(function.parameters);
        collector.add_type(function.result);
        if (function.returned_value.has_value()) {
            collector.add_expression(*function.returned_value);
        }
        if (function.contract) {
            const auto& contract = *function.contract;
            for (const vir::Expr& precondition : contract.preconditions) {
                collector.add_expression(precondition);
            }
            collector.add_expression(contract.postcondition);
        }
    }
    for (const vir::Law& law : module.laws) {
        collector.add_signature(law.parameters);
        collector.add_expression(law.proposition);
    }
    for (const vir::Proof& proof : module.proofs) {
        collector.add_signature(proof.parameters);
    }
    return std::move(collector).take();
}

} // namespace cppl::obligations::detail::names
