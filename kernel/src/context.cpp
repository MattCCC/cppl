#include "cppl/kernel/context.hpp"

#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/term_rebuild.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <span>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

namespace {

std::unexpected<CoreError> fail(CoreErrorKind kind, std::string detail) {
    return std::unexpected(CoreError{kind, std::move(detail)});
}

[[nodiscard]] std::expected<void, CoreError> validate_type(const Type& type) {
    if (!is_supported(type)) {
        return fail(CoreErrorKind::MalformedType, "unsupported or malformed core type");
    }
    return {};
}

[[nodiscard]] std::expected<Type, CoreError> type_of_impl(const Context& context, std::span<const Type> locals,
                                                          const Term& term, const CoreLimits& limits,
                                                          std::uint32_t depth) {
    if (depth > limits.max_term_depth) {
        return fail(CoreErrorKind::DepthLimitExceeded, "term nests deeper than the core allows");
    }

    return std::visit(
        [&](const auto& node) -> std::expected<Type, CoreError> {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, Var>) {
                if (node.index.value >= locals.size()) {
                    return fail(CoreErrorKind::VariableOutOfScope,
                                "variable #" + std::to_string(node.index.value) + " has no enclosing binder");
                }
                const Type& type = locals[locals.size() - 1 - node.index.value];
                if (auto valid = validate_type(type); !valid) {
                    return std::unexpected(valid.error());
                }
                return type;

            } else if constexpr (std::is_same_v<Node, Literal>) {
                Type type{node.type};
                if (auto valid = validate_type(type); !valid) {
                    return std::unexpected(valid.error());
                }
                if (!is_representable(node.type, node.value)) {
                    return fail(CoreErrorKind::MalformedLiteral,
                                "literal " + describe(node.value) + " is not representable in " + describe(node.type));
                }
                return type;

            } else if constexpr (std::is_same_v<Node, Call>) {
                const Definition* definition = context.lookup(node.callee);
                if (definition == nullptr) {
                    return fail(CoreErrorKind::UnknownDefinition,
                                "def#" + std::to_string(node.callee.value) + " is not defined");
                }
                if (definition->parameters.size() != node.arguments.size()) {
                    return fail(CoreErrorKind::ArityMismatch, "def#" + std::to_string(node.callee.value) + " expects " +
                                                                  std::to_string(definition->parameters.size()) +
                                                                  " arguments but received " +
                                                                  std::to_string(node.arguments.size()));
                }
                for (std::size_t index = 0; index < node.arguments.size(); ++index) {
                    auto argument = type_of_impl(context, locals, node.arguments[index], limits, depth + 1);
                    if (!argument) {
                        return argument;
                    }
                    if (!(*argument == definition->parameters[index])) {
                        return fail(CoreErrorKind::TypeMismatch,
                                    "argument " + std::to_string(index) + " of def#" +
                                        std::to_string(node.callee.value) + " has type " + describe(*argument) +
                                        " but " + describe(definition->parameters[index]) + " is required");
                    }
                }
                return definition->result;

            } else if constexpr (std::is_same_v<Node, Projection>) {
                if (!is_supported(node.domain) || !node.domain.is_value())
                    return fail(CoreErrorKind::MalformedType, "projection requires a valid abstract domain");
                const auto& signature = std::get<ValueType>(node.domain.node);
                if (node.index >= signature.projections.size())
                    return fail(CoreErrorKind::MalformedPrimitive, "projection index is outside its signature");
                if (node.arguments.size() != 1)
                    return fail(CoreErrorKind::ArityMismatch, "projection requires exactly one subject");
                auto subject = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);
                if (!subject)
                    return subject;
                if (*subject != node.domain)
                    return fail(CoreErrorKind::TypeMismatch, "projection subject does not match its domain signature");
                return signature.projections[node.index];

            } else if constexpr (std::is_same_v<Node, Element>) {
                // A fixed array admits an integer index. A proof-only lookup
                // admits precisely the key type in its nominal signature.
                // Both observations are total in the core; source bounds and
                // map membership are independent verification obligations.
                if (!is_supported(node.domain))
                    return fail(CoreErrorKind::MalformedType, "element requires a supported domain");
                const auto* lookup = std::get_if<ValueType>(&node.domain.node);
                if (lookup != nullptr && (lookup->identity != "cppl:math:lookup" || lookup->projections.size() != 2))
                    lookup = nullptr;
                if (!node.domain.is_indexed() && lookup == nullptr)
                    return fail(CoreErrorKind::MalformedType, "element requires an indexed or keyed domain");
                if (node.arguments.size() != 2)
                    return fail(CoreErrorKind::ArityMismatch, "element requires exactly one subject and one index");
                auto subject = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);
                if (!subject)
                    return subject;
                if (*subject != node.domain)
                    return fail(CoreErrorKind::TypeMismatch, "element subject does not match its indexed domain");
                auto index = type_of_impl(context, locals, node.arguments[1], limits, depth + 1);
                if (!index)
                    return index;
                if (lookup != nullptr) {
                    if (*index != lookup->projections[0])
                        return fail(CoreErrorKind::TypeMismatch, "lookup key disagrees with its formal signature");
                    return lookup->projections[1];
                }
                if (!index->is_integer())
                    return fail(CoreErrorKind::TypeMismatch, "element index must be an integer");
                return std::get<IndexedType>(node.domain.node).element[0];
            } else if constexpr (std::is_same_v<Node, FloatLiteral>) {
                return float_literal_type(node);
            } else if constexpr (std::is_same_v<Node, FloatPrim>) {
                // RFC 0030: typed apart from the integer primitives, so no
                // integer rule applies to a float.
                std::vector<Type> arguments;
                arguments.reserve(node.arguments.size());
                for (const Term& argument : node.arguments) {
                    auto argument_type = type_of_impl(context, locals, argument, limits, depth + 1);
                    if (!argument_type) {
                        return argument_type;
                    }
                    arguments.push_back(std::move(*argument_type));
                }
                return float_primitive_type(node.op, node.type, arguments);
            } else {
                static_assert(std::is_same_v<Node, Prim>, "every term former is typed by its own rule");
                const Type type{node.type};
                if (auto valid = validate_type(type); !valid) {
                    return std::unexpected(valid.error());
                }
                if (!is_arithmetic(node.op) && !is_comparison(node.op) && !is_representability(node.op) &&
                    node.op != PrimOp::Not && node.op != PrimOp::Select && node.op != PrimOp::Quotient &&
                    node.op != PrimOp::Remainder && node.op != PrimOp::Convert) {
                    return fail(CoreErrorKind::MalformedPrimitive, "unrecognized primitive");
                }
                if (node.op == PrimOp::Not && !(node.type == kBoolean)) {
                    return fail(CoreErrorKind::TypeMismatch, "negation requires a boolean");
                }
                // Every sum, difference and product of `@Z` is a value of it,
                // so a representability test there would state nothing: it is
                // not a primitive of `@Z` (KERNEL.md 4, 5).
                if (is_representability(node.op) && is_unbounded(node.type)) {
                    return fail(CoreErrorKind::TypeMismatch, describe(node.op) +
                                                                 " is stated at a machine integer type, not at " +
                                                                 describe(node.type));
                }
                const std::size_t required_arity = arity(node.op);
                if (node.arguments.size() != required_arity) {
                    return fail(CoreErrorKind::ArityMismatch,
                                describe(node.op) + " expects " + std::to_string(required_arity) +
                                    " arguments but received " + std::to_string(node.arguments.size()));
                }
                // A conversion's argument is of whatever integer type it is
                // converted from; that type is the argument's own, so it is
                // derived here rather than stated, and anything but a
                // supported integer is refused (RFC 0019).
                if (node.op == PrimOp::Convert) {
                    auto argument_type = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);
                    if (!argument_type) {
                        return argument_type;
                    }
                    if (!argument_type->is_integer()) {
                        return fail(CoreErrorKind::TypeMismatch,
                                    "convert operates on an integer but received " + describe(*argument_type));
                    }
                    return Type{node.type};
                }
                for (std::size_t index = 0; index < node.arguments.size(); ++index) {
                    const auto& argument = node.arguments[index];
                    const Type expected = node.op == PrimOp::Select && index == 0 ? Type{kBoolean} : type;
                    auto argument_type = type_of_impl(context, locals, argument, limits, depth + 1);
                    if (!argument_type) {
                        return argument_type;
                    }
                    if (!(*argument_type == expected)) {
                        return fail(CoreErrorKind::TypeMismatch, describe(node.op) + " operates on " +
                                                                     describe(expected) + " but received " +
                                                                     describe(*argument_type));
                    }
                }
                return is_comparison(node.op) || is_representability(node.op) ? Type{kBoolean} : type;
            }
        },
        term.node);
}

[[nodiscard]] std::expected<Term, CoreError> substitute(const Term& term, const std::vector<Term>& arguments,
                                                        const CoreLimits& limits, std::uint32_t depth) {
    if (depth > limits.max_term_depth) {
        return fail(CoreErrorKind::DepthLimitExceeded, "substitution nests deeper than the core allows");
    }

    return std::visit(
        [&](const auto& node) -> std::expected<Term, CoreError> {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, Var>) {
                if (node.index.value >= arguments.size()) {
                    return fail(CoreErrorKind::VariableOutOfScope, "definition body references variable #" +
                                                                       std::to_string(node.index.value) +
                                                                       " which is not one of its parameters");
                }
                return arguments[arguments.size() - 1 - node.index.value];

            } else if constexpr (std::is_same_v<Node, Literal> || std::is_same_v<Node, FloatLiteral>) {
                return Term{node};

            } else {
                // Do not copy unvisited children outside the checked recursion.
                Node replaced = detail::empty_term_node(node);
                replaced.arguments.reserve(node.arguments.size());
                for (const Term& argument : node.arguments) {
                    auto substituted = substitute(argument, arguments, limits, depth + 1);
                    if (!substituted) {
                        return substituted;
                    }
                    replaced.arguments.push_back(std::move(*substituted));
                }
                return Term{std::move(replaced)};
            }
        },
        term.node);
}

[[nodiscard]] std::expected<Term, CoreError> normalize_impl(const Context& context, const Term& term,
                                                            const CoreLimits& limits, std::uint64_t& steps,
                                                            std::uint32_t depth) {
    if (depth > limits.max_term_depth) {
        return fail(CoreErrorKind::DepthLimitExceeded, "normalization nests deeper than the core allows");
    }
    if (steps > limits.max_normalization_steps) {
        return fail(CoreErrorKind::NormalizationBudgetExhausted, "normalization exceeded its step budget");
    }

    return std::visit(
        [&](const auto& node) -> std::expected<Term, CoreError> {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, Var> || std::is_same_v<Node, Literal> ||
                          std::is_same_v<Node, FloatLiteral>) {
                return Term{node};

            } else if constexpr (std::is_same_v<Node, Call>) {
                const Definition* definition = context.lookup(node.callee);
                if (definition == nullptr) {
                    return fail(CoreErrorKind::UnknownDefinition,
                                "def#" + std::to_string(node.callee.value) + " is not defined");
                }
                if (definition->parameters.size() != node.arguments.size()) {
                    return fail(CoreErrorKind::ArityMismatch, "def#" + std::to_string(node.callee.value) +
                                                                  " applied with the wrong number of arguments");
                }

                std::vector<Term> arguments;
                arguments.reserve(node.arguments.size());
                for (const Term& argument : node.arguments) {
                    auto normalized = normalize_impl(context, argument, limits, steps, depth + 1);
                    if (!normalized) {
                        return normalized;
                    }
                    arguments.push_back(std::move(*normalized));
                }

                if (steps == limits.max_normalization_steps) {
                    return fail(CoreErrorKind::NormalizationBudgetExhausted, "normalization exceeded its step budget");
                }
                ++steps;
                auto unfolded = substitute(definition->body, arguments, limits, depth + 1);
                if (!unfolded) {
                    return unfolded;
                }
                return normalize_impl(context, *unfolded, limits, steps, depth + 1);

            } else {
                std::vector<Term> arguments;
                arguments.reserve(node.arguments.size());
                for (const Term& argument : node.arguments) {
                    auto normalized = normalize_impl(context, argument, limits, steps, depth + 1);
                    if (!normalized) {
                        return normalized;
                    }
                    arguments.push_back(std::move(*normalized));
                }

                if (steps == limits.max_normalization_steps) {
                    return fail(CoreErrorKind::NormalizationBudgetExhausted, "normalization exceeded its step budget");
                }
                ++steps;
                if constexpr (std::is_same_v<Node, Projection>) {
                    if (!is_supported(node.domain) || !node.domain.is_value() || arguments.size() != 1 ||
                        node.index >= std::get<ValueType>(node.domain.node).projections.size())
                        return fail(CoreErrorKind::MalformedPrimitive, "malformed projection");
                    return Term{Projection{node.domain, node.index, std::move(arguments)}};
                } else if constexpr (std::is_same_v<Node, Element>) {
                    // Indexed and keyed observations remain uninterpreted.
                    // Normalize only the subject and key, not the observation.
                    const auto* lookup = std::get_if<ValueType>(&node.domain.node);
                    const bool keyed =
                        lookup != nullptr && lookup->identity == "cppl:math:lookup" && lookup->projections.size() == 2;
                    if (!is_supported(node.domain) || (!node.domain.is_indexed() && !keyed) || arguments.size() != 2)
                        return fail(CoreErrorKind::MalformedPrimitive, "malformed element");
                    return Term{Element{node.domain, std::move(arguments)}};
                } else if constexpr (std::is_same_v<Node, FloatPrim>) {
                    return normalize_float_primitive(node.op, node.type, std::move(arguments));
                } else {
                    static_assert(std::is_same_v<Node, Prim>, "every term former is normalized by its own rule");
                    return normalize_primitive(node.op, node.type, std::move(arguments), limits, steps);
                }
            }
        },
        term.node);
}

std::string describe_with_names(const Context& context, const Term& term) {
    return std::visit(
        [&](const auto& node) -> std::string {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, Var>) {
                return "#" + std::to_string(node.index.value);

            } else if constexpr (std::is_same_v<Node, Literal>) {
                return describe(node.value);

            } else if constexpr (std::is_same_v<Node, FloatLiteral>) {
                return describe(Term{node});

            } else {
                std::string text;
                if constexpr (std::is_same_v<Node, Call>) {
                    const Definition* definition = context.lookup(node.callee);
                    text = definition != nullptr ? definition->name : "def#" + std::to_string(node.callee.value);
                } else if constexpr (std::is_same_v<Node, Projection>) {
                    text = "project[" + describe(node.domain) + "," + std::to_string(node.index) + "]";
                } else if constexpr (std::is_same_v<Node, Element>) {
                    text = "element[" + describe(node.domain) + "]";
                } else {
                    text = describe(node.op);
                }
                text += "(";
                for (std::size_t index = 0; index < node.arguments.size(); ++index) {
                    if (index != 0) {
                        text += ", ";
                    }
                    text += describe_with_names(context, node.arguments[index]);
                }
                text += ")";
                return text;
            }
        },
        term.node);
}

} // namespace

std::string describe(CoreErrorKind kind) {
    switch (kind) {
        case CoreErrorKind::DuplicateDefinition:
            return "duplicate definition";
        case CoreErrorKind::UnknownDefinition:
            return "unknown definition";
        case CoreErrorKind::ArityMismatch:
            return "arity mismatch";
        case CoreErrorKind::TypeMismatch:
            return "type mismatch";
        case CoreErrorKind::VariableOutOfScope:
            return "variable out of scope";
        case CoreErrorKind::MalformedLiteral:
            return "malformed literal";
        case CoreErrorKind::MalformedPrimitive:
            return "malformed primitive";
        case CoreErrorKind::MalformedType:
            return "malformed type";
        case CoreErrorKind::DepthLimitExceeded:
            return "depth limit exceeded";
        case CoreErrorKind::NormalizationBudgetExhausted:
            return "normalization budget exhausted";
    }
    return "unknown core error";
}

std::expected<void, CoreError> Context::define(Definition definition) {
    if (lookup(definition.id) != nullptr) {
        return fail(CoreErrorKind::DuplicateDefinition,
                    "def#" + std::to_string(definition.id.value) + " is already defined");
    }

    // A caller's object can be incomplete: an exception thrown while a variant
    // is assigned leaves the variant valueless. Such an object is no type and
    // no term, and reading it throws. The types and the body are therefore
    // visited once before anything is checked. What is still to be visited
    // waits in the vectors below and not on the call stack, so an object
    // nested to any depth is visited within the stack of this one call. The
    // visit reads nothing it has not found present. Only a request for the
    // storage of a vector can fail, and that failure leaves the call as every
    // other failure to get storage does.
    {
        std::vector<const Type*> types;
        std::vector<const Term*> terms;
        // Each of these leaves waiting what it is given.
        const auto defer_type = [&](const Type& item) -> bool {
            types.push_back(&item);
            return true;
        };
        const auto defer_types = [&](const std::vector<Type>& items) -> bool {
            for (const Type& item : items) {
                types.push_back(&item);
            }
            return true;
        };
        const auto defer_term = [&](const Term& item) -> bool {
            terms.push_back(&item);
            return true;
        };
        const auto defer_terms = [&](const std::vector<Term>& items) -> bool {
            for (const Term& item : items) {
                terms.push_back(&item);
            }
            return true;
        };
        // Each of these answers whether one variant holds one of its
        // alternatives, and leaves waiting what the alternative holds.
        const auto visit_type = [&](const Type& current) -> bool {
            if (std::holds_alternative<IntType>(current.node) || std::holds_alternative<FloatType>(current.node)) {
                return true;
            }
            if (const auto* indexed = std::get_if<IndexedType>(&current.node)) {
                return defer_types(indexed->element);
            }
            if (const auto* value = std::get_if<ValueType>(&current.node)) {
                return defer_types(value->projections);
            }
            return false;
        };
        const auto visit_term = [&](const Term& current) -> bool {
            if (std::holds_alternative<Var>(current.node) || std::holds_alternative<Literal>(current.node) ||
                std::holds_alternative<FloatLiteral>(current.node)) {
                return true;
            }
            if (const auto* call = std::get_if<Call>(&current.node)) {
                return defer_terms(call->arguments);
            }
            if (const auto* primitive = std::get_if<Prim>(&current.node)) {
                return defer_terms(primitive->arguments);
            }
            if (const auto* projection = std::get_if<Projection>(&current.node)) {
                return defer_type(projection->domain) && defer_terms(projection->arguments);
            }
            if (const auto* element = std::get_if<Element>(&current.node)) {
                return defer_type(element->domain) && defer_terms(element->arguments);
            }
            if (const auto* operation = std::get_if<FloatPrim>(&current.node)) {
                return defer_type(operation->type) && defer_terms(operation->arguments);
            }
            return false;
        };
        // Whether everything that waits is whole. Each turn takes one variant
        // from the vectors. The answer is yes only once nothing waits.
        const auto whole = [&]() -> bool {
            while (true) {
                if (!types.empty()) {
                    const Type* current = types[types.size() - 1];
                    types.pop_back();
                    if (!visit_type(*current)) {
                        return false;
                    }
                    continue;
                }
                if (!terms.empty()) {
                    const Term* current = terms[terms.size() - 1];
                    terms.pop_back();
                    if (!visit_term(*current)) {
                        return false;
                    }
                    continue;
                }
                return true;
            }
        };
        if (!defer_types(definition.parameters) || !defer_type(definition.result) || !whole()) {
            return fail(CoreErrorKind::MalformedType, "definition holds a valueless type");
        }
        if (!defer_term(definition.body) || !whole()) {
            return fail(CoreErrorKind::MalformedPrimitive, "definition body holds a valueless term or type");
        }
    }

    for (const Type& parameter : definition.parameters) {
        if (auto valid = validate_type(parameter); !valid) {
            return valid;
        }
    }
    if (auto valid = validate_type(definition.result); !valid) {
        return valid;
    }

    // The body is checked against the context as it stands, which excludes the
    // definition being added. A definition therefore cannot call itself or any
    // later definition, and the call graph stays acyclic.
    const CoreLimits limits{};
    auto body_type = type_of_impl(*this, definition.parameters, definition.body, limits, 0);
    if (!body_type) {
        return std::unexpected(body_type.error());
    }
    if (!(*body_type == definition.result)) {
        return fail(CoreErrorKind::TypeMismatch, "definition '" + definition.name + "' returns " +
                                                     describe(*body_type) + " but declares " +
                                                     describe(definition.result));
    }

    append_definition(std::move(definition));
    return {};
}

const Definition* Context::lookup(DefId id) const noexcept {
    for (const Definition& definition : definitions_) {
        if (definition.id == id) {
            return &definition;
        }
    }
    return nullptr;
}

std::expected<Type, CoreError> type_of(const Context& context, std::span<const Type> locals, const Term& term,
                                       const CoreLimits& limits) try {
    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
        return fail(CoreErrorKind::DepthLimitExceeded, "depth limit leaves no room for a checked successor");
    }
    return type_of_impl(context, locals, term, limits, 0);
} catch (const std::bad_variant_access&) {
    // The term, or a type it or a binder it names carries, is a variant that an
    // exception left valueless. Nothing has been changed, so the call refuses.
    return fail(CoreErrorKind::MalformedPrimitive, "term or local type holds a valueless variant");
}

std::expected<Term, CoreError> normalize(const Context& context, const Term& term, const CoreLimits& limits) try {
    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
        return fail(CoreErrorKind::DepthLimitExceeded, "depth limit leaves no room for a checked successor");
    }
    std::uint64_t steps = 0;
    return normalize_impl(context, term, limits, steps, 0);
} catch (const std::bad_variant_access&) {
    return fail(CoreErrorKind::MalformedPrimitive, "term holds a valueless variant");
}

std::string describe(const Context& context, const Term& term) {
    return describe_with_names(context, term);
}

} // namespace cppl::kernel
