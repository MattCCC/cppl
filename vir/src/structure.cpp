#include "cppl/vir/structure.hpp"

#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::vir {

const PlaceRef* addressed_local(const Expr& expression) {
    if (expression.type.representation.kind != source::RepresentationKind::Pointer)
        return nullptr;
    const auto* record = std::get_if<ValueType>(&expression.type.node);
    const auto* aggregate = std::get_if<Aggregate>(&expression.node);
    if (!record || record->projections.size() != 1 || !record->projections.front().is_boolean() || !aggregate ||
        aggregate->operands.size() != 2)
        return nullptr;
    const auto& flag = aggregate->operands.front();
    const auto& object = aggregate->operands.back();
    const auto* literal = std::get_if<IntLiteral>(&flag.node);
    const auto* read = std::get_if<PlaceRef>(&object.node);
    if (!flag.type.is_boolean() || !literal || literal->value != 0 || !object.type.is_integer() ||
        object.type.integer_type().width == 0 || !read || read->place.root.kind != PlaceRoot::Kind::Local ||
        read->place.root.version != 0 || !read->place.path.empty())
        return nullptr;
    return read;
}

namespace {

bool valid_type(const Type& type) {
    // Width zero denotes a mathematical domain. Machine operations
    // are limited to 64 bits, including nested record projections.
    const auto scalar = [](const Type& current) {
        if (const auto* integer = std::get_if<IntType>(&current.node))
            return integer->width <= 64;
        if (const auto* real = std::get_if<FloatType>(&current.node))
            return real->width == 32 || real->width == 64;
        return current.is_boolean() || current.is_proposition() || current.is_void();
    };
    if (!type.is_value())
        return scalar(type);
    std::vector<const ValueType*> pending{&std::get<ValueType>(type.node)};
    while (!pending.empty()) {
        const auto* record = pending.back();
        pending.pop_back();
        for (const auto& member : record->projections) {
            if (const auto* child = std::get_if<ValueType>(&member.node))
                pending.push_back(child);
            else if (!scalar(member))
                return false;
        }
    }
    return true;
}

bool predicate(const Expr& expression) {
    return expression.type.is_boolean() || expression.type.is_proposition();
}

bool floating_shape(const Floating& operation) {
    using Op = Floating::Op;
    const auto count = operation.operands.size();
    switch (operation.op) {
        case Op::Literal:
            return count == 0;
        case Op::Neg:
        case Op::FromInteger:
        case Op::Truncate:
        case Op::Convert:
            return count == 1;
        case Op::Add:
        case Op::Sub:
        case Op::Mul:
        case Op::Div:
        case Op::Equal:
        case Op::NotEqual:
        case Op::Less:
        case Op::LessEqual:
        case Op::Greater:
        case Op::GreaterEqual:
            return count == 2;
    }
    return false;
}

// SPEC: VERIFIED-001, VERIFIED-003. Validate both continuations even
// if only one is reachable. These local checks precede the path walk,
// which still establishes scope, storage versions and exhaustiveness.
bool shape(const Expr& expression, std::optional<std::size_t> parameters) {
    return std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, ParameterRef> || std::is_same_v<T, IntLiteral> ||
                          std::is_same_v<T, PlaceRef> || std::is_same_v<T, Iterate> ||
                          std::is_same_v<T, PathContradiction>) {
                return true; // Leaf or variable arity checked against the referenced declaration.
            } else if constexpr (std::is_same_v<T, Call>) {
                return std::ranges::all_of(node.effects, [&](const CallEffect& effect) {
                    return effect.argument < node.arguments.size() && valid_type(effect.declared);
                });
            } else if constexpr (std::is_same_v<T, Binary>) {
                const bool shift = node.op == BinaryOp::ShiftLeft || node.op == BinaryOp::ShiftRight;
                return node.operands.size() == 2 && node.op <= BinaryOp::MulOverflows && (!node.every_operand || shift);
            } else if constexpr (std::is_same_v<T, Negation> || std::is_same_v<T, Minus> ||
                                 std::is_same_v<T, Conversion> || std::is_same_v<T, EntryValue> ||
                                 std::is_same_v<T, UnsafeRegion>) {
                return node.operands.size() == 1;
            } else if constexpr (std::is_same_v<T, Projection>) {
                if (node.operands.size() != 1)
                    return false;
                const auto* subject = std::get_if<ValueType>(&node.operands.front().type.node);
                return subject && node.index < subject->projections.size();
            } else if constexpr (std::is_same_v<T, Element> || std::is_same_v<T, ExceptionalEdge>) {
                return node.operands.size() == 2;
            } else if constexpr (std::is_same_v<T, Aggregate>) {
                const auto* record = std::get_if<ValueType>(&expression.type.node);
                return record && (node.operands.size() == record->projections.size() || addressed_local(expression));
            } else if constexpr (std::is_same_v<T, FormalEquality>) {
                return expression.type.is_proposition() && valid_type(node.operand_type) && node.operands.size() == 2;
            } else if constexpr (std::is_same_v<T, Universal> || std::is_same_v<T, Existential>) {
                return expression.type.is_proposition() && node.body.size() == 1 && predicate(node.body.front()) &&
                       !node.binders.empty() && std::ranges::all_of(node.binders, [](const Type& binder) {
                           return valid_type(binder) && !binder.is_void() && !binder.is_proposition();
                       });
            } else if constexpr (std::is_same_v<T, Implication> || std::is_same_v<T, Connective>) {
                if constexpr (std::is_same_v<T, Connective>) {
                    if (node.kind > Connective::Kind::Equivalence)
                        return false;
                }
                return expression.type.is_proposition() && node.operands.size() == 2 &&
                       std::ranges::all_of(node.operands, predicate);
            } else if constexpr (std::is_same_v<T, InitializedRead>) {
                return node.operands.size() == 2 && node.operands.front().type.is_boolean() &&
                       node.site <= InitializedRead::Site::Handed;
            } else if constexpr (std::is_same_v<T, Conditional>) {
                return node.operands.size() == 3 && node.operands.front().type.is_boolean();
            } else if constexpr (std::is_same_v<T, PlaceVersion>) {
                return node.operands.size() == 2 && valid_type(node.declared);
            } else if constexpr (std::is_same_v<T, UnknownVersion>) {
                return node.operands.size() == 1 && valid_type(node.value_type);
            } else if constexpr (std::is_same_v<T, ElementBound>) {
                return node.extent.size() == 1 && node.operands.size() == 2;
            } else if constexpr (std::is_same_v<T, Loop>) {
                const auto count = node.operands.size();
                if (node.places.size() != node.heads.size() || node.heads.size() >= count)
                    return false;
                const auto clauses = count - node.heads.size() - 1;
                return node.invariants <= clauses && node.measures == clauses - node.invariants;
            } else if constexpr (std::is_same_v<T, ReturnState>) {
                return parameters && !node.operands.empty() && node.operands.size() - 1 == *parameters;
            } else if constexpr (std::is_same_v<T, CaseSplit>) {
                return !node.arms.empty() && node.arms.size() < node.operands.size() &&
                       node.operands.size() - node.arms.size() - 1 == node.discriminators;
            } else if constexpr (std::is_same_v<T, ExceptionalExit>) {
                return node.operands.size() <= 1;
            } else {
                static_assert(std::is_same_v<T, Floating>);
                return floating_shape(node);
            }
        },
        expression.node);
}

// Traverse the module without evaluating, unfolding or building a
// second tree. Keep the innermost offending source location.
class Check {
  public:
    std::optional<StructureError> module(const Module& unit) {
        std::set<LawId> laws;
        std::set<ProofId> proofs;
        for (const auto& function : unit.functions) {
            location_ = function.range.begin;
            if (!signature(function.parameters) || !valid_type(function.result) || function.purity > Purity::Pure ||
                (!function.contract && !function.redeclared_contracts.empty()))
                return error("invalid function signature or contract");
            parameters_ = function.parameters.size();
            const auto checked = [&](const Contract& stated) {
                return contract(stated, function.parameters);
            };
            if ((function.contract && !checked(*function.contract)) ||
                !std::ranges::all_of(function.redeclared_contracts, checked))
                return error("invalid contract or capability");
            for (const auto& use : function.memory_uses) {
                const auto& grant = use.requested;
                if (!function.contract || !function.returned_value || function.definition ||
                    function.defined_elsewhere || function.purity == Purity::Pure || use.arguments.empty() ||
                    grant.place.root.kind != PlaceRoot::Kind::Parameter || !grant.place.path.empty() ||
                    grant.place.root.version != 0 || !grant.location.is_valid() ||
                    (grant.kind != CapabilityKind::Readable && grant.kind != CapabilityKind::Writable) ||
                    grant.origin != CapabilityOrigin::TrustedLaw || grant.trusted_law.empty() || grant.nullable ||
                    grant.place.root.id >= function.parameters.size() || grant.extent.size() > 1 ||
                    !expressions(grant.extent) ||
                    std::ranges::any_of(use.arguments, [&](auto index) { return index >= function.parameters.size(); }))
                    return error("invalid trusted memory request");
            }
            if (!expressions(function.object_premises) || !optional(function.returned_value) ||
                !optional(function.definition))
                return error("invalid function body or definition");
        }
        parameters_.reset();
        for (const auto& law : unit.laws) {
            location_ = law.range.begin;
            if (!laws.insert(law.id).second || !signature(law.parameters) || !expressions(law.dependent_parameters) ||
                !premise(law.premise) || !claim(law.proposition))
                return error("invalid Law or duplicate Law identity");
        }
        for (const auto& assumption : unit.memory_assumptions) {
            location_ = assumption.range.begin;
            if (!signature(assumption.parameters) || !expressions(assumption.dependent_parameters) ||
                !premise(assumption.premise))
                return error("invalid memory assumption");
            for (const auto& capability : assumption.capabilities) {
                if (capability.kind == CapabilityKind::ValidRange || !expressions(capability.extent))
                    return error("invalid trusted extent");
            }
        }
        for (const auto& proof : unit.proofs) {
            location_ = proof.range.begin;
            if (!proofs.insert(proof.id).second || !signature(proof.parameters) ||
                !expressions(proof.dependent_parameters) || !claim(proof.proposition) || !steps(proof.steps))
                return error("invalid proof declaration, step or duplicate proof identity");
        }
        for (const auto& refinement : unit.refinements) {
            location_ = refinement.range.begin;
            if (!valid_type(refinement.base) || !signature(refinement.indices) || !claim(refinement.predicate))
                return error("invalid refinement");
        }
        return std::nullopt;
    }

  private:
    StructureError error(const std::string& reason) const {
        return {location_, reason};
    }

    static bool signature(const std::vector<Parameter>& parameters) {
        return std::ranges::all_of(parameters, [](const Parameter& parameter) { return valid_type(parameter.type); });
    }

    // VERIFIED-049. A view has one unsigned machine length and no
    // element payload. A model tag alone cannot authorize a range.
    static bool range_parameter(const Parameter& parameter) {
        const auto& type = parameter.type;
        if (parameter.passing != source::ParameterPassing::Value ||
            !source::is_sequence_view(type.representation.kind) || !type.representation.rejection.empty() ||
            !type.is_value())
            return false;
        const auto& fields = std::get<ValueType>(type.node).projections;
        return fields.size() == 1 && fields.front().is_integer() && fields.front().integer_type().width != 0 &&
               !fields.front().integer_type().is_signed;
    }

    // SPEC: VERIFIED-037, VERIFIED-044, TRUSTED-003. A verified
    // precondition cannot supply its own trusted memory assumption.
    bool contract(const Contract& stated, const std::vector<Parameter>& parameters) {
        for (const auto& capability : stated.capabilities) {
            const auto& root = capability.place.root;
            const bool range = capability.kind == CapabilityKind::ValidRange &&
                               root.kind == PlaceRoot::Kind::Parameter && root.id < parameters.size() &&
                               range_parameter(parameters[root.id]) && root.version == 0 &&
                               capability.place.path.empty() && capability.extent.empty() && !capability.nullable;
            if (capability.origin != CapabilityOrigin::Contract || !capability.trusted_law.empty() ||
                (!range && capability.kind != CapabilityKind::Readable &&
                 capability.kind != CapabilityKind::Writable)) {
                if (capability.location.is_valid())
                    location_ = capability.location;
                return false;
            }
            if (!expressions(capability.extent))
                return false;
        }
        return std::ranges::all_of(stated.preconditions, [&](const Expr& condition) { return claim(condition); }) &&
               claim(stated.postcondition) && expressions(stated.measures);
    }

    bool claim(const Expr& stated) {
        if (predicate(stated))
            return expression(stated);
        if (stated.provenance.range.begin.is_valid())
            location_ = stated.provenance.range.begin;
        return false;
    }

    bool premise(const std::optional<Expr>& condition) {
        return !condition || claim(*condition);
    }

    bool optional(const std::optional<Expr>& value) {
        return !value || expression(*value);
    }

    bool expressions(const std::vector<Expr>& values) {
        return std::ranges::all_of(values, [&](const Expr& value) { return expression(value); });
    }

    bool expression(const Expr& root) {
        const auto append = [&](const std::vector<Expr>& children) {
            for (const auto& child : children)
                pending_.push_back(&child);
        };
        pending_.push_back(&root);
        while (!pending_.empty()) {
            const Expr& current = *pending_.back();
            pending_.pop_back();
            if (!valid_type(current.type) || !shape(current, parameters_)) {
                if (current.provenance.range.begin.is_valid())
                    location_ = current.provenance.range.begin;
                return false;
            }
            std::visit(
                [&](const auto& node) {
                    if constexpr (requires { node.extent; })
                        append(node.extent);
                    if constexpr (requires { node.arguments; })
                        append(node.arguments);
                    if constexpr (requires { node.operands; })
                        append(node.operands);
                    if constexpr (requires { node.body; })
                        append(node.body);
                },
                current.node);
        }
        return true;
    }

    bool steps(const std::vector<ProofStep>& body) {
        std::vector<const ProofStep*> pending;
        const auto append = [&](const std::vector<ProofStep>& nested) {
            for (const auto& child : nested)
                pending.push_back(&child);
        };
        append(body);
        while (!pending.empty()) {
            const ProofStep& step = *pending.back();
            pending.pop_back();
            const auto valid = [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (requires { node.arguments; })
                    if (!expressions(node.arguments))
                        return false;
                if constexpr (std::is_same_v<T, AssumeStep> || std::is_same_v<T, LetStep>) {
                    if constexpr (std::is_same_v<T, LetStep>)
                        append(node.body);
                    return claim(node.proposition);
                } else if constexpr (std::is_same_v<T, CasesStep>) {
                    for (const auto& arm : node.arms)
                        append(arm.steps);
                    return expression(node.subject);
                } else if constexpr (std::is_same_v<T, ProductStep>) {
                    append(node.steps);
                    return expression(node.subject);
                } else if constexpr (std::is_same_v<T, InductionStep>) {
                    append(node.zero);
                    append(node.successor);
                    return valid_type(node.type);
                } else {
                    static_assert(std::is_same_v<T, ReflexivityStep> || std::is_same_v<T, ExactStep> ||
                                  std::is_same_v<T, ApplyStep> || std::is_same_v<T, RewriteStep> ||
                                  std::is_same_v<T, ContradictionStep>);
                    return true;
                }
            };
            if (!std::visit(valid, step.node))
                return false;
        }
        return true;
    }

    source::SourceLocation location_;
    std::optional<std::size_t> parameters_;
    std::vector<const Expr*> pending_;
};

} // namespace

std::optional<StructureError> check_structure(const Module& module) {
    return Check{}.module(module);
}

} // namespace cppl::vir
