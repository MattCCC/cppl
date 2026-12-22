// Evidence for a written proof step: claimed and instantiated propositions,
// and the rewrites and conversions between them.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/refutation/refute.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

using detail::Failure;

using detail::DefinitionMap;

// Whether evidence for `available` can stand as evidence for `goal`.
//
// The quantifier prefix and the type of the equality must agree: a proof term
// restates its binders, so a term built for one prefix is not a term for
// another. Whether the two equalities themselves coincide is left to the
// kernel, which is the point of `apply`.
bool conclusion_is_applicable(const kernel::Proposition& available, const kernel::Proposition& goal,
                              std::string& reason) {
    const auto* available_forall = std::get_if<kernel::Forall>(&available.node);
    const auto* goal_forall = std::get_if<kernel::Forall>(&goal.node);

    if (available_forall != nullptr && goal_forall != nullptr) {
        if (!(available_forall->binder == goal_forall->binder)) {
            reason = "it quantifies over '" + kernel::describe(available_forall->binder) +
                     "' where the goal quantifies over '" + kernel::describe(goal_forall->binder) + "'";
            return false;
        }
        return conclusion_is_applicable(*available_forall->body, *goal_forall->body, reason);
    }

    if (available_forall != nullptr || goal_forall != nullptr) {
        reason = "it quantifies over a different number of variables than the goal";
        return false;
    }

    const auto* available_implies = std::get_if<kernel::Implies>(&available.node);
    const auto* goal_implies = std::get_if<kernel::Implies>(&goal.node);

    if (available_implies != nullptr && goal_implies != nullptr) {
        return conclusion_is_applicable(*available_implies->premise, *goal_implies->premise, reason) &&
               conclusion_is_applicable(*available_implies->conclusion, *goal_implies->conclusion, reason);
    }

    if (available_implies != nullptr || goal_implies != nullptr) {
        reason = available_implies != nullptr ? "it supposes a premise the goal does not"
                                              : "the goal supposes a premise it does not";
        return false;
    }

    const auto* available_and = std::get_if<kernel::And>(&available.node);
    const auto* goal_and = std::get_if<kernel::And>(&goal.node);

    if (available_and != nullptr && goal_and != nullptr) {
        return conclusion_is_applicable(*available_and->left, *goal_and->left, reason) &&
               conclusion_is_applicable(*available_and->right, *goal_and->right, reason);
    }

    if (available_and != nullptr || goal_and != nullptr) {
        reason = available_and != nullptr ? "it states a conjunction the goal does not"
                                          : "the goal states a conjunction it does not";
        return false;
    }

    const auto* available_or = std::get_if<kernel::Or>(&available.node);
    const auto* goal_or = std::get_if<kernel::Or>(&goal.node);

    if (available_or != nullptr && goal_or != nullptr) {
        return conclusion_is_applicable(*available_or->left, *goal_or->left, reason) &&
               conclusion_is_applicable(*available_or->right, *goal_or->right, reason);
    }

    if (available_or != nullptr || goal_or != nullptr) {
        reason = available_or != nullptr ? "it states a disjunction the goal does not"
                                         : "the goal states a disjunction it does not";
        return false;
    }

    const auto* available_exists = std::get_if<kernel::Exists>(&available.node);
    const auto* goal_exists = std::get_if<kernel::Exists>(&goal.node);

    if (available_exists != nullptr && goal_exists != nullptr) {
        if (!(available_exists->binder == goal_exists->binder)) {
            reason = "it states a witness of '" + kernel::describe(available_exists->binder) +
                     "' where the goal states one of '" + kernel::describe(goal_exists->binder) + "'";
            return false;
        }
        return conclusion_is_applicable(*available_exists->body, *goal_exists->body, reason);
    }

    if (available_exists != nullptr || goal_exists != nullptr) {
        reason = available_exists != nullptr ? "it states an existential the goal does not"
                                             : "the goal states an existential it does not";
        return false;
    }

    const bool available_false = std::holds_alternative<kernel::Falsity>(available.node);
    const bool goal_false = std::holds_alternative<kernel::Falsity>(goal.node);
    if (available_false || goal_false) {
        if (available_false != goal_false) {
            reason = available_false ? "it concludes False where the goal is an equality"
                                     : "the goal is False and it concludes an equality";
        }
        return available_false == goal_false;
    }

    const auto& available_equality = std::get<kernel::Eq>(available.node);
    const auto& goal_equality = std::get<kernel::Eq>(goal.node);
    if (!(available_equality.type == goal_equality.type)) {
        reason = "it is an equality at '" + kernel::describe(available_equality.type) +
                 "' where the goal is an equality at '" + kernel::describe(goal_equality.type) + "'";
        return false;
    }
    return true;
}

} // namespace

namespace detail::generation {

// The proposition a `proves` clause claims.
//
// A law states what holds for every inhabitant of its parameters. Naming it at
// particular arguments claims one instance of it, which is that statement with
// the quantifiers instantiated: universal elimination, performed here on the
// proposition by the kernel's own substitution. What remains open are the
// proof's own parameters, and those are quantified back over the result.
//
// A refined law parameter's membership is part of the law's proposition, so
// the instance supposes it of the argument: the claim never states the law's
// conclusion at a value outside the parameter's type. The proof's parameters
// are quantified back with no membership of their own, so a proof claiming its
// law at its own parameters states exactly the law; a refined proof parameter
// the law does not refine is claimed of every value of its base type, which
// claims more and never less.
std::optional<kernel::Proposition> claimed_proposition(const vir::Proof& proof, const Obligation& obligation,
                                                       const Program& program, const DefinitionMap& definitions,
                                                       diagnostics::Engine& engine) {
    if (!proof.law)
        return obligation.goal;
    const auto& claim = std::get<vir::Call>(proof.proposition.node);
    TermLowering lowering(definitions, proof.parameters.size());

    kernel::Proposition instance = obligation.goal;
    for (const vir::Expr& argument : claim.arguments) {
        const auto* quantified = std::get_if<kernel::Forall>(&instance.node);
        if (quantified == nullptr) {
            report(engine, diagnostics::Category::UnsupportedSemantics, argument.provenance.range.begin,
                   "law '" + obligation.subject +
                       "' is named at more arguments than it "
                       "quantifies over");
            return std::nullopt;
        }

        // The claim is the law's proposition at the argument's value. An
        // argument whose operations C++ defines only under a condition has no
        // value where the condition fails, and nothing supposes it holds here,
        // so it is refused rather than given the value of the total primitive
        // (SPEC.md ARITH-010).
        if (const auto sites = detail::definedness_sites(argument); !sites.empty()) {
            report(
                engine, diagnostics::Category::UnsupportedSemantics, argument.provenance.range.begin,
                "proof '" + proof.name + "' claims law '" + obligation.subject +
                    "' at an argument whose behavior is not always defined: " + detail::explain(sites.front()).front(),
                "state the argument's condition as a premise of the law instead");
            return std::nullopt;
        }
        std::expected<kernel::Term, Failure> term = lowering.lower(argument);
        if (!term) {
            report(engine, diagnostics::Category::UnsupportedSemantics, term.error().location,
                   "proof '" + proof.name + "' claims law '" + obligation.subject +
                       "' at a term the formal core cannot state: " + term.error().reason);
            return std::nullopt;
        }
        instance = kernel::instantiate(*quantified->body, *term);
    }

    auto ranged = range_dependent_parameters(program, definitions, proof.parameters, proof.dependent_parameters,
                                             std::move(instance), true);
    if (!ranged) {
        report(engine, diagnostics::Category::UnsupportedSemantics, proof.range.begin,
               "dependent proof signature cannot be stated: " + ranged.error().reason);
        return std::nullopt;
    }
    instance = std::move(*ranged);
    for (auto parameter = proof.parameters.rbegin(); parameter != proof.parameters.rend(); ++parameter) {
        const std::optional<kernel::Type> binder = lower_type(parameter->type);
        if (!binder.has_value()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, proof.range.begin,
                   "proof '" + proof.name + "' quantifies over '" + vir::describe(parameter->type) +
                       "', which the formal core does not represent");
            return std::nullopt;
        }
        instance = kernel::Proposition::for_all(*binder, std::move(instance));
    }

    return instance;
}

} // namespace detail::generation

namespace {

// Inspect every observation and application, including projections and
// indexed observations. A variable hidden in a collection access is no less
// scope-dependent than one directly used in arithmetic.
bool mentions_variable(const kernel::Term& term, std::size_t cutoff = 0) {
    if (const auto* variable = std::get_if<kernel::Var>(&term.node))
        return variable->index.value >= cutoff;
    return std::visit(
        [cutoff](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                return std::ranges::any_of(
                    node.arguments, [cutoff](const auto& argument) { return mentions_variable(argument, cutoff); });
            } else {
                return false;
            }
        },
        term.node);
}

bool mentions_variable(const kernel::Proposition& proposition, std::size_t cutoff = 0) {
    return std::visit(
        [cutoff](const auto& node) {
            if constexpr (requires {
                              node.lhs;
                              node.rhs;
                          }) {
                return mentions_variable(node.lhs, cutoff) || mentions_variable(node.rhs, cutoff);
            } else if constexpr (requires {
                                     node.binder;
                                     node.body;
                                 }) {
                return mentions_variable(*node.body, cutoff + 1);
            } else if constexpr (requires {
                                     node.premise;
                                     node.conclusion;
                                 }) {
                return mentions_variable(*node.premise, cutoff) || mentions_variable(*node.conclusion, cutoff);
            } else if constexpr (requires {
                                     node.left;
                                     node.right;
                                 }) {
                return mentions_variable(*node.left, cutoff) || mentions_variable(*node.right, cutoff);
            } else {
                return false;
            }
        },
        proposition.node);
}

} // namespace

namespace detail::generation {

// SPEC: LAW-003, FORALL-001, PROOF-007, PROOF-016. Only implications
// whose premises stay on the result may precede the next universal.
const kernel::Forall* next_quantifier(const kernel::Proposition& proposition) {
    const auto* current = &proposition;
    unsigned premises = 0;
    while (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
        if (++premises > 32)
            return nullptr;
        current = &*implication->conclusion;
    }
    return std::get_if<kernel::Forall>(&current->node);
}

void specialize_evidence(kernel::Proposition& proposition, kernel::ProofTerm& evidence,
                         const kernel::Forall& quantified, const kernel::Term& argument) {
    auto eliminated = kernel::instantiate(*quantified.body, argument);
    if (std::holds_alternative<kernel::Forall>(proposition.node)) {
        evidence = kernel::ProofTerm::forall_elimination(std::move(proposition), std::move(evidence), argument);
        proposition = std::move(eliminated);
        return;
    }

    // From H : P -> Q -> forall x. R(x), derive P -> Q -> R(t).
    // Bind H once outside the new premises so that its own open
    // hypotheses keep their indices. No premise has been discharged.
    std::vector<const kernel::Proposition*> prefix;
    const auto* current = &proposition;
    while (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
        prefix.push_back(current);
        current = &*implication->conclusion;
    }
    auto index = static_cast<std::uint32_t>(prefix.size());
    auto use = kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{index});
    for (const auto* stated : prefix) {
        auto premise = kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{--index});
        use = kernel::ProofTerm::implication_elimination(*stated, std::move(use), std::move(premise));
    }
    use = kernel::ProofTerm::forall_elimination(*current, std::move(use), argument);
    for (const auto* stated : std::views::reverse(prefix)) {
        const auto& premise = *std::get<kernel::Implies>(stated->node).premise;
        use = kernel::ProofTerm::implication_introduction(premise, std::move(use));
        eliminated = kernel::Proposition::implication(premise, std::move(eliminated));
    }
    auto derived = kernel::ProofTerm::implication_introduction(proposition, std::move(use));
    evidence = kernel::ProofTerm::implication_elimination(
        kernel::Proposition::implication(std::move(proposition), eliminated), std::move(derived), std::move(evidence));
    proposition = std::move(eliminated);
}

// `depth` is how many binders enclose the goal this evidence is being offered
// for. The proof's parameters are the outermost of them, so an argument naming
// one is lowered against that depth rather than against the parameter list.
std::optional<Instantiation> instantiate_evidence(const vir::Proof& proof, const std::string& evidence,
                                                  Instantiation state, const std::vector<vir::Expr>& arguments,
                                                  std::size_t depth, const DefinitionMap& definitions,
                                                  const Program& program, diagnostics::Engine& engine) {
    // Each argument is a specification expression evaluated in the current
    // proof context. The core's primitives are total, but C++ source terms
    // are not. Owe their definedness, including guarded pure calls,
    // collection access and refinement conditions, before using their value.
    const detail::TermLowerer lower = [&](const vir::Expr& expression) {
        TermLowering lowering(definitions, depth);
        return lowering.specifying(program.guarded).lower(expression);
    };

    for (const vir::Expr& argument : arguments) {
        const source::SourceLocation& location = argument.provenance.range.begin;

        const auto* quantified = next_quantifier(state.proposition);
        if (quantified == nullptr) {
            report(engine, diagnostics::Category::ProofFailure, location,
                   "proof '" + evidence +
                       "' is instantiated at more arguments than it "
                       "quantifies over",
                   "at this argument it establishes " + kernel::describe(state.proposition) +
                       ", which quantifies over nothing");
            return std::nullopt;
        }

        const std::optional<kernel::Type> type = lower_type(argument.type);
        if (!type.has_value() || !(*type == quantified->binder)) {
            report(engine, diagnostics::Category::ProofFailure, location,
                   "proof '" + evidence + "' quantifies over '" + kernel::describe(quantified->binder) +
                       "' and cannot be instantiated at a term of type '" + vir::describe(argument.type) + "'");
            return std::nullopt;
        }

        std::expected<kernel::Term, Failure> term = lower(argument);
        if (!term) {
            report(engine, diagnostics::Category::UnsupportedSemantics, term.error().location,
                   "proof '" + proof.name + "' instantiates '" + evidence +
                       "' at a term the formal core cannot state: " + term.error().reason);
            return std::nullopt;
        }
        auto required = detail::definedness_of(argument, lower, &program.guarded, &program);
        if (!required) {
            report(engine, diagnostics::Category::UnsupportedSemantics, required.error().location,
                   "the arguments of '" + evidence + "' cannot be checked: " + required.error().reason);
            return std::nullopt;
        }
        if (*required) {
            state.open = state.open || mentions_variable(**required);
            state.required = detail::conjoined(std::move(state.required), std::move(*required));
        }

        state.open = state.open || mentions_variable(*term);
        specialize_evidence(state.proposition, state.term, *quantified, *term);
    }

    return state;
}

// The statement a goal makes underneath the quantifiers it leads with, and the
// binders passed on the way.
const kernel::Proposition* under_quantifiers(const kernel::Proposition& goal, std::vector<kernel::Type>& binders) {
    const kernel::Proposition* inner = &goal;
    while (const auto* quantified = std::get_if<kernel::Forall>(&inner->node)) {
        binders.push_back(quantified->binder);
        inner = &*quantified->body;
    }
    return inner;
}

} // namespace detail::generation

namespace {

kernel::Term abstract_occurrences(const kernel::Term& term, const kernel::Term& target, std::uint32_t depth,
                                  bool& found);

kernel::Proposition abstract_occurrences(const kernel::Proposition& proposition, const kernel::Term& target,
                                         std::uint32_t depth, bool& found) {
    if (const auto* quantified = std::get_if<kernel::Forall>(&proposition.node)) {
        return kernel::Proposition::for_all(
            quantified->binder, abstract_occurrences(*quantified->body, kernel::shift(target, 1), depth + 1, found));
    }
    if (const auto* implication = std::get_if<kernel::Implies>(&proposition.node)) {
        return kernel::Proposition::implication(abstract_occurrences(*implication->premise, target, depth, found),
                                                abstract_occurrences(*implication->conclusion, target, depth, found));
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&proposition.node)) {
        return kernel::Proposition::conjunction(abstract_occurrences(*conjunction->left, target, depth, found),
                                                abstract_occurrences(*conjunction->right, target, depth, found));
    }
    if (const auto* disjunction = std::get_if<kernel::Or>(&proposition.node)) {
        return kernel::Proposition::disjunction(abstract_occurrences(*disjunction->left, target, depth, found),
                                                abstract_occurrences(*disjunction->right, target, depth, found));
    }
    if (std::holds_alternative<kernel::Falsity>(proposition.node)) {
        return proposition;
    }
    if (const auto* existential = std::get_if<kernel::Exists>(&proposition.node)) {
        return kernel::Proposition::exists(
            existential->binder, abstract_occurrences(*existential->body, kernel::shift(target, 1), depth + 1, found));
    }
    const auto& equality = std::get<kernel::Eq>(proposition.node);
    return kernel::Proposition::equality(equality.type, abstract_occurrences(equality.lhs, target, depth, found),
                                         abstract_occurrences(equality.rhs, target, depth, found));
}

kernel::Term abstract_occurrences(const kernel::Term& term, const kernel::Term& target, std::uint32_t depth,
                                  bool& found) {
    if (term == target) {
        found = true;
        return kernel::Term::variable(kernel::VarIndex{depth});
    }
    if (const auto* call = std::get_if<kernel::Call>(&term.node)) {
        std::vector<kernel::Term> arguments;
        arguments.reserve(call->arguments.size());
        for (const kernel::Term& argument : call->arguments) {
            arguments.push_back(abstract_occurrences(argument, target, depth, found));
        }
        return kernel::Term::call(call->callee, std::move(arguments));
    }
    if (const auto* primitive = std::get_if<kernel::Prim>(&term.node)) {
        std::vector<kernel::Term> arguments;
        arguments.reserve(primitive->arguments.size());
        for (const kernel::Term& argument : primitive->arguments) {
            arguments.push_back(abstract_occurrences(argument, target, depth, found));
        }
        return kernel::Term::primitive(primitive->op, primitive->type, std::move(arguments));
    }
    if (const auto* floating = std::get_if<kernel::FloatPrim>(&term.node)) {
        std::vector<kernel::Term> arguments;
        arguments.reserve(floating->arguments.size());
        for (const kernel::Term& argument : floating->arguments) {
            arguments.push_back(abstract_occurrences(argument, target, depth, found));
        }
        return kernel::Term::float_primitive(floating->op, floating->type, std::move(arguments));
    }
    if (const auto* projected = std::get_if<kernel::Projection>(&term.node)) {
        kernel::Projection changed = *projected;
        for (auto& argument : changed.arguments)
            argument = abstract_occurrences(argument, target, depth, found);
        return kernel::Term{std::move(changed)};
    }
    if (const auto* element = std::get_if<kernel::Element>(&term.node)) {
        kernel::Element changed = *element;
        for (auto& argument : changed.arguments)
            argument = abstract_occurrences(argument, target, depth, found);
        return kernel::Term{std::move(changed)};
    }
    return term;
}

// The order a comparison of two integers states, as `Less`, `LessEqual`,
// `Equal` or `NotEqual` of its operands in that order: a comparison that is
// zero states the complementary order, and `a > b` and `a >= b` state
// `b < a` and `b <= a` (SPEC.md EQ-004, PROOF-020).
struct StatedOrder {
    kernel::PrimOp op = kernel::PrimOp::Less;
    kernel::IntType type;
    kernel::Term left;
    kernel::Term right;
};

std::optional<StatedOrder> stated_order(const kernel::Eq& equality) {
    const auto* boolean = std::get_if<kernel::IntType>(&equality.type.node);
    const auto* compared = std::get_if<kernel::Prim>(&equality.lhs.node);
    const auto* truth = std::get_if<kernel::Literal>(&equality.rhs.node);
    if (boolean == nullptr || *boolean != kernel::IntType{1, kernel::Signedness::Unsigned} || compared == nullptr ||
        truth == nullptr || compared->arguments.size() != 2 || (truth->value != 0 && truth->value != 1))
        return std::nullopt;
    using Op = kernel::PrimOp;
    Op op = compared->op;
    if (truth->value == 0) {
        switch (op) {
            case Op::Less:
                op = Op::GreaterEqual;
                break;
            case Op::LessEqual:
                op = Op::Greater;
                break;
            case Op::Greater:
                op = Op::LessEqual;
                break;
            case Op::GreaterEqual:
                op = Op::Less;
                break;
            case Op::Equal:
                op = Op::NotEqual;
                break;
            case Op::NotEqual:
                op = Op::Equal;
                break;
            default:
                return std::nullopt;
        }
    }
    const kernel::Term& first = compared->arguments[0];
    const kernel::Term& second = compared->arguments[1];
    switch (op) {
        case Op::Less:
        case Op::LessEqual:
        case Op::Equal:
        case Op::NotEqual:
            return StatedOrder{op, compared->type, first, second};
        case Op::Greater:
            return StatedOrder{Op::Less, compared->type, second, first};
        case Op::GreaterEqual:
            return StatedOrder{Op::LessEqual, compared->type, second, first};
        default:
            return std::nullopt;
    }
}

// SPEC: EQ-004, PROOF-020. Closed evidence of `forall a b. from -> to` for two
// comparisons of integers stating one order of the same operands, `a` standing
// for the first operand of that order and `b` for the second, and the
// propositions it states once instantiated at them: linear arithmetic over two
// variables of the operands' type, which the kernel checks against the system
// it states for itself. Nothing where the two state different orders.
struct OrderLemma {
    kernel::Proposition quantified;
    kernel::ProofTerm evidence;
    kernel::Term first;
    kernel::Term second;
};

std::optional<OrderLemma> order_lemma(const kernel::Eq& from, const kernel::Eq& to) {
    const auto stated = stated_order(from);
    const auto wanted = stated_order(to);
    if (!stated || !wanted || stated->type != wanted->type || stated->op != wanted->op)
        return std::nullopt;
    const bool symmetric = stated->op == kernel::PrimOp::Equal || stated->op == kernel::PrimOp::NotEqual;
    const bool same = stated->left == wanted->left && stated->right == wanted->right;
    if (!same && !(symmetric && stated->left == wanted->right && stated->right == wanted->left))
        return std::nullopt;
    const kernel::Term& first = stated->left;
    const kernel::Term& second = stated->right;
    // Each operand of either comparison is one of the two, read as the bound
    // variable standing for it.
    const auto abstracted = [&](const kernel::Eq& equality) {
        const auto& compared = std::get<kernel::Prim>(equality.lhs.node);
        std::vector<kernel::Term> operands;
        operands.reserve(compared.arguments.size());
        for (const kernel::Term& operand : compared.arguments)
            operands.push_back(kernel::Term::variable(kernel::VarIndex{operand == first ? 1U : 0U}));
        return kernel::Proposition::equality(
            equality.type, kernel::Term::primitive(compared.op, compared.type, std::move(operands)), equality.rhs);
    };
    const kernel::Proposition premise = abstracted(from);
    const kernel::Proposition conclusion = abstracted(to);
    const kernel::Type operand{stated->type};
    const kernel::Type locals[] = {operand, operand};
    const kernel::Proposition facts[] = {premise};
    const auto system = kernel::arithmetic_system(kernel::Context{}, facts, conclusion, kernel::CoreLimits{}, locals);
    if (!system)
        return std::nullopt;
    auto certificate = refutation::refute(*system);
    if (!certificate)
        return std::nullopt;
    std::vector<kernel::ArithmeticFact> used;
    used.push_back(kernel::ArithmeticFact{
        premise, kernel::Box<kernel::ProofTerm>{kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{0})}});
    auto body = kernel::ProofTerm::implication_introduction(
        premise, kernel::ProofTerm::linear_arithmetic(std::move(used), std::move(*certificate)));
    return OrderLemma{
        kernel::Proposition::for_all(
            operand, kernel::Proposition::for_all(operand, kernel::Proposition::implication(premise, conclusion))),
        kernel::ProofTerm::forall_introduction(operand,
                                               kernel::ProofTerm::forall_introduction(operand, std::move(body))),
        first, second};
}

// Evidence for `to` from `evidence` for `from` by the lemma above, instantiated
// at the operands; nothing where it does not restate the two exactly.
std::optional<kernel::ProofTerm> through_order(const kernel::Eq& from, const kernel::Eq& to,
                                               const kernel::ProofTerm& evidence) {
    auto lemma = order_lemma(from, to);
    if (!lemma)
        return std::nullopt;
    const auto& outer = std::get<kernel::Forall>(lemma->quantified.node);
    const kernel::Proposition inner = kernel::instantiate(*outer.body, lemma->first);
    const auto& quantified = std::get<kernel::Forall>(inner.node);
    const kernel::Proposition implication = kernel::instantiate(*quantified.body, lemma->second);
    if (implication != kernel::Proposition::implication(kernel::Proposition{from}, kernel::Proposition{to}))
        return std::nullopt;
    // The two are one proposition read twice, so a proof of one is checked as
    // a proof of the other only through the instantiated lemma.
    auto at_first = kernel::ProofTerm::forall_elimination(lemma->quantified, std::move(lemma->evidence), lemma->first);
    auto at_both = kernel::ProofTerm::forall_elimination(inner, std::move(at_first), lemma->second);
    return kernel::ProofTerm::implication_elimination(implication, std::move(at_both), evidence);
}

// Whether `available` is `goal` once the terms each equality in them compares
// are normalized, or once each comparison is read as the order it states, the
// two being alike in every other respect: definitional conversion of a
// proposition (SPEC.md 7.1, EQ-004, 15.6.2).
bool alike(const kernel::Context& context, const kernel::Proposition& available, const kernel::Proposition& goal,
           std::size_t& remaining, unsigned depth) {
    if (available == goal)
        return true;
    if (depth > 64 || remaining == 0)
        return false;
    --remaining;
    const auto beneath = [&](const kernel::Proposition& from, const kernel::Proposition& to) {
        return alike(context, from, to, remaining, depth + 1);
    };
    return std::visit(
        [&](const auto& from) {
            using Node = std::decay_t<decltype(from)>;
            const auto* to = std::get_if<Node>(&goal.node);
            if (to == nullptr)
                return false;
            if constexpr (std::is_same_v<Node, kernel::Eq>) {
                const auto agree = [&](const kernel::Term& one, const kernel::Term& other) {
                    const auto left = kernel::normalize(context, one, kernel::CoreLimits{});
                    const auto right = kernel::normalize(context, other, kernel::CoreLimits{});
                    return left && right && *left == *right;
                };
                return from.type == to->type &&
                       ((agree(from.lhs, to->lhs) && agree(from.rhs, to->rhs)) || order_lemma(from, *to).has_value());
            } else if constexpr (std::is_same_v<Node, kernel::Implies>) {
                return beneath(*from.premise, *to->premise) && beneath(*from.conclusion, *to->conclusion);
            } else if constexpr (std::is_same_v<Node, kernel::And> || std::is_same_v<Node, kernel::Or>) {
                return beneath(*from.left, *to->left) && beneath(*from.right, *to->right);
            } else if constexpr (std::is_same_v<Node, kernel::Forall> || std::is_same_v<Node, kernel::Exists>) {
                return from.binder == to->binder && beneath(*from.body, *to->body);
            } else {
                return true;
            }
        },
        available.node);
}

} // namespace

// Definitional conversion is derived from the existing equality rule. Both
// conversions are explicit reflexivity evidence, checked independently by the
// kernel; normalization in the producer merely chooses when to offer them.
kernel::ProofTerm convert_equality(const kernel::Eq& from, const kernel::Eq& to, kernel::ProofTerm evidence) {
    const auto hole = kernel::Term::variable(kernel::VarIndex{0});
    auto right = kernel::ProofTerm::equality_elimination(
        to.type, to.rhs, from.rhs, kernel::Proposition::equality(to.type, kernel::shift(from.lhs, 1), hole),
        kernel::ProofTerm::reflexivity(), std::move(evidence));
    return kernel::ProofTerm::equality_elimination(
        to.type, to.lhs, from.lhs, kernel::Proposition::equality(to.type, hole, kernel::shift(to.rhs, 1)),
        kernel::ProofTerm::reflexivity(), std::move(right));
}

namespace {

// Evidence for `from -> to`, which names no premise but its own, so it stands
// beneath whatever is in scope.
kernel::ProofTerm conversion(const kernel::Proposition& from, const kernel::Proposition& to);

// Evidence for `to` from evidence for `from`.
kernel::ProofTerm through_conversion(const kernel::Proposition& from, const kernel::Proposition& to,
                                     kernel::ProofTerm evidence) {
    if (from == to)
        return evidence;
    const auto* stated = std::get_if<kernel::Eq>(&from.node);
    const auto* wanted = std::get_if<kernel::Eq>(&to.node);
    if (stated != nullptr && wanted != nullptr) {
        if (auto ordered = through_order(*stated, *wanted, evidence))
            return std::move(*ordered);
        return convert_equality(*stated, *wanted, std::move(evidence));
    }
    return kernel::ProofTerm::implication_elimination(kernel::Proposition::implication(from, to), conversion(from, to),
                                                      std::move(evidence));
}

kernel::ProofTerm conversion(const kernel::Proposition& from, const kernel::Proposition& to) {
    using Evidence = kernel::ProofTerm;
    const auto premise = [](std::uint32_t index) {
        return Evidence::hypothesis(kernel::HypothesisIndex{index});
    };
    const auto here = kernel::Term::variable(kernel::VarIndex{0});
    const auto body = [&]() -> Evidence {
        if (const auto* stated = std::get_if<kernel::Implies>(&from.node)) {
            const auto& wanted = std::get<kernel::Implies>(to.node);
            auto supposed = through_conversion(*wanted.premise, *stated->premise, premise(0));
            auto concluded = Evidence::implication_elimination(from, premise(1), std::move(supposed));
            return Evidence::implication_introduction(
                *wanted.premise, through_conversion(*stated->conclusion, *wanted.conclusion, std::move(concluded)));
        }
        if (const auto* stated = std::get_if<kernel::And>(&from.node)) {
            const auto& wanted = std::get<kernel::And>(to.node);
            return Evidence::conjunction_introduction(
                through_conversion(*stated->left, *wanted.left,
                                   Evidence::conjunction_elimination(from, premise(0), false)),
                through_conversion(*stated->right, *wanted.right,
                                   Evidence::conjunction_elimination(from, premise(0), true)));
        }
        if (const auto* stated = std::get_if<kernel::Or>(&from.node)) {
            const auto& wanted = std::get<kernel::Or>(to.node);
            const auto side = [&](const kernel::Proposition& one, const kernel::Proposition& other, bool right) {
                return Evidence::implication_introduction(
                    one, Evidence::disjunction_introduction(through_conversion(one, other, premise(0)), right));
            };
            return Evidence::disjunction_elimination(from, premise(0), side(*stated->left, *wanted.left, false),
                                                     side(*stated->right, *wanted.right, true));
        }
        if (const auto* stated = std::get_if<kernel::Forall>(&from.node)) {
            const auto& wanted = std::get<kernel::Forall>(to.node);
            return Evidence::forall_introduction(
                wanted.binder,
                through_conversion(*stated->body, *wanted.body,
                                   Evidence::forall_elimination(kernel::shift(from, 1), premise(0), here)));
        }
        if (const auto* stated = std::get_if<kernel::Exists>(&from.node)) {
            const auto& wanted = std::get<kernel::Exists>(to.node);
            auto witnessed =
                Evidence::existential_introduction(wanted.binder, here, kernel::shift(*wanted.body, 1, 1),
                                                   through_conversion(*stated->body, *wanted.body, premise(0)));
            return Evidence::existential_elimination(
                from, premise(0),
                Evidence::forall_introduction(stated->binder,
                                              Evidence::implication_introduction(*stated->body, std::move(witnessed))));
        }
        return premise(0);
    };
    return Evidence::implication_introduction(from, body());
}

} // namespace

namespace detail::generation {

// The context a rewrite transports through: the goal with every occurrence of
// `target` standing for the hole.
//
// Which occurrences a rewrite transforms is a question about what the author
// meant, so it is settled here rather than in the kernel. Every occurrence is
// the rule, and it is the whole rule: nothing is searched for and nothing is
// weighed. The context is then handed to the kernel as part of the proof term,
// and the kernel checks that filling it yields the goal, so a choice made here
// can only fail to prove something - never prove the wrong thing.
std::optional<kernel::Proposition> make_rewrite_context(const kernel::Proposition& goal, const kernel::Term& target) {
    // The context stands underneath one more binder than the goal does - the
    // hole itself - so the goal is restated for that depth before the
    // occurrences are taken out of it.
    bool found = false;
    kernel::Proposition motive = abstract_occurrences(kernel::shift(goal, 1), kernel::shift(target, 1), 0, found);
    if (!found) {
        return std::nullopt;
    }
    return motive;
}

kernel::ProofTerm quantify(const std::vector<kernel::Type>& binders, kernel::ProofTerm term) {
    for (const auto& binder : std::views::reverse(binders)) {
        term = kernel::ProofTerm::forall_introduction(binder, std::move(term));
    }
    return term;
}

bool convertible(const kernel::Context& context, const kernel::Proposition& available,
                 const kernel::Proposition& goal) {
    std::size_t remaining = 4096;
    return alike(context, available, goal, remaining, 0);
}

kernel::ProofTerm converted(const kernel::Proposition& available, const kernel::Proposition& goal,
                            kernel::ProofTerm evidence) {
    return through_conversion(available, goal, std::move(evidence));
}

// How many premises stand between a statement's evidence and the goal.
//
// Deciding this needs the two propositions and nothing else, so it is settled
// before any statement is consumed to discharge them. `exact` offers the goal
// itself and so discharges nothing: peeling a premise is what `apply` means.
std::optional<std::size_t> premises_before_the_goal(const kernel::Context& context,
                                                    const kernel::Proposition& available,
                                                    const kernel::Proposition& goal, bool exact, std::string& reason,
                                                    bool partial) {
    if (exact) {
        return available == goal || convertible(context, available, goal) ? std::optional<std::size_t>{0}
                                                                          : std::nullopt;
    }

    const kernel::Proposition* current = &available;
    std::size_t discharged = 0;
    while (true) {
        if (conclusion_is_applicable(*current, goal, reason)) {
            return discharged;
        }
        if (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
            current = &*implication->conclusion;
        } else if (const auto* owed = std::get_if<kernel::And>(&current->node); partial && owed != nullptr) {
            current = &*owed->right;
        } else {
            return std::nullopt;
        }
        ++discharged;
    }
}

} // namespace detail::generation

} // namespace cppl::obligations
