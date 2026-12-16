#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {

namespace k = kernel;
using Wide = k::Wide;

k::Term literal(const k::IntType& type, Wide value) {
    return k::Term::literal(type, value);
}

k::Term variable(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term times(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::MulWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term minus(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::SubWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term converted(const k::IntType& type, k::Term operand) {
    return k::Term::primitive(k::PrimOp::Convert, type, {std::move(operand)});
}

k::Proposition at_most(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, type, {std::move(lhs), std::move(rhs)}), true);
}

void split(const k::Proposition& proposition, k::ProofTerm evidence, std::vector<Known>& into) {
    into.push_back(Known{proposition, evidence});
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        split(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), into);
        split(*conjunction->right, k::ProofTerm::conjunction_elimination(proposition, std::move(evidence), true), into);
    }
}

namespace {

// The constraints and disjunctions of a system's own that a certificate draws
// on: a sum's positions below `stated`, which name the system's constraints
// whatever was added above them, and the disjunction of each case analysis.
void drawn_on(const k::ArithmeticCertificate& certificate, std::size_t stated, std::vector<bool>& constraints,
              std::vector<bool>& disjunctions) {
    if (const auto* sum = std::get_if<k::FarkasSum>(&certificate.node)) {
        for (const auto& [position, multiplier] : sum->multipliers) {
            if (position < stated) {
                constraints[position] = true;
            }
        }
    } else if (const auto* split = std::get_if<k::IntegerSplit>(&certificate.node)) {
        drawn_on(*split->at_most_zero, stated, constraints, disjunctions);
        drawn_on(*split->at_least_one, stated, constraints, disjunctions);
    } else {
        const auto& cases = std::get<k::DisjunctionCases>(certificate.node);
        if (cases.disjunction < disjunctions.size()) {
            disjunctions[cases.disjunction] = true;
        }
        drawn_on(*cases.first, stated, constraints, disjunctions);
        drawn_on(*cases.second, stated, constraints, disjunctions);
    }
}

// Which facts contributed a constraint or disjunction the certificate draws on.
// A system states its facts in order, so a prefix of them says where each one's
// part ends. Only the prefixes that separate drawn parts are built.
class FactsDrawnOn {
  public:
    FactsDrawnOn(const k::Context& context, std::span<const k::Type> binders, std::span<const k::Proposition> facts,
                 const std::vector<bool>& constraints, const std::vector<bool>& disjunctions)
        : context_(context),
          binders_(binders),
          facts_(facts),
          constraints_(constraints),
          disjunctions_(disjunctions) {}

    // In the facts' order; empty when a prefix has no system.
    std::vector<std::size_t> indices() {
        // What the system states past the last fact is the goal's.
        if (!collect(0, {}, facts_.size() + 1, {constraints_.size(), disjunctions_.size()})) {
            return {};
        }
        return std::move(drawn_);
    }

  private:
    struct End {
        std::size_t constraints = 0;
        std::size_t disjunctions = 0;
    };

    std::optional<End> end_of(std::size_t count) const {
        const auto system =
            k::arithmetic_system(context_, facts_.first(count), k::Proposition::falsity(), k::CoreLimits{}, binders_);
        if (!system) {
            return std::nullopt;
        }
        return End{system->constraints.size(), system->disjunctions.size()};
    }

    static bool any(const std::vector<bool>& drawn, std::size_t from, std::size_t to) {
        return std::ranges::any_of(std::views::iota(from, to), [&](std::size_t position) { return drawn[position]; });
    }

    bool collect(std::size_t first, End begin, std::size_t last, End end) {
        if (!any(constraints_, begin.constraints, end.constraints) &&
            !any(disjunctions_, begin.disjunctions, end.disjunctions)) {
            return true;
        }
        if (last - first == 1) {
            if (first < facts_.size()) {
                drawn_.push_back(first);
            }
            return true;
        }
        const std::size_t middle = first + (last - first) / 2;
        const auto between = end_of(middle);
        return between && collect(first, begin, middle, *between) && collect(middle, *between, last, end);
    }

    const k::Context& context_;
    std::span<const k::Type> binders_;
    std::span<const k::Proposition> facts_;
    const std::vector<bool>& constraints_;
    const std::vector<bool>& disjunctions_;
    std::vector<std::size_t> drawn_;
};

} // namespace

// The facts a step is given are kept only where its certificate draws on
// them. Each carries its own evidence, a lemma's whole proof among them, so a
// step that restated every fact in scope would copy every proof into every
// step. Which constraints a fact states is read from the system of the facts
// before it, which the translation states first and in order; the narrower
// step is searched again, and the wider one kept if that fails.
std::optional<k::ProofTerm> linear(Refuter& refuter, std::span<const k::Type> binders, std::span<const Known> facts,
                                   const k::Proposition& goal) {
    std::vector<const Known*> offered;
    std::vector<k::Proposition> propositions;
    for (const Known& fact : facts) {
        if (!std::holds_alternative<k::Eq>(fact.proposition.node) ||
            std::ranges::contains(propositions, fact.proposition)) {
            continue;
        }
        propositions.push_back(fact.proposition);
        offered.push_back(&fact);
    }
    if (offered.size() > k::CoreLimits{}.max_arithmetic_facts) {
        return std::nullopt;
    }
    auto certificate = refuter.refute(binders, propositions, goal);
    if (!certificate) {
        return std::nullopt;
    }
    const auto& system = refuter.system(binders, propositions, goal);
    if (!system) {
        return std::nullopt;
    }
    std::vector<bool> constraints(system->constraints.size(), false);
    std::vector<bool> disjunctions(system->disjunctions.size(), false);
    drawn_on(*certificate, system->constraints.size(), constraints, disjunctions);
    const std::vector<std::size_t> needed =
        FactsDrawnOn(refuter.context(), binders, propositions, constraints, disjunctions).indices();
    if (!needed.empty() && needed.size() < propositions.size()) {
        std::vector<k::Proposition> narrowed;
        narrowed.reserve(needed.size());
        for (const std::size_t index : needed) {
            narrowed.push_back(propositions[index]);
        }
        if (auto fewer = refuter.refute(binders, narrowed, goal)) {
            std::vector<k::ArithmeticFact> used;
            used.reserve(needed.size());
            for (const std::size_t index : needed) {
                used.push_back(
                    k::ArithmeticFact{offered[index]->proposition, k::Box<k::ProofTerm>{offered[index]->evidence}});
            }
            return k::ProofTerm::linear_arithmetic(std::move(used), std::move(*fewer));
        }
    }
    std::vector<k::ArithmeticFact> used;
    used.reserve(offered.size());
    for (const Known* fact : offered) {
        used.push_back(k::ArithmeticFact{fact->proposition, k::Box<k::ProofTerm>{fact->evidence}});
    }
    return k::ProofTerm::linear_arithmetic(std::move(used), std::move(*certificate));
}

std::optional<k::ProofTerm> establish(Refuter& refuter, std::span<const k::Type> binders, std::span<const Known> facts,
                                      const k::Proposition& goal) {
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        auto left = establish(refuter, binders, facts, *conjunction->left);
        if (!left) {
            return std::nullopt;
        }
        auto right = establish(refuter, binders, facts, *conjunction->right);
        if (!right) {
            return std::nullopt;
        }
        return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
    }
    const auto stated = std::ranges::find_if(facts, [&](const Known& fact) { return fact.proposition == goal; });
    if (stated != facts.end()) {
        return stated->evidence;
    }
    return linear(refuter, binders, facts, goal);
}

std::optional<Known> apply(Refuter& refuter, std::span<const k::Type> binders, std::span<const Known> facts,
                           const k::Proposition& statement, k::ProofTerm proof, std::span<const k::Term> arguments) {
    k::Proposition current = statement;
    std::size_t next = 0;
    while (true) {
        if (const auto* quantified = std::get_if<k::Forall>(&current.node)) {
            if (next == arguments.size()) {
                return std::nullopt;
            }
            k::Proposition body = k::instantiate(*quantified->body, arguments[next]);
            proof = k::ProofTerm::forall_elimination(current, std::move(proof), arguments[next]);
            ++next;
            current = std::move(body);
        } else if (const auto* implication = std::get_if<k::Implies>(&current.node)) {
            // Exact previously derived facts (including integer-table rows)
            // and conjunctions are valid evidence too. Do not demand that a
            // linear solver reconstruct a lemma conclusion already in scope.
            auto premise = establish(refuter, binders, facts, *implication->premise);
            if (!premise) {
                return std::nullopt;
            }
            k::Proposition conclusion = *implication->conclusion;
            proof = k::ProofTerm::implication_elimination(current, std::move(proof), std::move(*premise));
            current = std::move(conclusion);
        } else {
            break;
        }
    }
    if (next != arguments.size()) {
        return std::nullopt;
    }
    return Known{std::move(current), std::move(proof)};
}

std::optional<Wide> product(Wide lhs, Wide rhs) {
    Wide result = 0;
    if (__builtin_mul_overflow(lhs, rhs, &result)) {
        return std::nullopt;
    }
    return result;
}

std::optional<std::pair<Wide, Wide>> corners(const Rectangle& rectangle) {
    std::vector<Wide> ends;
    for (const Wide first : {rectangle.low1, rectangle.high1}) {
        for (const Wide second : {rectangle.low2, rectangle.high2}) {
            const auto end = product(first, second);
            if (!end) {
                return std::nullopt;
            }
            ends.push_back(*end);
        }
    }
    return std::pair{std::ranges::min(ends), std::ranges::max(ends)};
}

namespace {

// The binders and premises standing where a lemma's evidence is being built,
// outermost first. Each premise is recorded with the number of binders when it
// was supposed, so it is restated here exactly as the kernel's hypothesis rule
// restates it, and its hypothesis index counts outwards from the innermost.
class Frame {
  public:
    explicit Frame(Refuter& refuter) : refuter_(refuter) {}

    void bind(const k::IntType& type) {
        binders_.push_back(k::Type{type});
    }
    void unbind() {
        binders_.pop_back();
    }
    void suppose(const k::Proposition& premise) {
        premises_.emplace_back(premise, binders_.size());
    }
    void discharge() {
        premises_.pop_back();
    }

    [[nodiscard]] k::ProofTerm hypothesis(std::size_t position) const {
        return k::ProofTerm::hypothesis(
            k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - 1 - position)});
    }

    [[nodiscard]] std::vector<Known> known() const {
        std::vector<Known> result;
        for (std::size_t position = 0; position < premises_.size(); ++position) {
            const auto& [premise, depth] = premises_[position];
            result.push_back(
                Known{k::shift(premise, static_cast<std::uint32_t>(binders_.size() - depth)), hypothesis(position)});
        }
        return result;
    }

    [[nodiscard]] std::span<const k::Type> binders() const {
        return binders_;
    }
    [[nodiscard]] Refuter& refuter() const {
        return refuter_;
    }

  private:
    Refuter& refuter_;
    std::vector<k::Type> binders_;
    std::vector<std::pair<k::Proposition, std::size_t>> premises_;
};

bool is_unsigned(const k::IntType& type) {
    return type.signedness == k::Signedness::Unsigned;
}

// The type an induction counts in: the type itself where it is unsigned, and
// for a signed type the unsigned one a bit narrower, whose values are exactly
// the signed type's values from zero up.
k::IntType counter(const k::IntType& type) {
    return is_unsigned(type) ? type : k::IntType{static_cast<std::uint16_t>(type.width - 1), k::Signedness::Unsigned};
}

// X: the count `n` as a value of `type`.
k::Term counted(const k::IntType& type, k::Term n) {
    return is_unsigned(type) ? n : converted(type, std::move(n));
}

bool within(const k::IntType& type, Wide value) {
    return value >= k::minimum_value(type) && value <= k::maximum_value(type);
}

// Every product of a value of [0, count] and one of [low, high] is a value of
// the type, which is what keeps every product the induction forms unwrapped.
bool admissible(const Monotone& lemma) {
    if (lemma.type.width < 2 || lemma.type.width > 64 || lemma.low > lemma.high || lemma.count < 0 ||
        !within(lemma.type, lemma.low) || !within(lemma.type, lemma.high) ||
        lemma.count > k::maximum_value(counter(lemma.type))) {
        return false;
    }
    if (is_unsigned(lemma.type) && lemma.low < 0) {
        return false;
    }
    const auto least = product(lemma.count, lemma.low);
    const auto greatest = product(lemma.count, lemma.high);
    return least && greatest && within(lemma.type, *least) && within(lemma.type, *greatest);
}

k::Proposition conjunction(k::Proposition left, k::Proposition right) {
    return k::Proposition::conjunction(std::move(left), std::move(right));
}

k::Proposition implication(k::Proposition premise, k::Proposition conclusion) {
    return k::Proposition::implication(std::move(premise), std::move(conclusion));
}

// X*C <= X*y && X*y <= X*z && X*z <= X*D
k::Proposition parts(const Monotone& lemma, const k::Term& x, const k::Term& y, const k::Term& z) {
    const k::IntType& type = lemma.type;
    return conjunction(at_most(type, times(type, x, literal(type, lemma.low)), times(type, x, y)),
                       conjunction(at_most(type, times(type, x, y), times(type, x, z)),
                                   at_most(type, times(type, x, z), times(type, x, literal(type, lemma.high)))));
}

k::Proposition monotone_statement(const Monotone& lemma) {
    const k::IntType& type = lemma.type;
    const k::IntType count = counter(type);
    k::Proposition inner = k::Proposition::for_all(
        k::Type{count}, implication(at_most(count, variable(0), literal(count, lemma.count)),
                                    parts(lemma, counted(type, variable(0)), variable(1), variable(2))));
    return k::Proposition::for_all(
        k::Type{type},
        k::Proposition::for_all(
            k::Type{type}, implication(at_most(type, literal(type, lemma.low), variable(0)),
                                       implication(at_most(type, variable(0), variable(1)),
                                                   implication(at_most(type, variable(1), literal(type, lemma.high)),
                                                               std::move(inner))))));
}

// Evidence for an equality, or a conjunction of them, each side of which
// normalizes to the same term.
k::ProofTerm reflexive(const k::Proposition& goal) {
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        return k::ProofTerm::conjunction_introduction(reflexive(*conjunction->left), reflexive(*conjunction->right));
    }
    return k::ProofTerm::reflexivity();
}

// The induction step's conclusion, under the binders [z, y, n] and the premises
// [C <= y, y <= z, z <= D, n < max, P(n), n + 1 <= N]. P(n) applies once n <= N
// is shown from the last two; each part at n + 1 then follows by arithmetic
// from the parts at n, because (X + 1) * t is X*t + t. For a signed type,
// X(n + 1) is first rewritten to X(n) + 1, which holds because n + 1 wraps
// nothing below the maximum and the conversion widens.
std::optional<k::ProofTerm> monotone_step(const Frame& frame, const Monotone& lemma, const k::Proposition& previous,
                                          const k::Proposition& goal) {
    const k::IntType& type = lemma.type;
    const k::IntType count = counter(type);
    const std::vector<Known> known = frame.known();
    const auto& hypothesis = std::get<k::Implies>(previous.node);
    auto counted_within = linear(frame.refuter(), frame.binders(), known, *hypothesis.premise);
    if (!counted_within) {
        return std::nullopt;
    }
    std::vector<Known> facts = known;
    split(*hypothesis.conclusion,
          k::ProofTerm::implication_elimination(previous, frame.hypothesis(4), std::move(*counted_within)), facts);
    if (is_unsigned(type)) {
        return establish(frame.refuter(), frame.binders(), facts, goal);
    }
    const k::Term next = counted(type, k::Term::primitive(k::PrimOp::AddWrap, count, {variable(0), literal(count, 1)}));
    const k::Term successor =
        k::Term::primitive(k::PrimOp::AddWrap, type, {counted(type, variable(0)), literal(type, 1)});
    const k::Proposition motive = parts(lemma, variable(0), variable(2), variable(3));
    if (!(k::instantiate(motive, next) == goal)) {
        return std::nullopt;
    }
    auto equal =
        linear(frame.refuter(), frame.binders(), known, k::Proposition::equality(k::Type{type}, next, successor));
    if (!equal) {
        return std::nullopt;
    }
    auto rewritten = establish(frame.refuter(), frame.binders(), facts, k::instantiate(motive, successor));
    if (!rewritten) {
        return std::nullopt;
    }
    return k::ProofTerm::equality_elimination(k::Type{type}, next, successor, motive, std::move(*equal),
                                              std::move(*rewritten));
}

std::optional<k::ProofTerm> monotone_proof(Refuter& refuter, const Monotone& lemma, const k::Proposition& statement) {
    const k::IntType count = counter(lemma.type);
    const auto& outer = std::get<k::Forall>(statement.node);
    const auto& middle = std::get<k::Forall>(outer.body->node);
    const auto& first = std::get<k::Implies>(middle.body->node);
    const auto& second = std::get<k::Implies>(first.conclusion->node);
    const auto& third = std::get<k::Implies>(second.conclusion->node);
    const k::Proposition& motive = *std::get<k::Forall>(third.conclusion->node).body;

    Frame frame(refuter);
    frame.bind(lemma.type);
    frame.bind(lemma.type);
    frame.suppose(*first.premise);
    frame.suppose(*second.premise);
    frame.suppose(*third.premise);

    const k::Proposition base_goal = k::induction_base(count, motive);
    const auto& base_case = std::get<k::Implies>(base_goal.node);
    k::ProofTerm base = k::ProofTerm::implication_introduction(*base_case.premise, reflexive(*base_case.conclusion));

    const k::Proposition step_goal = k::induction_step(count, motive);
    const auto& below = std::get<k::Implies>(std::get<k::Forall>(step_goal.node).body->node);
    const auto& previous = std::get<k::Implies>(below.conclusion->node);
    const auto& next = std::get<k::Implies>(previous.conclusion->node);
    frame.bind(count);
    frame.suppose(*below.premise);
    frame.suppose(*previous.premise);
    frame.suppose(*next.premise);
    auto conclusion = monotone_step(frame, lemma, *previous.premise, *next.conclusion);
    if (!conclusion) {
        return std::nullopt;
    }
    k::ProofTerm step = k::ProofTerm::forall_introduction(
        k::Type{count},
        k::ProofTerm::implication_introduction(
            *below.premise,
            k::ProofTerm::implication_introduction(
                *previous.premise, k::ProofTerm::implication_introduction(*next.premise, std::move(*conclusion)))));
    k::ProofTerm induction = k::ProofTerm::unsigned_induction(k::Type{count}, std::move(base), std::move(step));
    return k::ProofTerm::forall_introduction(
        k::Type{lemma.type},
        k::ProofTerm::forall_introduction(
            k::Type{lemma.type}, k::ProofTerm::implication_introduction(
                                     *first.premise, k::ProofTerm::implication_introduction(
                                                         *second.premise, k::ProofTerm::implication_introduction(
                                                                              *third.premise, std::move(induction))))));
}

// The premises of a statement that quantifies over `binders` values and then
// supposes premises down to its conclusion.
struct Peeled {
    std::vector<k::Proposition> premises;
    k::Proposition conclusion;
};

Peeled peel(const k::Proposition& statement, std::size_t binders) {
    const k::Proposition* current = &statement;
    for (std::size_t index = 0; index < binders; ++index) {
        current = &*std::get<k::Forall>(current->node).body;
    }
    Peeled peeled{{}, k::Proposition::falsity()};
    while (const auto* premise = std::get_if<k::Implies>(&current->node)) {
        peeled.premises.push_back(*premise->premise);
        current = &*premise->conclusion;
    }
    peeled.conclusion = *current;
    return peeled;
}

// Closes `body`, built under `frame`'s premises and binders, with their
// introductions, innermost first.
k::ProofTerm introduce(Frame& frame, const Peeled& peeled, const k::IntType& type, std::size_t binders,
                       k::ProofTerm body) {
    for (const auto& premise : peeled.premises | std::views::reverse) {
        frame.discharge();
        body = k::ProofTerm::implication_introduction(premise, std::move(body));
    }
    for (std::size_t index = 0; index < binders; ++index) {
        frame.unbind();
        body = k::ProofTerm::forall_introduction(k::Type{type}, std::move(body));
    }
    return body;
}

// The facts a monotonicity lemma, supposed as the innermost premise, gives
// about X*y and X*z for X the value `factor`, which lies in [0, count]: its
// three parts, with X spelled as `factor` itself. For a signed type the lemma
// counts in an unsigned type, so it is used at `factor` converted there, and
// the conversion back is rewritten to `factor`, which it equals because
// `factor` is within the counter's range.
std::optional<Known> monotone_at(const Frame& frame, const Monotone& lemma, const k::Proposition& statement,
                                 std::size_t position, const k::Term& factor, const k::Term& y, const k::Term& z) {
    const k::IntType& type = lemma.type;
    const k::IntType count = counter(type);
    const std::vector<Known> known = frame.known();
    const k::Term n = is_unsigned(type) ? factor : converted(count, factor);
    const k::Term arguments[] = {z, y, n};
    auto used = apply(frame.refuter(), frame.binders(), known, statement, frame.hypothesis(position), arguments);
    if (!used || is_unsigned(type)) {
        return used;
    }
    const k::Term back = counted(type, n);
    const k::Proposition motive = parts(lemma, variable(0), k::shift(y, 1), k::shift(z, 1));
    if (!(k::instantiate(motive, back) == used->proposition)) {
        return std::nullopt;
    }
    auto equal = linear(frame.refuter(), frame.binders(), known, k::Proposition::equality(k::Type{type}, factor, back));
    if (!equal) {
        return std::nullopt;
    }
    return Known{k::instantiate(motive, factor),
                 k::ProofTerm::equality_elimination(k::Type{type}, factor, back, motive, std::move(*equal),
                                                    std::move(used->evidence))};
}

k::Proposition rectangle_statement(const Rectangle& lemma, const std::pair<Wide, Wide>& ends) {
    const k::IntType& type = lemma.type;
    const k::Term u = variable(1);
    const k::Term v = variable(0);
    const auto& [least, greatest] = ends;
    const k::Term product = times(type, u, v);
    const k::Term shifted = minus(type, u, literal(type, lemma.low1));
    const k::Term reflected = minus(type, literal(type, lemma.high1), u);
    const auto mccormick = [&](const k::Term& x, k::Proposition rest) {
        return conjunction(
            at_most(type, times(type, x, literal(type, lemma.low2)), times(type, x, v)),
            conjunction(at_most(type, times(type, x, v), times(type, x, literal(type, lemma.high2))), std::move(rest)));
    };
    k::Proposition reflected_parts =
        conjunction(at_most(type, times(type, reflected, literal(type, lemma.low2)), times(type, reflected, v)),
                    at_most(type, times(type, reflected, v), times(type, reflected, literal(type, lemma.high2))));
    k::Proposition conclusion = conjunction(
        at_most(type, literal(type, least), product),
        conjunction(at_most(type, product, literal(type, greatest)), mccormick(shifted, std::move(reflected_parts))));
    return k::Proposition::for_all(
        k::Type{type},
        k::Proposition::for_all(
            k::Type{type}, implication(at_most(type, literal(type, lemma.low1), u),
                                       implication(at_most(type, u, literal(type, lemma.high1)),
                                                   implication(at_most(type, literal(type, lemma.low2), v),
                                                               implication(at_most(type, v, literal(type, lemma.high2)),
                                                                           std::move(conclusion)))))));
}

bool covers(const Rectangle& lemma) {
    if (lemma.low1 > lemma.high1 || !within(lemma.type, lemma.low1) || !within(lemma.type, lemma.high1)) {
        return false;
    }
    if (lemma.low2 > lemma.high2 || !within(lemma.type, lemma.low2) || !within(lemma.type, lemma.high2)) {
        return false;
    }
    const auto ends = corners(lemma);
    return ends && within(lemma.type, ends->first) && within(lemma.type, ends->second);
}

} // namespace

const Lemma* Lemmas::monotone(const Monotone& lemma) {
    if (const auto found = monotone_.find(lemma); found != monotone_.end()) {
        return found->second ? &*found->second : nullptr;
    }
    std::optional<Lemma> built;
    if (admissible(lemma)) {
        k::Proposition statement = monotone_statement(lemma);
        auto proof = monotone_proof(refuter_, lemma, statement);
        if (proof && k::check(refuter_.context(), statement, *proof, k::CoreLimits{})) {
            built = Lemma{std::move(statement), std::move(*proof)};
        }
    }
    const auto& stored = monotone_.emplace(lemma, std::move(built)).first->second;
    return stored ? &*stored : nullptr;
}

// The four McCormick inequalities come from the monotonicity lemma at the
// shifted factor u - a1 and the reflected b1 - u, each in [0, b1 - a1], with
// y = v and z = b2. The bounds on u*v follow from them by arithmetic.
const Lemma* Lemmas::rectangle(const Rectangle& lemma) {
    if (const auto found = rectangles_.find(lemma); found != rectangles_.end()) {
        return found->second ? &*found->second : nullptr;
    }
    std::optional<Lemma> built;
    const Monotone used{lemma.type, lemma.low2, lemma.high2, lemma.high1 - lemma.low1};
    const auto ends = covers(lemma) ? corners(lemma) : std::nullopt;
    const Lemma* monotonicity = ends ? monotone(used) : nullptr;
    if (ends && monotonicity != nullptr) {
        const k::IntType& type = lemma.type;
        k::Proposition statement = rectangle_statement(lemma, *ends);
        const Peeled peeled = peel(statement, 2);
        Frame frame(refuter_);
        frame.bind(type);
        frame.bind(type);
        for (const auto& premise : peeled.premises) {
            frame.suppose(premise);
        }
        frame.suppose(monotonicity->statement);
        std::vector<Known> facts = frame.known();
        bool complete = true;
        for (const k::Term& factor : {minus(type, variable(1), literal(type, lemma.low1)),
                                      minus(type, literal(type, lemma.high1), variable(1))}) {
            auto at = monotone_at(frame, used, monotonicity->statement, peeled.premises.size(), factor, variable(0),
                                  literal(type, lemma.high2));
            if (!at) {
                complete = false;
                break;
            }
            split(at->proposition, std::move(at->evidence), facts);
        }
        std::optional<k::ProofTerm> body;
        if (complete) {
            body = establish(refuter_, frame.binders(), facts, peeled.conclusion);
        }
        frame.discharge();
        if (body) {
            k::ProofTerm cut = k::ProofTerm::implication_elimination(
                implication(monotonicity->statement, peeled.conclusion),
                k::ProofTerm::implication_introduction(monotonicity->statement, std::move(*body)), monotonicity->proof);
            k::ProofTerm proof = introduce(frame, peeled, type, 2, std::move(cut));
            if (k::check(refuter_.context(), statement, proof, k::CoreLimits{})) {
                built = Lemma{std::move(statement), std::move(proof)};
            }
        }
    }
    const auto& stored = rectangles_.emplace(lemma, std::move(built)).first->second;
    return stored ? &*stored : nullptr;
}

// Below zero the square is that of a range of negative values, and from zero
// up of one of nonnegative values; each is a rectangle whose corners are all
// at least zero. The two cases are a decision of the machine order, so they
// cover every value.
const Lemma* Lemmas::square(const k::IntType& type, Wide low, Wide high) {
    const Rectangle key{type, low, high, low, high};
    if (const auto found = squares_.find(key); found != squares_.end()) {
        return found->second ? &*found->second : nullptr;
    }
    std::optional<Lemma> built;
    if (!is_unsigned(type) && low < 0 && high > 0 && covers(key)) {
        const Lemma* negative = rectangle(Rectangle{type, low, -1, low, -1});
        const Lemma* nonnegative = rectangle(Rectangle{type, 0, high, 0, high});
        if (negative != nullptr && nonnegative != nullptr) {
            const k::Term u = variable(0);
            const k::Term product = times(type, u, u);
            k::Proposition statement = k::Proposition::for_all(
                k::Type{type},
                implication(
                    at_most(type, literal(type, low), u),
                    implication(at_most(type, u, literal(type, high)),
                                conjunction(at_most(type, literal(type, 0), product),
                                            at_most(type, product, literal(type, std::max(low * low, high * high)))))));
            const Peeled peeled = peel(statement, 1);
            Frame frame(refuter_);
            frame.bind(type);
            for (const auto& premise : peeled.premises) {
                frame.suppose(premise);
            }
            const k::Term sign = k::Term::primitive(k::PrimOp::Less, type, {u, literal(type, 0)});
            const auto branch = [&](bool taken, const Lemma& range) -> std::optional<k::ProofTerm> {
                const k::Proposition decided = k::predicate(sign, taken);
                frame.suppose(decided);
                std::vector<Known> facts = frame.known();
                const k::Term arguments[] = {u, u};
                auto at = apply(refuter_, frame.binders(), facts, range.statement, range.proof, arguments);
                std::optional<k::ProofTerm> body;
                if (at) {
                    split(at->proposition, std::move(at->evidence), facts);
                    body = establish(refuter_, frame.binders(), facts, peeled.conclusion);
                }
                frame.discharge();
                if (!body) {
                    return std::nullopt;
                }
                return k::ProofTerm::implication_introduction(decided, std::move(*body));
            };
            auto below = branch(true, *negative);
            auto above = below ? branch(false, *nonnegative) : std::nullopt;
            if (below && above) {
                k::ProofTerm cases = k::ProofTerm::conditional_elimination(
                    k::Type{k::kBoolean}, sign, literal(k::kBoolean, 1), literal(k::kBoolean, 0),
                    k::shift(peeled.conclusion, 1), std::move(*below), std::move(*above));
                k::ProofTerm proof = introduce(frame, peeled, type, 1, std::move(cases));
                if (k::check(refuter_.context(), statement, proof, k::CoreLimits{})) {
                    built = Lemma{std::move(statement), std::move(proof)};
                }
            }
        }
    }
    const auto& stored = squares_.emplace(key, std::move(built)).first->second;
    return stored ? &*stored : nullptr;
}

// The monotonicity lemma at X = f, y = g and z = h, whose second part is the
// conclusion. `lemma.count` bounds f and [low, high] holds g and h.
const Lemma* Lemmas::ordered(const Monotone& lemma) {
    if (const auto found = ordered_.find(lemma); found != ordered_.end()) {
        return found->second ? &*found->second : nullptr;
    }
    std::optional<Lemma> built;
    const Lemma* monotonicity = monotone(lemma);
    if (monotonicity != nullptr) {
        const k::IntType& type = lemma.type;
        const k::Term f = variable(2);
        const k::Term g = variable(1);
        const k::Term h = variable(0);
        k::Proposition statement = k::Proposition::for_all(
            k::Type{type},
            k::Proposition::for_all(
                k::Type{type},
                k::Proposition::for_all(
                    k::Type{type},
                    implication(
                        at_most(type, literal(type, 0), f),
                        implication(at_most(type, f, literal(type, lemma.count)),
                                    implication(at_most(type, literal(type, lemma.low), g),
                                                implication(at_most(type, g, h),
                                                            implication(at_most(type, h, literal(type, lemma.high)),
                                                                        at_most(type, times(type, f, g),
                                                                                times(type, f, h))))))))));
        const Peeled peeled = peel(statement, 3);
        Frame frame(refuter_);
        frame.bind(type);
        frame.bind(type);
        frame.bind(type);
        for (const auto& premise : peeled.premises) {
            frame.suppose(premise);
        }
        frame.suppose(monotonicity->statement);
        std::vector<Known> facts = frame.known();
        auto at = monotone_at(frame, lemma, monotonicity->statement, peeled.premises.size(), f, g, h);
        std::optional<k::ProofTerm> body;
        if (at) {
            split(at->proposition, std::move(at->evidence), facts);
            body = establish(refuter_, frame.binders(), facts, peeled.conclusion);
        }
        frame.discharge();
        if (body) {
            k::ProofTerm cut = k::ProofTerm::implication_elimination(
                implication(monotonicity->statement, peeled.conclusion),
                k::ProofTerm::implication_introduction(monotonicity->statement, std::move(*body)), monotonicity->proof);
            k::ProofTerm proof = introduce(frame, peeled, type, 3, std::move(cut));
            if (k::check(refuter_.context(), statement, proof, k::CoreLimits{})) {
                built = Lemma{std::move(statement), std::move(proof)};
            }
        }
    }
    const auto& stored = ordered_.emplace(lemma, std::move(built)).first->second;
    return stored ? &*stored : nullptr;
}

} // namespace cppl::automation::detail
