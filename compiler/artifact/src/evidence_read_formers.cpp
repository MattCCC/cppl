#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_names.hpp"
#include "evidence_reader.hpp"

#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {

using kernel::Box;
using kernel::ProofTerm;

// Types.

std::optional<kernel::Type> Reader::type() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    if (*tag == "int") {
        const std::optional<kernel::IntType> machine = integer_type();
        return machine ? ended(kernel::Type{*machine}) : std::nullopt;
    }
    if (*tag == "value") {
        return value_type();
    }
    if (*tag == "indexed") {
        return indexed_type();
    }
    if (*tag == "float") {
        const std::optional<kernel::FloatFormat> format = float_format();
        return format ? ended(kernel::Type::floating(*format)) : std::nullopt;
    }
    fail("unknown type former '" + std::string(*tag) + "'");
    return std::nullopt;
}

std::optional<kernel::Type> Reader::value_type() {
    kernel::ValueType value;
    std::optional<std::string> identity = text();
    if (!identity) {
        return std::nullopt;
    }
    value.identity = std::move(*identity);
    if (!rest(value.projections, [this] { return type(); })) {
        return std::nullopt;
    }
    return kernel::Type{std::move(value)};
}

std::optional<kernel::Type> Reader::indexed_type() {
    kernel::IndexedType indexed;
    const std::optional<kernel::Wide> extent = integer();
    if (!extent) {
        return std::nullopt;
    }
    indexed.extent = *extent;
    if (!rest(indexed.element, [this] { return type(); })) {
        return std::nullopt;
    }
    return kernel::Type{std::move(indexed)};
}

// Terms.

bool Reader::arguments(std::vector<kernel::Term>& terms) {
    return rest(terms, [this] { return term(); });
}

std::optional<kernel::Term> Reader::term() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    if (*tag == "var") {
        const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
        return index ? ended(kernel::Term{kernel::Var{kernel::VarIndex{*index}}}) : std::nullopt;
    }
    if (*tag == "lit") {
        const std::optional<kernel::IntType> machine = integer_type();
        const std::optional<kernel::Wide> value = machine ? integer() : std::nullopt;
        return value ? ended(kernel::Term{kernel::Literal{*machine, *value}}) : std::nullopt;
    }
    if (*tag == "call") {
        return call_term();
    }
    if (*tag == "prim") {
        return primitive_term();
    }
    if (*tag == "proj") {
        return projection_term();
    }
    if (*tag == "elem") {
        return element_term();
    }
    if (*tag == "flit") {
        const std::optional<kernel::FloatFormat> format = float_format();
        const std::optional<std::uint64_t> bits = format ? bounded<std::uint64_t>() : std::nullopt;
        return bits ? ended(kernel::Term::float_literal(*format, *bits)) : std::nullopt;
    }
    if (*tag == "fprim") {
        return float_primitive_term();
    }
    fail("unknown term former '" + std::string(*tag) + "'");
    return std::nullopt;
}

std::optional<kernel::FloatFormat> Reader::float_format() {
    const std::optional<std::string_view> name = symbol();
    if (!name) {
        return std::nullopt;
    }
    const std::optional<kernel::FloatFormat> format = float_format_named(*name);
    if (!format) {
        fail("unknown float format '" + std::string(*name) + "'");
    }
    return format;
}

std::optional<kernel::Term> Reader::float_primitive_term() {
    const std::optional<std::string_view> name = symbol();
    if (!name) {
        return std::nullopt;
    }
    const std::optional<kernel::FloatOp> op = float_primitive_named(*name);
    if (!op) {
        fail("unknown float primitive '" + std::string(*name) + "'");
        return std::nullopt;
    }
    std::optional<kernel::Type> annotation = type();
    if (!annotation) {
        return std::nullopt;
    }
    kernel::FloatPrim primitive{*op, std::move(*annotation), {}};
    if (!arguments(primitive.arguments)) {
        return std::nullopt;
    }
    return kernel::Term{std::move(primitive)};
}

std::optional<kernel::Term> Reader::call_term() {
    kernel::Call call;
    const std::optional<std::uint32_t> callee = bounded<std::uint32_t>();
    if (!callee) {
        return std::nullopt;
    }
    call.callee = kernel::DefId{*callee};
    if (!arguments(call.arguments)) {
        return std::nullopt;
    }
    return kernel::Term{std::move(call)};
}

std::optional<kernel::Term> Reader::primitive_term() {
    const std::optional<std::string_view> name = symbol();
    if (!name) {
        return std::nullopt;
    }
    const std::optional<kernel::PrimOp> op = primitive_named(*name);
    if (!op) {
        fail("unknown primitive '" + std::string(*name) + "'");
        return std::nullopt;
    }
    const std::optional<kernel::IntType> machine = integer_type();
    if (!machine) {
        return std::nullopt;
    }
    kernel::Prim primitive{*op, *machine, {}};
    if (!arguments(primitive.arguments)) {
        return std::nullopt;
    }
    return kernel::Term{std::move(primitive)};
}

std::optional<kernel::Term> Reader::projection_term() {
    std::optional<kernel::Type> domain = type();
    const std::optional<std::uint32_t> index = domain ? bounded<std::uint32_t>() : std::nullopt;
    if (!index) {
        return std::nullopt;
    }
    kernel::Projection projection{std::move(*domain), *index, {}};
    if (!arguments(projection.arguments)) {
        return std::nullopt;
    }
    return kernel::Term{std::move(projection)};
}

std::optional<kernel::Term> Reader::element_term() {
    std::optional<kernel::Type> domain = type();
    if (!domain) {
        return std::nullopt;
    }
    kernel::Element element{std::move(*domain), {}};
    if (!arguments(element.arguments)) {
        return std::nullopt;
    }
    return kernel::Term{std::move(element)};
}

// Propositions.

std::optional<kernel::Proposition> Reader::proposition() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    if (*tag == "eq") {
        return equality();
    }
    if (*tag == "forall" || *tag == "exists") {
        return quantified(*tag == "forall");
    }
    if (*tag == "implies" || *tag == "and" || *tag == "or") {
        return connective(*tag);
    }
    if (*tag == "false") {
        return ended(kernel::Proposition{kernel::Falsity{}});
    }
    fail("unknown proposition former '" + std::string(*tag) + "'");
    return std::nullopt;
}

std::optional<kernel::Proposition> Reader::equality() {
    std::optional<kernel::Type> domain = type();
    std::optional<kernel::Term> lhs = domain ? term() : std::nullopt;
    std::optional<kernel::Term> rhs = lhs ? term() : std::nullopt;
    if (!rhs) {
        return std::nullopt;
    }
    return ended(kernel::Proposition{kernel::Eq{std::move(*domain), std::move(*lhs), std::move(*rhs)}});
}

std::optional<kernel::Proposition> Reader::quantified(bool universal) {
    std::optional<kernel::Type> binder = type();
    std::optional<kernel::Proposition> body = binder ? proposition() : std::nullopt;
    if (!body) {
        return std::nullopt;
    }
    if (universal) {
        return ended(kernel::Proposition{kernel::Forall{std::move(*binder), Box(std::move(*body))}});
    }
    return ended(kernel::Proposition{kernel::Exists{std::move(*binder), Box(std::move(*body))}});
}

std::optional<kernel::Proposition> Reader::connective(std::string_view former) {
    std::optional<kernel::Proposition> left = proposition();
    std::optional<kernel::Proposition> right = left ? proposition() : std::nullopt;
    if (!right) {
        return std::nullopt;
    }
    Box<kernel::Proposition> first(std::move(*left));
    Box<kernel::Proposition> second(std::move(*right));
    if (former == "implies") {
        return ended(kernel::Proposition{kernel::Implies{std::move(first), std::move(second)}});
    }
    if (former == "and") {
        return ended(kernel::Proposition{kernel::And{std::move(first), std::move(second)}});
    }
    return ended(kernel::Proposition{kernel::Or{std::move(first), std::move(second)}});
}

// Certificates.

std::optional<std::pair<std::uint32_t, kernel::Wide>> Reader::pair() {
    if (!open("by")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
    const std::optional<kernel::Wide> value = index ? integer() : std::nullopt;
    return value ? ended(std::pair{*index, *value}) : std::nullopt;
}

std::optional<kernel::ArithmeticCertificate> Reader::certificate() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    if (*tag == "farkas") {
        return farkas_sum();
    }
    if (*tag == "split") {
        return integer_split();
    }
    if (*tag == "cases") {
        return disjunction_cases();
    }
    fail("unknown certificate former '" + std::string(*tag) + "'");
    return std::nullopt;
}

std::optional<kernel::ArithmeticCertificate> Reader::farkas_sum() {
    kernel::FarkasSum sum;
    if (!rest(sum.multipliers, [this] { return pair(); })) {
        return std::nullopt;
    }
    return kernel::ArithmeticCertificate{std::move(sum)};
}

std::optional<kernel::ArithmeticCertificate> Reader::integer_split() {
    const std::optional<std::int64_t> constant = bounded<std::int64_t>();
    std::optional<kernel::ArithmeticCertificate> at_most_zero = constant ? certificate() : std::nullopt;
    std::optional<kernel::ArithmeticCertificate> at_least_one = at_most_zero ? certificate() : std::nullopt;
    if (!at_least_one) {
        return std::nullopt;
    }
    kernel::IntegerSplit split{{}, *constant, Box(std::move(*at_most_zero)), Box(std::move(*at_least_one))};
    std::vector<std::pair<std::uint32_t, kernel::Wide>> terms;
    if (!rest(terms, [this] { return pair(); })) {
        return std::nullopt;
    }
    for (const auto& [index, coefficient] : terms) {
        if (coefficient < std::numeric_limits<std::int64_t>::min() ||
            coefficient > std::numeric_limits<std::int64_t>::max()) {
            fail("a coefficient is outside the range of a 64-bit integer");
            return std::nullopt;
        }
        split.terms.emplace_back(index, static_cast<std::int64_t>(coefficient));
    }
    return kernel::ArithmeticCertificate{std::move(split)};
}

std::optional<kernel::ArithmeticCertificate> Reader::disjunction_cases() {
    const std::optional<std::uint32_t> disjunction = bounded<std::uint32_t>();
    std::optional<kernel::ArithmeticCertificate> first = disjunction ? certificate() : std::nullopt;
    std::optional<kernel::ArithmeticCertificate> second = first ? certificate() : std::nullopt;
    if (!second) {
        return std::nullopt;
    }
    return ended(kernel::ArithmeticCertificate{
        kernel::DisjunctionCases{*disjunction, Box(std::move(*first)), Box(std::move(*second))}});
}

// Proofs.

std::optional<ProofTerm> Reader::proof() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    const std::string_view former = *tag;
    if (former == "refl") {
        return ended(ProofTerm{kernel::Reflexivity{}});
    }
    if (former == "forall_intro") {
        return forall_introduction();
    }
    if (former == "forall_elim") {
        return forall_elimination();
    }
    if (former == "hyp") {
        return hypothesis();
    }
    if (former == "implies_intro") {
        return implication_introduction();
    }
    if (former == "implies_elim") {
        return implication_elimination();
    }
    if (former == "eq_elim") {
        return equality_elimination();
    }
    if (former == "cond_elim") {
        return conditional_elimination();
    }
    if (former == "linear") {
        return linear_arithmetic();
    }
    if (former == "and_intro") {
        return conjunction_introduction();
    }
    if (former == "and_elim") {
        return conjunction_elimination();
    }
    if (former == "or_intro") {
        return disjunction_introduction();
    }
    if (former == "or_elim") {
        return disjunction_elimination();
    }
    if (former == "false_elim") {
        return falsity_elimination();
    }
    if (former == "induction") {
        return unsigned_induction();
    }
    if (former == "exists_intro") {
        return existential_introduction();
    }
    if (former == "exists_elim") {
        return existential_elimination();
    }
    if (former == "float_fact") {
        return float_fact();
    }
    if (former == "int_fact") {
        return int_fact();
    }
    fail("unknown proof former '" + std::string(former) + "'");
    return std::nullopt;
}

// `(float_fact ROW TYPE...)`: the row of the float lemma table and its types.
std::optional<ProofTerm> Reader::float_fact() {
    const std::optional<std::uint32_t> row = bounded<std::uint32_t>();
    if (!row) {
        return std::nullopt;
    }
    kernel::FloatFact fact{*row, {}};
    if (!rest(fact.types, [this] { return type(); })) {
        return std::nullopt;
    }
    return ProofTerm{std::move(fact)};
}

// `(int_fact ROW TYPE...)`: the row of the integer lemma table and its types.
std::optional<ProofTerm> Reader::int_fact() {
    const std::optional<std::uint32_t> row = bounded<std::uint32_t>();
    if (!row) {
        return std::nullopt;
    }
    kernel::IntFact fact{*row, {}};
    if (!rest(fact.types, [this] { return type(); })) {
        return std::nullopt;
    }
    return ProofTerm{std::move(fact)};
}

std::optional<ProofTerm> Reader::forall_introduction() {
    std::optional<kernel::Type> binder = type();
    std::optional<ProofTerm> body = binder ? proof() : std::nullopt;
    if (!body) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ForallIntroduction{std::move(*binder), Box(std::move(*body))}});
}

std::optional<ProofTerm> Reader::forall_elimination() {
    std::optional<kernel::Proposition> quantified = proposition();
    std::optional<ProofTerm> evidence = quantified ? proof() : std::nullopt;
    std::optional<kernel::Term> argument = evidence ? term() : std::nullopt;
    if (!argument) {
        return std::nullopt;
    }
    return ended(ProofTerm{
        kernel::ForallElimination{Box(std::move(*quantified)), Box(std::move(*evidence)), std::move(*argument)}});
}

std::optional<ProofTerm> Reader::hypothesis() {
    const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
    return index ? ended(ProofTerm{kernel::Hypothesis{kernel::HypothesisIndex{*index}}}) : std::nullopt;
}

std::optional<ProofTerm> Reader::implication_introduction() {
    std::optional<kernel::Proposition> premise = proposition();
    std::optional<ProofTerm> body = premise ? proof() : std::nullopt;
    if (!body) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ImplicationIntroduction{Box(std::move(*premise)), Box(std::move(*body))}});
}

std::optional<ProofTerm> Reader::implication_elimination() {
    std::optional<kernel::Proposition> implication = proposition();
    std::optional<ProofTerm> evidence = implication ? proof() : std::nullopt;
    std::optional<ProofTerm> premise = evidence ? proof() : std::nullopt;
    if (!premise) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ImplicationElimination{Box(std::move(*implication)), Box(std::move(*evidence)),
                                                          Box(std::move(*premise))}});
}

std::optional<ProofTerm> Reader::equality_elimination() {
    std::optional<kernel::Type> domain = type();
    std::optional<kernel::Term> lhs = domain ? term() : std::nullopt;
    std::optional<kernel::Term> rhs = lhs ? term() : std::nullopt;
    std::optional<kernel::Proposition> motive = rhs ? proposition() : std::nullopt;
    std::optional<ProofTerm> equality = motive ? proof() : std::nullopt;
    std::optional<ProofTerm> evidence = equality ? proof() : std::nullopt;
    if (!evidence) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::EqualityElimination{std::move(*domain), std::move(*lhs), std::move(*rhs),
                                                       Box(std::move(*motive)), Box(std::move(*equality)),
                                                       Box(std::move(*evidence))}});
}

std::optional<ProofTerm> Reader::conditional_elimination() {
    std::optional<kernel::Type> domain = type();
    std::optional<kernel::Term> condition = domain ? term() : std::nullopt;
    std::optional<kernel::Term> when_true = condition ? term() : std::nullopt;
    std::optional<kernel::Term> when_false = when_true ? term() : std::nullopt;
    std::optional<kernel::Proposition> motive = when_false ? proposition() : std::nullopt;
    std::optional<ProofTerm> true_case = motive ? proof() : std::nullopt;
    std::optional<ProofTerm> false_case = true_case ? proof() : std::nullopt;
    if (!false_case) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ConditionalElimination{
        std::move(*domain), std::move(*condition), std::move(*when_true), std::move(*when_false),
        Box(std::move(*motive)), Box(std::move(*true_case)), Box(std::move(*false_case))}});
}

std::optional<ProofTerm> Reader::linear_arithmetic() {
    std::optional<kernel::ArithmeticCertificate> refutation = certificate();
    if (!refutation) {
        return std::nullopt;
    }
    kernel::LinearArithmetic arithmetic{{}, std::move(*refutation)};
    if (!rest(arithmetic.facts, [this] { return fact(); })) {
        return std::nullopt;
    }
    return ProofTerm{std::move(arithmetic)};
}

std::optional<kernel::ArithmeticFact> Reader::fact() {
    if (!open("fact")) {
        return std::nullopt;
    }
    std::optional<kernel::Proposition> stated = proposition();
    std::optional<ProofTerm> evidence = stated ? proof() : std::nullopt;
    if (!evidence) {
        return std::nullopt;
    }
    return ended(kernel::ArithmeticFact{std::move(*stated), Box(std::move(*evidence))});
}

std::optional<ProofTerm> Reader::conjunction_introduction() {
    std::optional<ProofTerm> left = proof();
    std::optional<ProofTerm> right = left ? proof() : std::nullopt;
    if (!right) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ConjunctionIntroduction{Box(std::move(*left)), Box(std::move(*right))}});
}

std::optional<ProofTerm> Reader::conjunction_elimination() {
    std::optional<kernel::Proposition> conjunction = proposition();
    std::optional<ProofTerm> evidence = conjunction ? proof() : std::nullopt;
    const std::optional<bool> right = evidence ? side() : std::nullopt;
    if (!right) {
        return std::nullopt;
    }
    return ended(
        ProofTerm{kernel::ConjunctionElimination{Box(std::move(*conjunction)), Box(std::move(*evidence)), *right}});
}

std::optional<ProofTerm> Reader::disjunction_introduction() {
    std::optional<ProofTerm> evidence = proof();
    const std::optional<bool> right = evidence ? side() : std::nullopt;
    if (!right) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::DisjunctionIntroduction{Box(std::move(*evidence)), *right}});
}

std::optional<ProofTerm> Reader::disjunction_elimination() {
    std::optional<kernel::Proposition> disjunction = proposition();
    std::optional<ProofTerm> evidence = disjunction ? proof() : std::nullopt;
    std::optional<ProofTerm> left_case = evidence ? proof() : std::nullopt;
    std::optional<ProofTerm> right_case = left_case ? proof() : std::nullopt;
    if (!right_case) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::DisjunctionElimination{Box(std::move(*disjunction)), Box(std::move(*evidence)),
                                                          Box(std::move(*left_case)), Box(std::move(*right_case))}});
}

std::optional<ProofTerm> Reader::falsity_elimination() {
    std::optional<ProofTerm> evidence = proof();
    return evidence ? ended(ProofTerm{kernel::FalsityElimination{Box(std::move(*evidence))}}) : std::nullopt;
}

std::optional<ProofTerm> Reader::unsigned_induction() {
    std::optional<kernel::Type> binder = type();
    std::optional<ProofTerm> base = binder ? proof() : std::nullopt;
    std::optional<ProofTerm> step = base ? proof() : std::nullopt;
    if (!step) {
        return std::nullopt;
    }
    return ended(
        ProofTerm{kernel::UnsignedInduction{std::move(*binder), Box(std::move(*base)), Box(std::move(*step))}});
}

std::optional<ProofTerm> Reader::existential_introduction() {
    std::optional<kernel::Type> binder = type();
    std::optional<kernel::Term> witness = binder ? term() : std::nullopt;
    std::optional<kernel::Proposition> body = witness ? proposition() : std::nullopt;
    std::optional<ProofTerm> evidence = body ? proof() : std::nullopt;
    if (!evidence) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ExistentialIntroduction{std::move(*binder), std::move(*witness),
                                                           Box(std::move(*body)), Box(std::move(*evidence))}});
}

std::optional<ProofTerm> Reader::existential_elimination() {
    std::optional<kernel::Proposition> existential = proposition();
    std::optional<ProofTerm> evidence = existential ? proof() : std::nullopt;
    std::optional<ProofTerm> consequence = evidence ? proof() : std::nullopt;
    if (!consequence) {
        return std::nullopt;
    }
    return ended(ProofTerm{kernel::ExistentialElimination{Box(std::move(*existential)), Box(std::move(*evidence)),
                                                          Box(std::move(*consequence))}});
}

} // namespace cppl::artifact::detail
