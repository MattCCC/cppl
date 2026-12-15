#include "witnesses.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

bool mentions(const k::Term& term, std::uint32_t index, unsigned depth = 0) {
    // Conservatively dependent at the limit: never drop a binder unless its
    // absence has been established throughout the complete term.
    if (depth >= 64)
        return true;
    if (const auto* variable = std::get_if<k::Var>(&term.node))
        return variable->index.value == index;
    return std::visit(
        [index, depth](const auto& node) {
            if constexpr (requires { node.arguments; })
                return std::ranges::any_of(node.arguments, [index, depth](const k::Term& argument) {
                    return mentions(argument, index, depth + 1);
                });
            return false;
        },
        term.node);
}

void subterms(const k::Term& term, std::vector<k::Term>& found, unsigned depth = 0) {
    if (depth >= 64 || found.size() >= 512)
        return;
    found.push_back(term);
    std::visit(
        [&found, depth](const auto& node) {
            if constexpr (requires { node.arguments; })
                for (const k::Term& argument : node.arguments) {
                    if (found.size() >= 512)
                        break;
                    subterms(argument, found, depth + 1);
                }
        },
        term.node);
}

// Include terms beneath a quantifier only when independent of the bound
// value. Remove exactly that binder by capture-avoiding substitution. This
// exposes outer values from collection membership and nested specifications.
void stated_terms(const k::Proposition& proposition, std::vector<k::Term>& found, unsigned depth = 0) {
    if (depth >= 24 || found.size() >= 512)
        return;
    if (const auto* universal = std::get_if<k::Forall>(&proposition.node)) {
        std::vector<k::Term> inner;
        stated_terms(*universal->body, inner, depth + 1);
        for (const auto& term : inner) {
            if (found.size() >= 512)
                break;
            if (!mentions(term, 0))
                found.push_back(k::instantiate(term, k::Term::variable(k::VarIndex{0})));
        }
    } else if (const auto* existential = std::get_if<k::Exists>(&proposition.node)) {
        std::vector<k::Term> inner;
        stated_terms(*existential->body, inner, depth + 1);
        for (const auto& term : inner) {
            if (found.size() >= 512)
                break;
            if (!mentions(term, 0))
                found.push_back(k::instantiate(term, k::Term::variable(k::VarIndex{0})));
        }
    } else if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        subterms(equality->lhs, found);
        subterms(equality->rhs, found);
    } else if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        stated_terms(*implication->premise, found, depth + 1);
        stated_terms(*implication->conclusion, found, depth + 1);
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        stated_terms(*conjunction->left, found, depth + 1);
        stated_terms(*conjunction->right, found, depth + 1);
    } else if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        stated_terms(*disjunction->left, found, depth + 1);
        stated_terms(*disjunction->right, found, depth + 1);
    }
}

// An odd residue has a multiplicative inverse modulo every power of two.
// Newton iteration doubles the number of correct low bits each time. Use
// unsigned 64-bit arithmetic throughout: overflow here is intentional and
// independent of the C++ type of the original expression. This is only a
// candidate generator; no inverse identity is added to the trusted kernel.
std::optional<k::Term> odd_inverse(const k::IntType& type, const k::Term& coefficient) {
    const auto* literal = std::get_if<k::Literal>(&coefficient.node);
    if (!literal || literal->type != type || !k::is_machine(type) || !k::is_representable(type, literal->value))
        return std::nullopt;
    const auto a = static_cast<std::uint64_t>(literal->value);
    if ((a & 1u) == 0)
        return std::nullopt;
    std::uint64_t inverse = 1;
    for (unsigned bits = 1; bits < 64; bits *= 2)
        inverse *= std::uint64_t{2} - a * inverse;
    const auto value = k::wrap_into(type, static_cast<k::Wide>(inverse));
    if (!k::is_representable(type, value))
        return std::nullopt;
    return k::Term::literal(type, value);
}

// Reduce a*x=t mod 2^w by the common power of two in a. Work in the
// unsigned residue domain, never signed truncating division. When t is not
// divisible by that power, the candidate simply fails the checked goal.
// This also gives useful representatives of the other residue classes of x.
std::vector<k::Term> even_residue_candidates(const k::IntType& type, const k::Term& coefficient,
                                             const k::Term& target) {
    const auto* literal = std::get_if<k::Literal>(&coefficient.node);
    if (!literal || literal->type != type || !k::is_machine(type) || !k::is_representable(type, literal->value))
        return {};
    const auto modulus_mask = type.width == 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << type.width) - 1;
    const auto residue = static_cast<std::uint64_t>(literal->value) & modulus_mask;
    if (residue == 0 || (residue & 1u) != 0)
        return {};
    unsigned zeros = 0;
    for (auto odd = residue; (odd & 1u) == 0; odd >>= 1)
        ++zeros;
    if (zeros == 0 || zeros >= type.width)
        return {};
    const k::IntType unsigned_type{type.width, k::Signedness::Unsigned};
    const auto odd = k::Term::literal(unsigned_type, static_cast<k::Wide>(residue >> zeros));
    const auto inverse = odd_inverse(unsigned_type, odd);
    if (!inverse)
        return {};
    const auto divisor = k::Term::literal(unsigned_type, k::Wide{1} << zeros);
    const auto representative =
        type == unsigned_type ? target : k::Term::primitive(k::PrimOp::Convert, unsigned_type, {target});
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, unsigned_type, {representative, divisor});
    const auto product = k::Term::primitive(k::PrimOp::MulWrap, unsigned_type, {quotient, *inverse});
    const auto period = k::Term::literal(unsigned_type, k::Wide{1} << (type.width - zeros));
    const auto least = k::Term::primitive(k::PrimOp::Remainder, unsigned_type, {product, period});
    const auto last_offset =
        k::Term::primitive(k::PrimOp::SubWrap, unsigned_type, {k::Term::literal(unsigned_type, 0), period});
    const auto last = k::Term::primitive(k::PrimOp::AddWrap, unsigned_type, {least, last_offset});
    const auto next = k::Term::primitive(k::PrimOp::AddWrap, unsigned_type, {least, period});
    std::vector<k::Term> candidates;
    for (const auto* value : {&least, &next, &last})
        candidates.push_back(type == unsigned_type ? *value : k::Term::primitive(k::PrimOp::Convert, type, {*value}));
    return candidates;
}

// Invert a chain of additions/subtractions or propose a quotient for a
// multiplication. The outer caller checks every candidate against the entire
// instantiated existential, so neither division nor modular cancellation is
// assumed. A bound on traversal limits the size of generated candidates.
void isolate_impl(const k::Term& expression, const k::Term& target, std::vector<k::Term>& found, std::size_t& fuel,
                  unsigned depth) {
    if (depth >= 12 || fuel == 0 || found.size() >= 96 || mentions(target, 0))
        return;
    --fuel;
    if (expression == k::Term::variable(k::VarIndex{0})) {
        found.push_back(target);
        return;
    }
    const auto* op = std::get_if<k::Prim>(&expression.node);
    if (!op)
        return;
    if (op->op == k::PrimOp::Select && op->arguments.size() == 3) {
        // Only a candidate for the selected branch. The original equality
        // (including its condition) is checked before any proof is emitted.
        isolate_impl(op->arguments[1], target, found, fuel, depth + 1);
        isolate_impl(op->arguments[2], target, found, fuel, depth + 1);
        return;
    }
    if (op->arguments.size() != 2)
        return;
    const bool left = mentions(op->arguments[0], 0);
    const bool right = mentions(op->arguments[1], 0);
    if (left == right)
        return;
    const auto& sub = op->arguments[left ? 0 : 1];
    const auto& fixed = op->arguments[left ? 1 : 0];
    const auto binary = [&](k::PrimOp operation, const k::Term& a, const k::Term& b) {
        return k::Term::primitive(operation, op->type, {a, b});
    };
    switch (op->op) {
        case k::PrimOp::AddWrap:
            isolate_impl(sub, binary(k::PrimOp::SubWrap, target, fixed), found, fuel, depth + 1);
            break;
        case k::PrimOp::SubWrap:
            isolate_impl(sub,
                         left ? binary(k::PrimOp::AddWrap, target, fixed) : binary(k::PrimOp::SubWrap, fixed, target),
                         found, fuel, depth + 1);
            break;
        case k::PrimOp::MulWrap:
            // Prefer a ring inverse for odd machine coefficients. The
            // quotient remains a useful candidate for exact arithmetic and
            // even coefficients. Each candidate is replayed on the full goal.
            if (const auto inverse = odd_inverse(op->type, fixed))
                isolate_impl(sub, binary(k::PrimOp::MulWrap, target, *inverse), found, fuel, depth + 1);
            for (const auto& candidate : even_residue_candidates(op->type, fixed, target))
                isolate_impl(sub, candidate, found, fuel, depth + 1);
            isolate_impl(sub, binary(k::PrimOp::Quotient, target, fixed), found, fuel, depth + 1);
            break;
        case k::PrimOp::Quotient:
            // x/d=q: try q*d; n/x=q: try n/q. These do not assert
            // invertibility, especially for q=0 or modular overflow.
            isolate_impl(sub,
                         left ? binary(k::PrimOp::MulWrap, target, fixed) : binary(k::PrimOp::Quotient, fixed, target),
                         found, fuel, depth + 1);
            if (left && k::is_representable(op->type, 1)) {
                // Truncation permits several dividends for one quotient.
                // Explore both signed endpoint forms; a candidate outside
                // the actual interval is rejected by proof construction.
                const auto one = k::Term::literal(op->type, 1);
                const auto centre = binary(k::PrimOp::MulWrap, target, fixed);
                const auto tail = binary(k::PrimOp::SubWrap, fixed, one);
                const auto negative_tail = binary(k::PrimOp::AddWrap, fixed, one);
                isolate_impl(sub, binary(k::PrimOp::AddWrap, centre, tail), found, fuel, depth + 1);
                isolate_impl(sub, binary(k::PrimOp::SubWrap, centre, tail), found, fuel, depth + 1);
                if (op->type.signedness == k::Signedness::Signed) {
                    isolate_impl(sub, binary(k::PrimOp::AddWrap, centre, negative_tail), found, fuel, depth + 1);
                    isolate_impl(sub, binary(k::PrimOp::SubWrap, centre, negative_tail), found, fuel, depth + 1);
                }
            }
            break;
        case k::PrimOp::Remainder:
            // x%d=r: try r and d+r. A zero divisor, negative remainder,
            // signed overflow or modular wrap is checked in the full goal.
            if (left) {
                isolate_impl(sub, target, found, fuel, depth + 1);
                isolate_impl(sub, binary(k::PrimOp::AddWrap, fixed, target), found, fuel, depth + 1);
                isolate_impl(sub, binary(k::PrimOp::SubWrap, target, fixed), found, fuel, depth + 1);
            } else {
                isolate_impl(sub, binary(k::PrimOp::SubWrap, fixed, target), found, fuel, depth + 1);
            }
            break;
        default:
            break;
    }
}

void isolate(const k::Term& expression, const k::Term& target, std::vector<k::Term>& found) {
    std::size_t fuel = 192;
    isolate_impl(expression, target, found, fuel, 0);
}

// A conversion is a total core residue operation. Try a preimage in the
// existential's actual type, not the conversion's result type. For narrowing
// to w bits, adding or subtracting 2^w yields other residue classes. Every
// proposed witness still has to establish the original proposition.
void conversion_witnesses(const k::Proposition& proposition, const k::IntType& source, std::vector<k::Term>& found,
                          std::size_t& fuel, unsigned depth = 0) {
    if (depth >= 24 || fuel == 0 || found.size() >= 160)
        return;
    --fuel;
    if (const auto* both = std::get_if<k::And>(&proposition.node)) {
        conversion_witnesses(*both->left, source, found, fuel, depth + 1);
        conversion_witnesses(*both->right, source, found, fuel, depth + 1);
    } else if (const auto* either = std::get_if<k::Or>(&proposition.node)) {
        conversion_witnesses(*either->left, source, found, fuel, depth + 1);
        conversion_witnesses(*either->right, source, found, fuel, depth + 1);
    } else if (const auto* implies = std::get_if<k::Implies>(&proposition.node)) {
        conversion_witnesses(*implies->conclusion, source, found, fuel, depth + 1);
    } else if (const auto* eq = std::get_if<k::Eq>(&proposition.node); eq && eq->type.is_integer()) {
        for (const auto* side : {&eq->lhs, &eq->rhs}) {
            const auto* convert = std::get_if<k::Prim>(&side->node);
            const auto& target = side == &eq->lhs ? eq->rhs : eq->lhs;
            if (!convert || convert->op != k::PrimOp::Convert || convert->arguments.size() != 1 ||
                mentions(target, 0) || convert->arguments.front() != k::Term::variable(k::VarIndex{0}))
                continue;
            const auto candidate = k::Term::primitive(k::PrimOp::Convert, source, {target});
            found.push_back(candidate);
            if (k::is_machine(convert->type)) {
                const auto stride = k::Wide{1} << convert->type.width;
                if (k::is_representable(source, stride)) {
                    const auto period = k::Term::literal(source, stride);
                    found.push_back(k::Term::primitive(k::PrimOp::AddWrap, source, {candidate, period}));
                    found.push_back(k::Term::primitive(k::PrimOp::SubWrap, source, {candidate, period}));
                }
            }
        }
    }
}
// A value fixed by an equality. Each candidate is under the existential's
// own binder still; the caller removes the binder.
void solved_terms(const k::Proposition& proposition, std::vector<k::Term>& found, unsigned depth = 0) {
    if (depth >= 24 || found.size() >= 96)
        return;
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        solved_terms(*conjunction->left, found, depth + 1);
        solved_terms(*conjunction->right, found, depth + 1);
        return;
    }
    if (const auto* alternative = std::get_if<k::Or>(&proposition.node)) {
        solved_terms(*alternative->left, found, depth + 1);
        solved_terms(*alternative->right, found, depth + 1);
        return;
    }
    if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        // This is witness discovery, not permission to assume the premise.
        // Proving the original implication remains mandatory.
        solved_terms(*implication->conclusion, found, depth + 1);
        return;
    }
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer())
        return;
    isolate(equality->lhs, equality->rhs, found);
    isolate(equality->rhs, equality->lhs, found);
    // A proposition may be a Boolean comparison of an arithmetic expression
    // containing the witness, e.g. (n + 1 < limit) == true. Invert the
    // expression at the boundary and adjacent values, not the Boolean result.
    // Candidates are validated by the complete instantiated proposition.
    for (const auto* side : {&equality->lhs, &equality->rhs}) {
        const auto* compare = std::get_if<k::Prim>(&side->node);
        if (!compare || !k::is_comparison(compare->op) || compare->arguments.size() != 2)
            continue;
        const auto& a = compare->arguments[0];
        const auto& b = compare->arguments[1];
        if (mentions(a, 0) == mentions(b, 0))
            continue;
        const auto& unknown = mentions(a, 0) ? a : b;
        const auto& boundary = mentions(a, 0) ? b : a;
        isolate(unknown, boundary, found);
        if (k::is_representable(compare->type, 1)) {
            const auto one = k::Term::literal(compare->type, 1);
            isolate(unknown, k::Term::primitive(k::PrimOp::AddWrap, compare->type, {boundary, one}), found);
            isolate(unknown, k::Term::primitive(k::PrimOp::SubWrap, compare->type, {boundary, one}), found);
        }
    }
    const auto variable = k::Term::variable(k::VarIndex{0});
    const k::Term* sides[] = {&equality->lhs, &equality->rhs};
    for (std::size_t side = 0; side < 2; ++side) {
        const k::Term& other = *sides[1 - side];
        const auto* offset = std::get_if<k::Prim>(&sides[side]->node);
        if (offset == nullptr || offset->arguments.size() != 2 || mentions(other, 0))
            continue;
        for (std::size_t at = 0; at < 2; ++at) {
            const auto& selected = offset->arguments[at];
            const auto& amount = offset->arguments[1 - at];
            if (selected != variable || mentions(amount, 0))
                continue;
            switch (offset->op) {
                case k::PrimOp::AddWrap:
                    found.push_back(k::Term::primitive(k::PrimOp::SubWrap, offset->type, {other, amount}));
                    break;
                case k::PrimOp::SubWrap:
                    found.push_back(at == 0 ? k::Term::primitive(k::PrimOp::AddWrap, offset->type, {other, amount})
                                            : k::Term::primitive(k::PrimOp::SubWrap, offset->type, {amount, other}));
                    break;
                case k::PrimOp::MulWrap:
                    // A quotient is only a candidate, not cancellation in a
                    // modular ring. The instantiated equality is checked.
                    found.push_back(k::Term::primitive(k::PrimOp::Quotient, offset->type, {other, amount}));
                    break;
                case k::PrimOp::Less:
                case k::PrimOp::LessEqual:
                case k::PrimOp::Greater:
                case k::PrimOp::GreaterEqual:
                case k::PrimOp::NotEqual:
                    // For a comparison, try the boundary and its neighbours.
                    // Both truth values and all overflow cases are checked by
                    // the instantiated goal, not by this candidate collector.
                    found.push_back(amount);
                    if (k::is_representable(offset->type, 1)) {
                        const auto one = k::Term::literal(offset->type, 1);
                        found.push_back(k::Term::primitive(k::PrimOp::AddWrap, offset->type, {amount, one}));
                        found.push_back(k::Term::primitive(k::PrimOp::SubWrap, offset->type, {amount, one}));
                    }
                    break;
                default:
                    break;
            }
        }
    }
}

} // namespace

std::vector<k::Term> witness_candidates(const k::Context& context, const std::vector<k::Type>& scope,
                                        const k::Exists& goal, const std::vector<k::Proposition>& premises) {
    std::vector<k::Term> stated;
    // The body is stated under the goal's own binder. A term there that does
    // not mention it names a value at this depth once that binder is removed,
    // which instantiating the absent variable does.
    std::vector<k::Term> inner;
    solved_terms(*goal.body, inner);
    if (goal.binder.is_integer()) {
        std::size_t fuel = 256;
        conversion_witnesses(*goal.body, goal.binder.integer_type(), inner, fuel);
    }
    stated_terms(*goal.body, inner);
    for (const k::Term& term : inner) {
        if (!mentions(term, 0))
            stated.push_back(k::instantiate(term, k::Term::variable(k::VarIndex{0})));
    }
    for (const k::Proposition& premise : premises)
        stated_terms(premise, stated);
    // Offer observations of values already in scope, not only variables of
    // the witness type. This matters for witnesses such as size(s), a field of
    // a record, and a key stored inside a product. These are candidates, never
    // assumed valid source observations; the complete goal is still checked.
    std::size_t observation_budget = 256;
    // Collect a bounded, typed pool of keys from the goal and its premises.
    // An observation is offered only after the actual core checker confirms
    // the lookup's signature. This finds witnesses such as at(m, k) when
    // the key is not a literal or the result's type differs from the key.
    std::vector<std::pair<k::Type, k::Term>> key_pool;
    const auto offer_key = [&](const k::Term& term) {
        if (key_pool.size() >= 48)
            return;
        auto typed = k::type_of(context, scope, term);
        if (!typed)
            return;
        if (std::ranges::any_of(key_pool,
                                [&](const auto& item) { return item.first == *typed && item.second == term; }))
            return;
        key_pool.emplace_back(std::move(*typed), term);
    };
    std::size_t key_scan = 256;
    for (std::size_t i = 0; i < scope.size() && key_pool.size() < 48 && key_scan != 0; ++i, --key_scan)
        offer_key(k::Term::variable(k::VarIndex{static_cast<std::uint32_t>(i)}));
    for (const auto& term : stated) {
        if (key_pool.size() >= 48 || key_scan == 0)
            break;
        --key_scan;
        offer_key(term);
    }
    offer_key(k::Term::literal(k::kMathInteger, 0));
    offer_key(k::Term::literal(k::kMathInteger, 1));
    const auto observe = [&](const auto& self, const k::Type& type, const k::Term& value, unsigned depth) -> void {
        if (depth > 8 || observation_budget == 0)
            return;
        --observation_budget;
        if (type == goal.binder)
            stated.push_back(value);
        if (goal.binder.is_integer() && type.is_integer() && type != goal.binder) {
            stated.push_back(k::Term::primitive(k::PrimOp::Convert, goal.binder.integer_type(), {value}));
        }
        if (const auto* product = std::get_if<k::ValueType>(&type.node)) {
            // Lookup signatures describe key/result types, not projectable
            // fields. Try a finite set of actual keys before visiting ordinary
            // product projections. type_of is the authority on admissibility.
            if (product->identity == "cppl:math:lookup" && product->projections.size() == 2) {
                for (const auto& [key_type, key] : key_pool) {
                    if (observation_budget == 0)
                        break;
                    if (key_type != product->projections[0])
                        continue;
                    auto selected = k::Term::element(type, value, key);
                    const auto actual = k::type_of(context, scope, selected);
                    if (actual && *actual == product->projections[1])
                        self(self, *actual, selected, depth + 1);
                }
                return;
            }
            for (std::size_t i = 0; i < product->projections.size() && observation_budget != 0; ++i)
                self(self, product->projections[i], k::Term::project(type, static_cast<std::uint32_t>(i), value),
                     depth + 1);
        } else if (const auto* indexed = std::get_if<k::IndexedType>(&type.node);
                   indexed && indexed->element.size() == 1 && indexed->extent > 0) {
            const auto offer = [&](k::Wide index) {
                if (observation_budget == 0)
                    return;
                auto selected = k::Term::element(type, value, k::Term::literal(k::kMathInteger, index));
                const auto actual = k::type_of(context, scope, selected);
                if (actual && *actual == indexed->element.front())
                    self(self, *actual, selected, depth + 1);
            };
            for (k::Wide i = 0; i < indexed->extent && i < 8 && observation_budget != 0; ++i)
                offer(i);
            if (indexed->extent > 8)
                offer(indexed->extent - 1);
        }
    };
    for (std::size_t index = 0; index < scope.size() && observation_budget != 0; ++index) {
        const auto value = k::Term::variable(k::VarIndex{static_cast<std::uint32_t>(index)});
        const auto type = k::type_of(context, scope, value);
        if (type)
            observe(observe, *type, value, 0);
    }
    if (goal.binder.is_integer()) {
        const k::IntType& type = goal.binder.integer_type();
        for (const k::Wide value : {k::Wide{0}, k::Wide{1}, k::Wide{-1}}) {
            if (k::is_representable(type, value))
                stated.push_back(k::Term::literal(type, value));
        }
        if (k::is_machine(type)) {
            stated.push_back(k::Term::literal(type, k::maximum_value(type)));
            stated.push_back(k::Term::literal(type, k::minimum_value(type)));
        }
    }

    std::vector<k::Term> candidates;
    for (k::Term& term : stated) {
        if (candidates.size() == kMaxWitnessCandidates)
            break;
        if (std::ranges::contains(candidates, term))
            continue;
        const auto type = k::type_of(context, scope, term);
        if (type && *type == goal.binder)
            candidates.push_back(std::move(term));
    }
    return candidates;
}

bool states_existential(const k::Proposition& proposition) {
    const auto* conjunction = std::get_if<k::And>(&proposition.node);
    return conjunction != nullptr ? states_existential(*conjunction->left) || states_existential(*conjunction->right)
                                  : std::holds_alternative<k::Exists>(proposition.node);
}

void existentials_of(const k::Proposition& proposition, k::ProofTerm evidence,
                     std::vector<std::pair<k::Proposition, k::ProofTerm>>& found) {
    if (std::holds_alternative<k::Exists>(proposition.node)) {
        found.emplace_back(proposition, std::move(evidence));
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        existentials_of(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), found);
        existentials_of(*conjunction->right,
                        k::ProofTerm::conjunction_elimination(proposition, std::move(evidence), true), found);
    }
}

} // namespace cppl::automation
