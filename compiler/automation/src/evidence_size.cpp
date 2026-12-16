#include "evidence_size.hpp"

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <cstddef>
#include <variant>

namespace cppl::automation {

namespace {

namespace k = kernel;

class Counter {
  public:
    explicit Counter(std::size_t limit) : limit_(limit) {}

    [[nodiscard]] std::size_t counted() const {
        return counted_;
    }

    template <typename T> void operator()(const k::Box<T>& held) {
        (*this)(*held);
    }

    void operator()(const k::Term& term) {
        if (!enter()) {
            return;
        }
        std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.arguments; }) {
                    for (const k::Term& argument : node.arguments) {
                        (*this)(argument);
                    }
                }
            },
            term.node);
    }

    void operator()(const k::Proposition& proposition) {
        if (!enter()) {
            return;
        }
        std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.lhs; }) {
                    all(node.lhs, node.rhs);
                } else if constexpr (requires { node.body; }) {
                    all(node.body);
                } else if constexpr (requires { node.premise; }) {
                    all(node.premise, node.conclusion);
                } else if constexpr (requires { node.left; }) {
                    all(node.left, node.right);
                }
            },
            proposition.node);
    }

    void operator()(const k::ProofTerm& evidence) {
        if (enter()) {
            std::visit([&](const auto& rule) { parts(rule); }, evidence.node);
        }
    }

  private:
    bool enter() {
        if (counted_ >= limit_) {
            return false;
        }
        ++counted_;
        return true;
    }

    void all(const auto&... parts) {
        ((*this)(parts), ...);
    }

    void parts(const k::Reflexivity& /*rule*/) {}
    void parts(const k::Hypothesis& /*rule*/) {}
    void parts(const k::FloatFact& /*rule*/) {}
    void parts(const k::IntFact& /*rule*/) {}
    void parts(const k::ForallIntroduction& rule) {
        all(rule.body);
    }
    void parts(const k::ForallElimination& rule) {
        all(rule.quantified, rule.evidence, rule.argument);
    }
    void parts(const k::ImplicationIntroduction& rule) {
        all(rule.premise, rule.body);
    }
    void parts(const k::ImplicationElimination& rule) {
        all(rule.implication, rule.evidence, rule.premise);
    }
    void parts(const k::ConjunctionIntroduction& rule) {
        all(rule.left, rule.right);
    }
    void parts(const k::ConjunctionElimination& rule) {
        all(rule.conjunction, rule.evidence);
    }
    void parts(const k::DisjunctionIntroduction& rule) {
        all(rule.evidence);
    }
    void parts(const k::DisjunctionElimination& rule) {
        all(rule.disjunction, rule.evidence, rule.left_case, rule.right_case);
    }
    void parts(const k::FalsityElimination& rule) {
        all(rule.evidence);
    }
    void parts(const k::UnsignedInduction& rule) {
        all(rule.base, rule.step);
    }
    void parts(const k::ExistentialIntroduction& rule) {
        all(rule.witness, rule.body, rule.evidence);
    }
    void parts(const k::ExistentialElimination& rule) {
        all(rule.existential, rule.evidence, rule.consequence);
    }
    void parts(const k::EqualityElimination& rule) {
        all(rule.lhs, rule.rhs, rule.motive, rule.equality, rule.evidence);
    }
    void parts(const k::ConditionalElimination& rule) {
        all(rule.condition, rule.when_true, rule.when_false, rule.motive, rule.true_case, rule.false_case);
    }
    void parts(const k::LinearArithmetic& rule) {
        for (const k::ArithmeticFact& fact : rule.facts) {
            all(fact.proposition, fact.evidence);
        }
    }

    std::size_t limit_;
    std::size_t counted_ = 0;
};

} // namespace

std::size_t evidence_size(const k::ProofTerm& evidence, std::size_t limit) {
    Counter counter(limit);
    counter(evidence);
    return counter.counted();
}

std::size_t proposition_size(const k::Proposition& proposition, std::size_t limit) {
    Counter counter(limit);
    counter(proposition);
    return counter.counted();
}

bool EvidenceBudget::take(std::size_t size) {
    if (size > left_) {
        return false;
    }
    left_ -= size;
    return true;
}

} // namespace cppl::automation
