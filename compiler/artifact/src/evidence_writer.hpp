#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/digest.hpp"
#include "evidence_names.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace cppl::artifact::detail {

// The number each definition is written as, by the number the context that
// admitted it gave it.
using Numbers = std::map<std::uint32_t, std::uint32_t>;

// The writer of the canonical text the evidence format is spelled in
// (evidence.hpp): its tokens and every kernel former. The evidence document
// and the resource certificate (certificate.hpp) are both written with it, so
// a term, a proposition or a type has one spelling in either.
class Writer {
  public:
    std::string text;
    // Hash-only output can be larger than an exportable document. Drain
    // full chunks as we go. The caller hashes the final suffix.
    source::Hasher* digest = nullptr;
    // A caller recording a bounded entry must reject the entire document
    // on overflow. Other writers retain their original unbounded output.
    std::size_t limit = std::numeric_limits<std::size_t>::max();
    bool overflow = false;
    // When set, suppress text generation and collect the callee of every call written, each once in the
    // order first called, so the definitions a form depends on are found by the
    // same walk that writes every former.
    std::vector<std::uint32_t>* callees = nullptr;
    // When set, the number each callee is written as in place of its own, so a
    // form is renumbered by that walk too (portable.cpp). A callee with no
    // number here is written as its own and noted in `unnumbered`.
    const Numbers* numbers = nullptr;
    bool unnumbered = false;

    [[nodiscard]] std::uint32_t number_of(std::uint32_t callee) {
        if (numbers == nullptr) {
            return callee;
        }
        const auto found = numbers->find(callee);
        if (found == numbers->end()) {
            unnumbered = true;
            return callee;
        }
        return found->second;
    }

    void open(std::string_view tag) {
        if (callees != nullptr) {
            return;
        }
        separate();
        emit('(');
        emit(tag);
    }

    void close() {
        if (callees != nullptr) {
            return;
        }
        emit(')');
    }

    void line() {
        if (callees != nullptr) {
            return;
        }
        emit('\n');
        line_start_ = true;
    }

    void symbol(std::string_view name) {
        if (callees != nullptr) {
            return;
        }
        separate();
        emit(name);
    }

    void number(kernel::Wide value) {
        if (callees != nullptr || overflow) {
            return;
        }
        separate();
        auto magnitude = static_cast<kernel::WideUnsigned>(value);
        if (value < 0) {
            emit('-');
            magnitude = ~magnitude + 1;
        }
        std::string digits;
        do {
            digits += static_cast<char>('0' + static_cast<int>(magnitude % 10));
            magnitude /= 10;
        } while (magnitude != 0);
        if (fits(digits.size())) {
            text.append(digits.rbegin(), digits.rend());
        }
    }

    void string(std::string_view value) {
        if (callees != nullptr) {
            return;
        }
        number(static_cast<kernel::Wide>(value.size()));
        emit(':');
        emit(value);
    }

    void type(const kernel::Type& type) {
        if (overflow) {
            return;
        }
        std::visit(Overloaded{
                       [&](const kernel::IntType& integer) {
                           open("int");
                           integer_type(integer);
                           close();
                       },
                       [&](const kernel::ValueType& value) {
                           open("value");
                           string(value.identity);
                           for (const kernel::Type& projection : value.projections) {
                               this->type(projection);
                           }
                           close();
                       },
                       [&](const kernel::IndexedType& indexed) {
                           open("indexed");
                           number(indexed.extent);
                           for (const kernel::Type& element : indexed.element) {
                               this->type(element);
                           }
                           close();
                       },
                       [&](const kernel::FloatType& floating) {
                           open("float");
                           symbol(detail::float_format_name(floating.format));
                           close();
                       },
                   },
                   type.node);
    }

    void term(const kernel::Term& term) {
        if (overflow) {
            return;
        }
        std::visit(Overloaded{
                       [&](const kernel::Var& variable) {
                           open("var");
                           number(variable.index.value);
                           close();
                       },
                       [&](const kernel::Literal& literal) {
                           open("lit");
                           integer_type(literal.type);
                           number(literal.value);
                           close();
                       },
                       [&](const kernel::Call& call) {
                           if (callees != nullptr && met_.insert(call.callee.value).second) {
                               callees->push_back(call.callee.value);
                           }
                           open("call");
                           number(number_of(call.callee.value));
                           terms(call.arguments);
                           close();
                       },
                       [&](const kernel::Prim& primitive) {
                           open("prim");
                           symbol(detail::primitive_name(primitive.op));
                           integer_type(primitive.type);
                           terms(primitive.arguments);
                           close();
                       },
                       [&](const kernel::Projection& projection) {
                           open("proj");
                           type(projection.domain);
                           number(projection.index);
                           terms(projection.arguments);
                           close();
                       },
                       [&](const kernel::Element& element) {
                           open("elem");
                           type(element.domain);
                           terms(element.arguments);
                           close();
                       },
                       [&](const kernel::FloatLiteral& literal) {
                           open("flit");
                           symbol(detail::float_format_name(literal.format));
                           number(static_cast<kernel::Wide>(literal.bits));
                           close();
                       },
                       [&](const kernel::FloatPrim& primitive) {
                           open("fprim");
                           symbol(detail::float_primitive_name(primitive.op));
                           type(primitive.type);
                           terms(primitive.arguments);
                           close();
                       },
                   },
                   term.node);
    }

    void proposition(const kernel::Proposition& proposition) {
        if (overflow) {
            return;
        }
        std::visit(Overloaded{
                       [&](const kernel::Eq& equality) {
                           open("eq");
                           type(equality.type);
                           term(equality.lhs);
                           term(equality.rhs);
                           close();
                       },
                       [&](const kernel::Forall& quantified) {
                           open("forall");
                           type(quantified.binder);
                           this->proposition(*quantified.body);
                           close();
                       },
                       [&](const kernel::Implies& implication) {
                           open("implies");
                           this->proposition(*implication.premise);
                           this->proposition(*implication.conclusion);
                           close();
                       },
                       [&](const kernel::And& conjunction) {
                           open("and");
                           this->proposition(*conjunction.left);
                           this->proposition(*conjunction.right);
                           close();
                       },
                       [&](const kernel::Or& disjunction) {
                           open("or");
                           this->proposition(*disjunction.left);
                           this->proposition(*disjunction.right);
                           close();
                       },
                       [&](const kernel::Falsity&) {
                           open("false");
                           close();
                       },
                       [&](const kernel::Exists& quantified) {
                           open("exists");
                           type(quantified.binder);
                           this->proposition(*quantified.body);
                           close();
                       },
                   },
                   proposition.node);
    }

    void certificate(const kernel::ArithmeticCertificate& certificate) {
        if (overflow) {
            return;
        }
        std::visit(Overloaded{
                       [&](const kernel::FarkasSum& sum) {
                           open("farkas");
                           for (const auto& [index, multiplier] : sum.multipliers) {
                               pair(index, multiplier);
                           }
                           close();
                       },
                       [&](const kernel::IntegerSplit& split) {
                           open("split");
                           number(split.constant);
                           this->certificate(*split.at_most_zero);
                           this->certificate(*split.at_least_one);
                           for (const auto& [index, coefficient] : split.terms) {
                               pair(index, coefficient);
                           }
                           close();
                       },
                       [&](const kernel::DisjunctionCases& cases) {
                           open("cases");
                           number(cases.disjunction);
                           this->certificate(*cases.first);
                           this->certificate(*cases.second);
                           close();
                       },
                   },
                   certificate.node);
    }

    void proof(const kernel::ProofTerm& proof) {
        if (overflow) {
            return;
        }
        std::visit(Overloaded{
                       [&](const kernel::Reflexivity&) {
                           open("refl");
                           close();
                       },
                       [&](const kernel::ForallIntroduction& introduction) {
                           open("forall_intro");
                           type(introduction.binder);
                           this->proof(*introduction.body);
                           close();
                       },
                       [&](const kernel::ForallElimination& elimination) {
                           open("forall_elim");
                           proposition(*elimination.quantified);
                           this->proof(*elimination.evidence);
                           term(elimination.argument);
                           close();
                       },
                       [&](const kernel::Hypothesis& hypothesis) {
                           open("hyp");
                           number(hypothesis.index.value);
                           close();
                       },
                       [&](const kernel::ImplicationIntroduction& introduction) {
                           open("implies_intro");
                           proposition(*introduction.premise);
                           this->proof(*introduction.body);
                           close();
                       },
                       [&](const kernel::ImplicationElimination& elimination) {
                           open("implies_elim");
                           proposition(*elimination.implication);
                           this->proof(*elimination.evidence);
                           this->proof(*elimination.premise);
                           close();
                       },
                       [&](const kernel::EqualityElimination& elimination) {
                           open("eq_elim");
                           type(elimination.type);
                           term(elimination.lhs);
                           term(elimination.rhs);
                           proposition(*elimination.motive);
                           this->proof(*elimination.equality);
                           this->proof(*elimination.evidence);
                           close();
                       },
                       [&](const kernel::ConditionalElimination& elimination) {
                           open("cond_elim");
                           type(elimination.type);
                           term(elimination.condition);
                           term(elimination.when_true);
                           term(elimination.when_false);
                           proposition(*elimination.motive);
                           this->proof(*elimination.true_case);
                           this->proof(*elimination.false_case);
                           close();
                       },
                       [&](const kernel::LinearArithmetic& arithmetic) {
                           open("linear");
                           certificate(arithmetic.certificate);
                           for (const kernel::ArithmeticFact& fact : arithmetic.facts) {
                               if (overflow) {
                                   return;
                               }
                               open("fact");
                               proposition(fact.proposition);
                               this->proof(*fact.evidence);
                               close();
                           }
                           close();
                       },
                       [&](const kernel::ConjunctionIntroduction& introduction) {
                           open("and_intro");
                           this->proof(*introduction.left);
                           this->proof(*introduction.right);
                           close();
                       },
                       [&](const kernel::ConjunctionElimination& elimination) {
                           open("and_elim");
                           proposition(*elimination.conjunction);
                           this->proof(*elimination.evidence);
                           side(elimination.right);
                           close();
                       },
                       [&](const kernel::DisjunctionIntroduction& introduction) {
                           open("or_intro");
                           this->proof(*introduction.evidence);
                           side(introduction.right);
                           close();
                       },
                       [&](const kernel::DisjunctionElimination& elimination) {
                           open("or_elim");
                           proposition(*elimination.disjunction);
                           this->proof(*elimination.evidence);
                           this->proof(*elimination.left_case);
                           this->proof(*elimination.right_case);
                           close();
                       },
                       [&](const kernel::FalsityElimination& elimination) {
                           open("false_elim");
                           this->proof(*elimination.evidence);
                           close();
                       },
                       [&](const kernel::UnsignedInduction& induction) {
                           open("induction");
                           type(induction.binder);
                           this->proof(*induction.base);
                           this->proof(*induction.step);
                           close();
                       },
                       [&](const kernel::ExistentialIntroduction& introduction) {
                           open("exists_intro");
                           type(introduction.binder);
                           term(introduction.witness);
                           proposition(*introduction.body);
                           this->proof(*introduction.evidence);
                           close();
                       },
                       [&](const kernel::ExistentialElimination& elimination) {
                           open("exists_elim");
                           proposition(*elimination.existential);
                           this->proof(*elimination.evidence);
                           this->proof(*elimination.consequence);
                           close();
                       },
                       [&](const kernel::FloatFact& fact) {
                           open("float_fact");
                           number(fact.row);
                           for (const kernel::Type& type : fact.types) {
                               this->type(type);
                           }
                           close();
                       },
                       [&](const kernel::IntFact& fact) {
                           open("int_fact");
                           number(fact.row);
                           for (const kernel::Type& type : fact.types) {
                               this->type(type);
                           }
                           close();
                       },
                   },
                   proof.node);
    }

  private:
    // Whether the next item starts a line, and so takes no space before it.
    // Kept apart from the text, whose last byte may be a string's.
    bool line_start_ = true;
    // The callees already in `callees`.
    std::set<std::uint32_t> met_;

    bool fits(std::size_t bytes) {
        if (digest != nullptr && text.size() >= 4096) {
            digest->update(text);
            text.clear();
        }
        overflow = overflow || bytes > limit - text.size();
        return !overflow;
    }

    void emit(char byte) {
        if (fits(1)) {
            text += byte;
        }
    }

    void emit(std::string_view bytes) {
        if (fits(bytes.size())) {
            text += bytes;
        }
    }

    void separate() {
        if (!line_start_) {
            emit(' ');
        }
        line_start_ = false;
    }

    void integer_type(const kernel::IntType& type) {
        number(type.width);
        symbol(detail::signedness_name(type.signedness));
    }

    void terms(const std::vector<kernel::Term>& arguments) {
        for (const kernel::Term& argument : arguments) {
            term(argument);
        }
    }

    void pair(std::uint32_t index, kernel::Wide value) {
        open("by");
        number(index);
        number(value);
        close();
    }

    void side(bool right) {
        symbol(right ? "right" : "left");
    }
};

struct ObligationView {
    std::string_view id;
    std::string_view origin;
    std::string_view subject;
    const EvidenceLocation& location;
    std::string_view strategy;
    const kernel::Proposition& goal;
    const std::vector<EvidencePremise>& premises;
    const kernel::ProofTerm* proof;
    std::string_view schema{};
};

// The same canonical writer can borrow an ordered closure and its goal.
// No proof tree or definition body is copied just to serialize a question.
[[nodiscard]] std::string portable_document(Writer& writer, const std::vector<const kernel::Definition*>& definitions,
                                            const Numbers& numbers, const ObligationView& obligation);

} // namespace cppl::artifact::detail
