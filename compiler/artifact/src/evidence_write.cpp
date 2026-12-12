#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_names.hpp"

#include <cstdint>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::artifact {

namespace {

using detail::Overloaded;

class Writer {
  public:
    std::string text;
    // When set, receives the callee of every call written, so the definitions
    // a form depends on are found by the same walk that writes every former.
    std::set<std::uint32_t>* callees = nullptr;

    void open(std::string_view tag) {
        separate();
        text += '(';
        text += tag;
    }

    void close() {
        text += ')';
    }

    void line() {
        text += '\n';
        line_start_ = true;
    }

    void symbol(std::string_view name) {
        separate();
        text += name;
    }

    void number(kernel::Wide value) {
        separate();
        auto magnitude = static_cast<kernel::WideUnsigned>(value);
        if (value < 0) {
            text += '-';
            magnitude = ~magnitude + 1;
        }
        std::string digits;
        do {
            digits += static_cast<char>('0' + static_cast<int>(magnitude % 10));
            magnitude /= 10;
        } while (magnitude != 0);
        text.append(digits.rbegin(), digits.rend());
    }

    void string(std::string_view value) {
        number(static_cast<kernel::Wide>(value.size()));
        text += ':';
        text += value;
    }

    void type(const kernel::Type& type) {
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
                           if (callees != nullptr) {
                               callees->insert(call.callee.value);
                           }
                           open("call");
                           number(call.callee.value);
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

    void separate() {
        if (!line_start_) {
            text += ' ';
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

} // namespace

std::string write_evidence(const EvidenceDocument& document) {
    Writer writer;
    writer.open(kEvidenceMagic);
    writer.number(kEvidenceVersion);
    writer.line();
    writer.open("kernel");
    writer.string(document.kernel);
    writer.close();
    writer.line();
    writer.open("core");
    writer.string(document.core);
    writer.close();
    writer.line();

    writer.open("definitions");
    for (const kernel::Definition& definition : document.definitions) {
        writer.line();
        writer.open("define");
        writer.number(definition.id.value);
        writer.string(definition.name);
        writer.open("params");
        for (const kernel::Type& parameter : definition.parameters) {
            writer.type(parameter);
        }
        writer.close();
        writer.type(definition.result);
        writer.term(definition.body);
        writer.close();
    }
    writer.close();
    writer.line();

    writer.open("obligations");
    for (const EvidenceObligation& obligation : document.obligations) {
        writer.line();
        writer.open("obligation");
        writer.string(obligation.id);
        writer.string(obligation.origin);
        writer.string(obligation.subject);
        writer.open("at");
        writer.string(obligation.location.file);
        writer.number(obligation.location.line);
        writer.number(obligation.location.column);
        writer.close();
        writer.string(obligation.strategy);
        writer.proposition(obligation.goal);
        writer.open("premises");
        for (const EvidencePremise& premise : obligation.premises) {
            writer.open("premise");
            writer.string(premise.name);
            writer.proposition(premise.proposition);
            writer.close();
        }
        writer.close();
        if (const std::optional<kernel::ProofTerm>& proof = obligation.proof; proof.has_value()) {
            writer.open("proof");
            writer.proof(*proof);
        } else {
            writer.open("trusted");
        }
        writer.close();
        writer.close();
    }
    writer.close();
    writer.close();
    writer.line();
    return std::move(writer.text);
}

std::set<std::uint32_t> called_definitions(const kernel::Proposition& goal, const kernel::ProofTerm* proof) {
    std::set<std::uint32_t> callees;
    Writer writer;
    writer.callees = &callees;
    writer.proposition(goal);
    if (proof != nullptr) {
        writer.proof(*proof);
    }
    return callees;
}

std::set<std::uint32_t> called_definitions(const kernel::Definition& definition) {
    std::set<std::uint32_t> callees;
    Writer writer;
    writer.callees = &callees;
    for (const kernel::Type& parameter : definition.parameters) {
        writer.type(parameter);
    }
    writer.type(definition.result);
    writer.term(definition.body);
    return callees;
}

kernel::Proposition checked_proposition(const EvidenceObligation& obligation) {
    kernel::Proposition checked = obligation.goal;
    for (const EvidencePremise& premise : std::views::reverse(obligation.premises)) {
        checked = kernel::Proposition::implication(premise.proposition, std::move(checked));
    }
    return checked;
}

} // namespace cppl::artifact
