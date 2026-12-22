// Native transport for the existing CPPL evidence AST.
#include "wire.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace cppl::replay {
namespace {
using namespace cppl;

template <class... Fs> struct Overload : Fs... {
    using Fs::operator()...;
};
template <class... Fs> Overload(Fs...) -> Overload<Fs...>;

// Wire data only: fixed constructor names, canonical decimal integers and
// byte strings encoded in hex. No user text can become a constructor.
std::string z(kernel::Wide v) {
    return kernel::describe(v);
}
std::string nat(std::uint64_t n) {
    return std::to_string(n);
}
std::string boolean(bool b) {
    return b ? "true" : "false";
}
std::string signedness(kernel::Signedness s) {
    switch (s) {
        case kernel::Signedness::Signed:
            return "true";
        case kernel::Signedness::Unsigned:
            return "false";
    }
    throw std::runtime_error("unknown signedness");
}
// Enforce the wire limit before extending any accumulating list or document.
// Subtraction after the first check cannot underflow. The final bound below
// remains a separate check on the whole serialized record.
void append_wire(std::string& out, std::string_view piece) {
    if (out.size() > kMaxWireBytes || piece.size() > kMaxWireBytes - out.size())
        throw std::runtime_error("replay wire exceeds its byte limit");
    out.append(piece);
}
std::string bytes(std::string_view input) {
    if (input.size() > (kMaxWireBytes - 1) / 2)
        throw std::runtime_error("replay byte string exceeds its wire limit");
    constexpr std::string_view hex = "0123456789abcdef";
    std::string out = "x";
    out.reserve(1 + 2 * input.size());
    for (char c : input) {
        auto byte = static_cast<unsigned char>(c);
        out += hex[byte >> 4U];
        out += hex[byte & 15U];
    }
    return out;
}
template <class R, class F> std::string array(const R& values, F make) {
    std::string out = "(L";
    for (const auto& value : values) {
        append_wire(out, " ");
        append_wire(out, make(value));
    }
    append_wire(out, ")");
    return out;
}
std::string type(const kernel::Type& t);
std::string type(const kernel::IntType& t) {
    return "(TInt " + nat(t.width) + " " + signedness(t.signedness) + ")";
}
std::string type(const kernel::Type& t) {
    static_assert(std::variant_size_v<decltype(kernel::Type::node)> == 4,
                  "A new type former needs explicit Coq replay support");
    return std::visit(Overload{[](const kernel::IntType& x) { return type(x); },
                               [](const kernel::ValueType& x) {
                                   return "(TValue " + bytes(x.identity) + " " +
                                          array(x.projections, [](const kernel::Type& y) { return type(y); }) + ")";
                               },
                               [](const kernel::IndexedType& x) {
                                   if (x.element.size() != 1 || x.extent <= 0)
                                       throw std::runtime_error("invalid indexed type");
                                   return "(TIndexed " + type(x.element.front()) + " " + z(x.extent) + ")";
                               },
                               [](const kernel::FloatType& x) {
                                   switch (x.format) {
                                       case kernel::FloatFormat::Binary32:
                                           return std::string("(TFloat Binary32)");
                                       case kernel::FloatFormat::Binary64:
                                           return std::string("(TFloat Binary64)");
                                   }
                                   throw std::runtime_error("unknown float format");
                               }},
                      t.node);
}
std::string intop(kernel::PrimOp op) {
    switch (op) {
        case kernel::PrimOp::AddWrap:
            return "AddWrap";
        case kernel::PrimOp::SubWrap:
            return "SubWrap";
        case kernel::PrimOp::MulWrap:
            return "MulWrap";
        case kernel::PrimOp::Equal:
            return "OEq";
        case kernel::PrimOp::NotEqual:
            return "ONe";
        case kernel::PrimOp::Less:
            return "OLt";
        case kernel::PrimOp::LessEqual:
            return "OLe";
        case kernel::PrimOp::Greater:
            return "OGt";
        case kernel::PrimOp::GreaterEqual:
            return "OGe";
        case kernel::PrimOp::Not:
            return "ONot";
        case kernel::PrimOp::Select:
            return "OSelect";
        case kernel::PrimOp::AddFits:
            return "AddFits";
        case kernel::PrimOp::SubFits:
            return "SubFits";
        case kernel::PrimOp::MulFits:
            return "MulFits";
        case kernel::PrimOp::Quotient:
            return "OQuot";
        case kernel::PrimOp::Remainder:
            return "ORem";
        case kernel::PrimOp::Convert:
            return "OConvert";
    }
    throw std::runtime_error("unknown integer primitive");
}
std::string floatop(kernel::FloatOp op) {
    switch (op) {
        case kernel::FloatOp::FAdd:
            return "FAdd";
        case kernel::FloatOp::FSub:
            return "FSub";
        case kernel::FloatOp::FMul:
            return "FMul";
        case kernel::FloatOp::FDiv:
            return "FDiv";
        case kernel::FloatOp::FNeg:
            return "FNeg";
        case kernel::FloatOp::FEq:
            return "FEq";
        case kernel::FloatOp::FLt:
            return "FLt";
        case kernel::FloatOp::FLe:
            return "FLe";
        case kernel::FloatOp::FUnord:
            return "FUnord";
        case kernel::FloatOp::IsNan:
            return "IsNan";
        case kernel::FloatOp::IsInf:
            return "IsInf";
        case kernel::FloatOp::IsFinite:
            return "IsFinite";
        case kernel::FloatOp::Signbit:
            return "Signbit";
        case kernel::FloatOp::FOfInt:
            return "FOfInt";
        case kernel::FloatOp::FTrunc:
            return "FTrunc";
        case kernel::FloatOp::FConvert:
            return "FConvert";
    }
    throw std::runtime_error("unknown float primitive");
}
std::string format(kernel::FloatFormat f) {
    switch (f) {
        case kernel::FloatFormat::Binary32:
            return "Binary32";
        case kernel::FloatFormat::Binary64:
            return "Binary64";
    }
    throw std::runtime_error("unknown float format");
}
std::string term(const kernel::Term& t) {
    static_assert(std::variant_size_v<decltype(kernel::Term::node)> == 8,
                  "A new term former needs explicit Coq replay support");
    const auto terms = [](const std::vector<kernel::Term>& xs) {
        return array(xs, [](const kernel::Term& x) { return term(x); });
    };
    return std::visit(
        Overload{[](const kernel::Var& x) { return "(Var " + nat(x.index.value) + ")"; },
                 [](const kernel::Literal& x) {
                     return "(Lit " + nat(x.type.width) + " " + signedness(x.type.signedness) + " " + z(x.value) + ")";
                 },
                 [&](const kernel::Call& x) { return "(Call " + nat(x.callee.value) + " " + terms(x.arguments) + ")"; },
                 [&](const kernel::Prim& x) {
                     return "(Prim " + intop(x.op) + " " + nat(x.type.width) + " " + signedness(x.type.signedness) +
                            " " + terms(x.arguments) + ")";
                 },
                 [&](const kernel::Projection& x) {
                     if (x.arguments.size() != 1)
                         throw std::runtime_error("invalid projection arguments");
                     return "(Proj " + type(x.domain) + " " + nat(x.index) + " " + term(x.arguments.front()) + ")";
                 },
                 [&](const kernel::Element& x) {
                     if (x.arguments.size() != 2)
                         throw std::runtime_error("invalid element arguments");
                     return "(Elem " + type(x.domain) + " " + term(x.arguments[0]) + " " + term(x.arguments[1]) + ")";
                 },
                 [](const kernel::FloatLiteral& x) { return "(FLit " + format(x.format) + " " + nat(x.bits) + ")"; },
                 [&](const kernel::FloatPrim& x) {
                     return "(FPrim " + floatop(x.op) + " " + type(x.type) + " " + terms(x.arguments) + ")";
                 }},
        t.node);
}
std::string prop(const kernel::Proposition& p) {
    static_assert(std::variant_size_v<decltype(kernel::Proposition::node)> == 7,
                  "A new proposition former needs explicit Coq replay support");
    return std::visit(
        Overload{
            [](const kernel::Eq& x) { return "(PEq " + type(x.type) + " " + term(x.lhs) + " " + term(x.rhs) + ")"; },
            [](const kernel::Forall& x) { return "(PAll " + type(x.binder) + " " + prop(*x.body) + ")"; },
            [](const kernel::Implies& x) { return "(PImp " + prop(*x.premise) + " " + prop(*x.conclusion) + ")"; },
            [](const kernel::And& x) { return "(PAnd " + prop(*x.left) + " " + prop(*x.right) + ")"; },
            [](const kernel::Or& x) { return "(POr " + prop(*x.left) + " " + prop(*x.right) + ")"; },
            [](const kernel::Falsity&) { return std::string("PFalse"); },
            [](const kernel::Exists& x) { return "(PEx " + type(x.binder) + " " + prop(*x.body) + ")"; }},
        p.node);
}
std::string cert(const kernel::ArithmeticCertificate& c) {
    static_assert(std::variant_size_v<decltype(kernel::ArithmeticCertificate::node)> == 3,
                  "A new arithmetic certificate needs explicit Coq replay support");
    return std::visit(
        Overload{
            [](const kernel::FarkasSum& x) {
                return "(FarkasSum " +
                       array(x.multipliers,
                             [](const auto& pair) { return "(Pair " + nat(pair.first) + " " + z(pair.second) + ")"; }) +
                       ")";
            },
            [](const kernel::IntegerSplit& x) {
                return "(IntegerSplit " +
                       array(x.terms,
                             [](const auto& pair) { return "(Pair " + nat(pair.first) + " " + z(pair.second) + ")"; }) +
                       " " + z(x.constant) + " " + cert(*x.at_most_zero) + " " + cert(*x.at_least_one) + ")";
            },
            [](const kernel::DisjunctionCases& x) {
                return "(DisjunctionCases " + nat(x.disjunction) + " " + cert(*x.first) + " " + cert(*x.second) + ")";
            }},
        c.node);
}
std::string proof(const kernel::ProofTerm& p) {
    static_assert(std::variant_size_v<decltype(kernel::ProofTerm::node)> == 19,
                  "A new native proof rule needs explicit Coq replay support");
    return std::visit(
        Overload{
            [](const kernel::Reflexivity&) { return std::string("ERefl"); },
            [](const kernel::ForallIntroduction& x) { return "(EAllI " + type(x.binder) + " " + proof(*x.body) + ")"; },
            [](const kernel::ForallElimination& x) {
                return "(EAllE " + prop(*x.quantified) + " " + proof(*x.evidence) + " " + term(x.argument) + ")";
            },
            [](const kernel::Hypothesis& x) { return "(EHyp " + nat(x.index.value) + ")"; },
            [](const kernel::ImplicationIntroduction& x) {
                return "(EImpI " + prop(*x.premise) + " " + proof(*x.body) + ")";
            },
            [](const kernel::ImplicationElimination& x) {
                return "(EImpE " + prop(*x.implication) + " " + proof(*x.evidence) + " " + proof(*x.premise) + ")";
            },
            [](const kernel::EqualityElimination& x) {
                return "(EEqE " + type(x.type) + " " + term(x.lhs) + " " + term(x.rhs) + " " + prop(*x.motive) + " " +
                       proof(*x.equality) + " " + proof(*x.evidence) + ")";
            },
            [](const kernel::ConditionalElimination& x) {
                return "(ECond " + type(x.type) + " " + term(x.condition) + " " + term(x.when_true) + " " +
                       term(x.when_false) + " " + prop(*x.motive) + " " + proof(*x.true_case) + " " +
                       proof(*x.false_case) + ")";
            },
            [](const kernel::LinearArithmetic& x) {
                return "(ELin " +
                       array(x.facts,
                             [](const kernel::ArithmeticFact& f) {
                                 return "(Pair " + prop(f.proposition) + " " + proof(*f.evidence) + ")";
                             }) +
                       " " + cert(x.certificate) + ")";
            },
            [](const kernel::ConjunctionIntroduction& x) {
                return "(EAndI " + proof(*x.left) + " " + proof(*x.right) + ")";
            },
            [](const kernel::ConjunctionElimination& x) {
                return "(EAndE " + prop(*x.conjunction) + " " + proof(*x.evidence) + " " + boolean(x.right) + ")";
            },
            [](const kernel::DisjunctionIntroduction& x) {
                return "(EOrI " + proof(*x.evidence) + " " + boolean(x.right) + ")";
            },
            [](const kernel::DisjunctionElimination& x) {
                return "(EOrE " + prop(*x.disjunction) + " " + proof(*x.evidence) + " " + proof(*x.left_case) + " " +
                       proof(*x.right_case) + ")";
            },
            [](const kernel::FalsityElimination& x) { return "(EFalseE " + proof(*x.evidence) + ")"; },
            [](const kernel::UnsignedInduction& x) {
                return "(EInd " + type(x.binder) + " " + proof(*x.base) + " " + proof(*x.step) + ")";
            },
            [](const kernel::ExistentialIntroduction& x) {
                return "(EExI " + type(x.binder) + " " + term(x.witness) + " " + prop(*x.body) + " " +
                       proof(*x.evidence) + ")";
            },
            [](const kernel::ExistentialElimination& x) {
                return "(EExE " + prop(*x.existential) + " " + proof(*x.evidence) + " " + proof(*x.consequence) + ")";
            },
            [](const kernel::FloatFact& x) {
                return "(EFloat " + nat(x.row) + " " + array(x.types, [](const kernel::Type& t) { return type(t); }) +
                       ")";
            },
            [](const kernel::IntFact& x) {
                return "(EInt " + nat(x.row) + " " + array(x.types, [](const kernel::Type& t) { return type(t); }) +
                       ")";
            }},
        p.node);
}

std::string definition(const kernel::Definition& d) {
    return "(ReplayDefinition " + nat(d.id.value) + " " +
           array(d.parameters, [](const kernel::Type& t) { return type(t); }) + " " + type(d.result) + " " +
           term(d.body) + ")";
}
std::string constraint(const kernel::LinearConstraint& c) {
    return "(Constraint " +
           array(c.terms, [](const auto& pair) { return "(Pair " + nat(pair.first) + " " + z(pair.second) + ")"; }) +
           " " + z(c.constant) + ")";
}
void bound(const std::string& data) {
    if (data.size() > kMaxWireBytes)
        throw std::runtime_error("replay wire exceeds its byte limit");
}
} // namespace

std::string document_context(const artifact::EvidenceDocument& d) {
    std::string out = "(ReplayDocument ";
    append_wire(out, bytes(d.kernel));
    append_wire(out, " ");
    append_wire(out, bytes(d.core));
    append_wire(out, " (L");
    for (const auto& def : d.definitions) {
        append_wire(out, " ");
        append_wire(out, definition(def));
    }
    append_wire(out, ") (L");
    return out;
}

std::string document_obligation(const artifact::EvidenceObligation& o) {
    std::string out = "(ReplayObligation ";
    append_wire(out, bytes(o.id));
    append_wire(out, " ");
    append_wire(out, array(o.premises, [](const artifact::EvidencePremise& p) {
                    std::string premise = "(Pair ";
                    append_wire(premise, bytes(p.name));
                    append_wire(premise, " ");
                    append_wire(premise, prop(p.proposition));
                    append_wire(premise, ")");
                    return premise;
                }));
    append_wire(out, " ");
    append_wire(out, prop(o.goal));
    if (o.proof) {
        append_wire(out, " (Some ");
        append_wire(out, proof(*o.proof));
        append_wire(out, ")");
    } else {
        append_wire(out, " (Assumption ");
        append_wire(out, bytes(o.subject));
        append_wire(out, ")");
    }
    if (!o.schema.empty()) {
        append_wire(out, " (Schema ");
        append_wire(out, bytes(o.schema));
        append_wire(out, ")");
    }
    append_wire(out, ")");
    return out;
}

std::string document(const artifact::EvidenceDocument& d) {
    std::string out = document_context(d);
    for (const auto& o : d.obligations) {
        append_wire(out, " ");
        append_wire(out, document_obligation(o));
    }
    append_wire(out, "))\n");
    bound(out);
    return out;
}

std::string certificate(const kernel::ArithmeticSystem& system, const kernel::ArithmeticCertificate& c) {
    std::string out =
        "(CertificateCase " + nat(system.variables.size()) + " " + array(system.constraints, constraint) + " " +
        array(system.disjunctions,
              [](const auto& pair) { return "(Pair " + constraint(pair[0]) + " " + constraint(pair[1]) + ")"; }) +
        " " + cert(c) + ")\n";
    bound(out);
    return out;
}
std::string terms(const kernel::Context& context, const std::vector<kernel::Type>& locals, const kernel::Term& input,
                  const kernel::Proposition& proposition, const kernel::Term& argument, std::uint32_t cutoff,
                  const std::optional<kernel::Type>& typed, const std::optional<kernel::Term>& normal,
                  const kernel::Term& instantiated, const kernel::Proposition& instantiated_prop,
                  const kernel::Term& shifted, const kernel::Proposition& shifted_prop) {
    std::string out = "(TermCase " + array(context.definitions(), definition) + " " +
                      array(locals, [](const kernel::Type& t) { return type(t); }) + " " + term(input) + " " +
                      prop(proposition) + " " + term(argument) + " " + nat(cutoff) + " " +
                      (typed ? "(Some " + type(*typed) + ")" : "None") + " " +
                      (normal ? "(Some " + term(*normal) + ")" : "None") + " " + term(instantiated) + " " +
                      prop(instantiated_prop) + " " + term(shifted) + " " + prop(shifted_prop) + ")\n";
    bound(out);
    return out;
}

std::string type_case(const kernel::Type& t, bool supported) {
    std::string out = "(TypeCase " + type(t) + " " + boolean(supported) + ")\n";
    bound(out);
    return out;
}
std::string order_case(const kernel::Term& a, const kernel::Term& b, std::uint32_t order) {
    std::string out = "(OrderCase " + term(a) + " " + term(b) + " " + nat(order) + ")\n";
    bound(out);
    return out;
}
std::string normalization_case(const kernel::Context& context, const kernel::Term& input,
                               const std::optional<kernel::Term>& normal) {
    std::string out = "(NormalizationCase " + array(context.definitions(), definition) + " " + term(input) + " " +
                      (normal ? "(Some " + term(*normal) + ")" : "None") + ")\n";
    bound(out);
    return out;
}
std::string system_case(const kernel::Context& context, const std::vector<kernel::Type>& locals,
                        const std::vector<kernel::Proposition>& facts, const kernel::Proposition& goal,
                        const std::optional<kernel::ArithmeticSystem>& expected) {
    std::string result = "None";
    if (expected) {
        result =
            "(Some (System " + nat(expected->variables.size()) + " " + array(expected->constraints, constraint) + " " +
            array(expected->disjunctions,
                  [](const auto& pair) { return "(Pair " + constraint(pair[0]) + " " + constraint(pair[1]) + ")"; }) +
            "))";
    }
    std::string out = "(SystemCase " + array(context.definitions(), definition) + " " +
                      array(locals, [](const kernel::Type& t) { return type(t); }) + " " + array(facts, prop) + " " +
                      prop(goal) + " " + result + ")\n";
    bound(out);
    return out;
}
} // namespace cppl::replay
