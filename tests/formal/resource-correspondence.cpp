// M5/M6 differential boundaries. Only the test producer invokes native code;
// the private wire carries the observation, never a premise for acceptance.
#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "wire.hpp"

#include <cstddef>
#include <cstdint>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace a = cppl::artifact;
namespace r = cppl::replay;
namespace fs = std::filesystem;

namespace {
const k::IntType u8{8, k::Signedness::Unsigned};
const k::Type U8 = k::Type::integer(8, k::Signedness::Unsigned);
const k::Type Z = k::Type::integer(0, k::Signedness::Signed);

void require(bool ok, std::string_view message) {
    if (!ok)
        throw std::runtime_error(std::string(message));
}
void write(const fs::path& path, std::string_view bytes) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    out.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
    out.close();
    require(static_cast<bool>(out), "cannot write boundary case");
}
struct Cases {
    fs::path dir;
    std::size_t count = 0;
    void add(std::string_view name, std::string_view wire, std::string_view expected = "MATCH\n") {
        const auto base = dir / (std::to_string(count++) + "-" + std::string(name));
        write(base.string() + ".wire", wire);
        write(base.string() + ".expected", expected);
    }
};
k::Term variable(std::uint32_t i) {
    return k::Term::variable(k::VarIndex{i});
}
k::Term lit(k::IntType T, k::Wide n) {
    return k::Term::literal(T, n);
}
k::Term bin(k::PrimOp op, k::IntType T, k::Term x, k::Term y) {
    return k::Term::primitive(op, T, {std::move(x), std::move(y)});
}
k::Term fold(k::PrimOp op, k::IntType T, std::vector<k::Term> terms) {
    require(!terms.empty(), "empty fold");
    while (terms.size() > 1) {
        std::vector<k::Term> next;
        for (std::size_t i = 0; i < terms.size(); i += 2) {
            if (i + 1 == terms.size())
                next.push_back(std::move(terms[i]));
            else
                next.push_back(bin(op, T, std::move(terms[i]), std::move(terms[i + 1])));
        }
        terms = std::move(next);
    }
    return std::move(terms.front());
}
a::EvidenceDocument document(const k::Context& context, const k::Proposition& p, const k::ProofTerm& e) {
    a::EvidenceDocument d;
    d.kernel = k::kKernelVersion;
    d.core = k::kFormalCoreVersion;
    d.definitions = context.definitions();
    a::EvidenceObligation o;
    o.id = "boundary";
    o.origin = "resource correspondence";
    o.subject = "boundary";
    o.location = {"boundary.cpp", 1, 1};
    o.goal = p;
    o.proof = e;
    d.obligations.push_back(std::move(o));
    return d;
}
void proof_case_in(Cases& c, const std::string& name, const k::Context& context, const k::Proposition& p,
                   const k::ProofTerm& e) {
    const bool accepted = k::check(context, p, e, k::CoreLimits{}).has_value();
    c.add(name, r::document(document(context, p, e)), accepted ? "PROVEN 0\nCOMPLETE 1\n" : "REJECTED 0\nCOMPLETE 1\n");
}
void proof_case(Cases& c, const std::string& name, const k::Proposition& p, const k::ProofTerm& e) {
    proof_case_in(c, name, k::Context{}, p, e);
}
// Check the real ERefl judgment under binders, not only the normalizer probe.
void closed_reflexivity(Cases& c, const std::string& name, const k::Context& context, const k::Type& type,
                        const k::Term& t, unsigned binders) {
    auto p = k::Proposition::equality(type, t, t);
    auto e = k::ProofTerm::reflexivity();
    for (unsigned i = 0; i < binders; ++i) {
        p = k::Proposition::for_all(type, std::move(p));
        e = k::ProofTerm::forall_introduction(type, std::move(e));
    }
    proof_case_in(c, name, context, p, e);
}
void type_case(Cases& c, const std::string& name, const k::Type& t, bool wanted) {
    const bool supported = k::is_supported(t);
    require(supported == wanted, "native type boundary changed");
    c.add(name, r::type_case(t, supported));
    // Exercise the real document admission path too, not only the probe.
    a::EvidenceDocument d;
    d.kernel = k::kKernelVersion;
    d.core = k::kFormalCoreVersion;
    k::Definition def{k::DefId{0}, "boundary", {t}, U8, lit(u8, 1)};
    k::Context context;
    const bool admitted = context.define(def).has_value();
    require(admitted == supported, "native definition type admission disagrees");
    d.definitions.push_back(std::move(def));
    c.add(name + "-admission", r::document(d), admitted ? "COMPLETE 0\n" : "REFUSED\n");
}
void policy(Cases& c) {
    for (const unsigned n : {0U, 1U, 4095U, 4096U, 4097U})
        type_case(c, "nominal-bytes-" + std::to_string(n), k::Type::value(std::string(n, 'a')), n > 0 && n <= 4096);
    for (const unsigned n : {255U, 256U, 257U})
        type_case(c, "observations-" + std::to_string(n), k::Type::value("T", std::vector<k::Type>(n, U8)), n <= 256);
    for (const unsigned n : {63U, 64U, 65U}) {
        auto t = U8;
        for (unsigned i = 0; i < n; ++i)
            t = k::Type::indexed(std::move(t), 1);
        type_case(c, "type-depth-" + std::to_string(n), t, n <= 64);
    }
    for (const unsigned n : {4095U, 4096U, 4097U}) {
        std::vector<k::Type> branches;
        unsigned left = n - 17;
        for (unsigned i = 0; i < 16; ++i) {
            const unsigned take = left < 256 ? left : 256;
            branches.push_back(k::Type::value("branch", std::vector<k::Type>(take, U8)));
            left -= take;
        }
        require(left == 0, "bad node-count fixture");
        type_case(c, "type-nodes-" + std::to_string(n), k::Type::value("root", std::move(branches)), n <= 4096);
    }
    // Test the structural refusal independently of native normalization.
    for (const unsigned n : {511U, 512U, 513U}) {
        auto p = k::Proposition::equality(U8, lit(u8, 1), lit(u8, 1));
        auto e = k::ProofTerm::reflexivity();
        for (unsigned i = 0; i < n; ++i) {
            p = k::Proposition::for_all(U8, std::move(p));
            e = k::ProofTerm::forall_introduction(U8, std::move(e));
        }
        proof_case(c, "proposition-and-proof-depth-" + std::to_string(n), p, e);
        proof_case(c, "proposition-depth-alone-" + std::to_string(n), k::Proposition::implication(p, p),
                   k::ProofTerm::implication_introduction(p, k::ProofTerm::hypothesis(k::HypothesisIndex{0})));
        auto false_proof = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        for (unsigned i = 1; i < n; ++i)
            false_proof = k::ProofTerm::falsity_elimination(std::move(false_proof));
        proof_case(c, "proof-depth-alone-" + std::to_string(n),
                   k::Proposition::implication(k::Proposition::falsity(), k::Proposition::falsity()),
                   k::ProofTerm::implication_introduction(k::Proposition::falsity(), std::move(false_proof)));
        auto t = lit(k::kBoolean, 1);
        for (unsigned i = 0; i < n; ++i)
            t = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {std::move(t)});
        proof_case(c, "term-depth-" + std::to_string(n),
                   k::Proposition::equality(k::Type::integer(1, k::Signedness::Unsigned), t, t),
                   k::ProofTerm::reflexivity());
    }
    // The canonical format has its own lower depth cap. Find the exact
    // transition using the real reader; never assume that AST and wire depth
    // have the same unit. Both adjacent inputs must be valid native proofs.
    k::Context context;
    auto p = k::Proposition::equality(U8, lit(u8, 1), lit(u8, 1));
    auto e = k::ProofTerm::reflexivity();
    std::string last;
    bool crossed = false;
    for (unsigned depth = 0; depth <= 512; ++depth) {
        require(k::check(context, p, e, k::CoreLimits{}).has_value(), "native proof refused before canonical boundary");
        auto d = document(context, p, e);
        auto bytes = a::write_evidence(d);
        if (!a::read_evidence(bytes)) {
            require(!last.empty() && depth > 1, "canonical reader refused shallow proof");
            write(c.dir / "last-representable.evidence", last);
            write(c.dir / "first-unrepresentable.evidence", bytes);
            write(c.dir / "first-unrepresentable.wire", r::document(d));
            write(c.dir / "first-unrepresentable.expected", "PROVEN 0\nCOMPLETE 1\n");
            crossed = true;
            break;
        }
        last = std::move(bytes);
        p = k::Proposition::for_all(U8, std::move(p));
        e = k::ProofTerm::forall_introduction(U8, std::move(e));
    }
    require(crossed, "canonical-depth transition not exercised");
    auto d = document(context, k::Proposition::equality(U8, lit(u8, 1), lit(u8, 1)), k::ProofTerm::reflexivity());
    const auto inventory = a::replay_inventory(d);
    auto mutated = d;
    mutated.obligations.clear();
    require(a::replay_inventory(mutated) != inventory, "inventory lost obligation count");
    mutated = d;
    mutated.obligations[0].goal = k::Proposition::equality(U8, lit(u8, 2), lit(u8, 2));
    require(a::replay_inventory(mutated) != inventory, "inventory lost goal");
    mutated = d;
    mutated.obligations[0].proof.reset();
    require(a::replay_inventory(mutated) != inventory, "inventory lost trust status");
    mutated = d;
    mutated.obligations[0].strategy = "alternative strategy";
    require(a::replay_inventory(mutated) == inventory, "inventory accidentally binds a strategy");
    d.obligations[0].premises = {{"one", p}, {"two", p}};
    mutated = d;
    std::swap(mutated.obligations[0].premises[0], mutated.obligations[0].premises[1]);
    require(a::replay_inventory(mutated) != a::replay_inventory(d), "inventory lost premise order");
    mutated = d;
    mutated.obligations[0].premises[0].proposition = k::Proposition::falsity();
    require(a::replay_inventory(mutated) != a::replay_inventory(d), "inventory lost premise proposition");
}
void normal_case(Cases& c, const std::string& name, const k::Context& context, const k::Term& t) {
    const auto native = k::normalize(context, t, k::CoreLimits{});
    c.add(name, r::normalization_case(context, t, native ? std::optional<k::Term>(*native) : std::nullopt));
}
void order_case(Cases& c, const std::string& name, const k::Term& x, const k::Term& y) {
    const auto order = k::compare(x, y);
    c.add(name, r::order_case(x, y, order < 0 ? 0U : order == 0 ? 1U : 2U));
}
void system_case(Cases& c, const std::string& name, const std::vector<k::Type>& locals,
                 const std::vector<k::Proposition>& facts, const k::Proposition& goal) {
    k::Context context;
    const auto native = k::arithmetic_system(context, facts, goal, k::CoreLimits{}, locals);
    c.add(name, r::system_case(context, locals, facts, goal,
                               native ? std::optional<k::ArithmeticSystem>(*native) : std::nullopt));
}
void correspondence(Cases& c) {
    k::Context context;
    // A mathematical product above signed Wide is a successful false Fits
    // result, not a refusal to normalize. Check both differential entry paths.
    const k::IntType u64{64, k::Signedness::Unsigned};
    const k::Wide maximum = (k::Wide{1} << 64) - 1;
    struct FitsCase {
        std::string name;
        k::Wide rhs;
        bool wanted;
    };
    for (const auto& [name, rhs, wanted] : std::vector<FitsCase>{{"wide-product-overflow", maximum, false},
                                                                 {"wide-product-fits", 1, true},
                                                                 {"wide-product-not-fits", 2, false}}) {
        const auto t = bin(k::PrimOp::MulFits, u64, lit(u64, maximum), lit(u64, rhs));
        const auto normal = k::normalize(context, t, k::CoreLimits{});
        require(normal.has_value() && *normal == lit(k::kBoolean, wanted ? 1 : 0), "native Fits boundary changed");
        c.add(name, r::normalization_case(context, t, std::optional<k::Term>(*normal)));
        const auto p = k::Proposition::equality(k::Type::integer(1, k::Signedness::Unsigned), t, *normal);
        proof_case(c, name + "-proof", p, k::ProofTerm::reflexivity());
        const auto a = lit(u8, 0);
        const std::optional<k::Type> typed{k::Type::integer(1, k::Signedness::Unsigned)};
        c.add(name + "-term",
              r::terms(context, {}, t, p, a, 0, typed, std::optional<k::Term>(*normal), k::instantiate(t, a),
                       k::instantiate(p, a), k::shift(t, 1, 0), k::shift(p, 1, 0)));
    }
    for (const unsigned n : {255U, 256U, 257U}) {
        std::vector<k::Term> ts;
        for (unsigned i = 0; i < n; ++i)
            ts.push_back(variable(i));
        auto t = fold(k::PrimOp::AddWrap, u8, std::move(ts));
        normal_case(c, "polynomial-terms-" + std::to_string(n), context, t);
        closed_reflexivity(c, "proof-polynomial-terms-" + std::to_string(n), context, U8, t, n);
        normal_case(c, "polynomial-before-cancellation-" + std::to_string(n), context,
                    bin(k::PrimOp::SubWrap, u8, t, t));
    }
    for (const unsigned n : {63U, 64U, 65U}) {
        auto t = fold(k::PrimOp::MulWrap, u8, std::vector<k::Term>(n, variable(0)));
        normal_case(c, "monomial-degree-" + std::to_string(n), context, t);
        closed_reflexivity(c, "proof-monomial-degree-" + std::to_string(n), context, U8, t, 1);
        normal_case(c, "monomial-before-zero-" + std::to_string(n), context,
                    bin(k::PrimOp::MulWrap, u8, t, lit(u8, 0)));
    }
    // Tiny source, large unfolding cost; compare actual default budget
    // outcomes. The step-count schedule is owned by the shared M7 model.
    k::Context expansion;
    bool accepted = false, refused = false;
    for (std::uint32_t i = 0; i <= 19; ++i) {
        const auto previous = k::Term::call(k::DefId{i == 0 ? 0 : i - 1}, {});
        auto body = i == 0 ? lit(u8, 1) : bin(k::PrimOp::AddWrap, u8, previous, previous);
        require(expansion.define({k::DefId{i}, "expand", {}, U8, std::move(body)}).has_value(),
                "invalid unfolding fixture");
        if (i >= 16) {
            const auto term = k::Term::call(k::DefId{i}, {});
            const auto native = k::normalize(expansion, term, k::CoreLimits{});
            accepted = accepted || native.has_value();
            refused = refused || !native.has_value();
            c.add("normalization-steps-" + std::to_string(i),
                  r::normalization_case(expansion, term, native ? std::optional<k::Term>(*native) : std::nullopt));
            closed_reflexivity(c, "proof-normalization-steps-" + std::to_string(i), expansion, U8, term, 0);
            if (accepted && refused)
                break;
        }
    }
    require(accepted && refused, "native unfolding budget boundary not exercised");
    const k::IntType s8{8, k::Signedness::Signed};
    const auto projA = k::Term::project(k::Type::value("A", {U8}), 0, variable(0));
    const auto projB = k::Term::project(k::Type::value("B", {U8}), 0, variable(0));
    const auto elemA = k::Term::element(k::Type::indexed(U8, 2), variable(0), lit(u8, 0));
    const auto elemB = k::Term::element(k::Type::indexed(U8, 3), variable(0), lit(u8, 0));
    const auto f32 =
        k::Term::float_primitive(k::FloatOp::FOfInt, k::Type::floating(k::FloatFormat::Binary32), {variable(0)});
    const auto f64 =
        k::Term::float_primitive(k::FloatOp::FOfInt, k::Type::floating(k::FloatFormat::Binary64), {variable(0)});
    const std::vector<k::Term> terms{variable(0), variable(1), lit(s8, 0), lit(u8, 0), lit(u8, 1), projA,
                                     projB,       elemA,       elemB,      f32,        f64};
    for (std::size_t i = 0; i < terms.size(); ++i)
        for (std::size_t j = 0; j < terms.size(); ++j)
            order_case(c, "order-" + std::to_string(i) + "-" + std::to_string(j), terms[i], terms[j]);
    const auto max = k::kUnboundedMagnitude;
    const auto z = k::kMathInteger;
    const auto x = variable(0);
    normal_case(c, "z-product-overflow", context, bin(k::PrimOp::MulWrap, z, lit(z, max), lit(z, 2)));
    normal_case(c, "z-overflow-before-cancellation", context,
                bin(k::PrimOp::SubWrap, z, bin(k::PrimOp::AddWrap, z, lit(z, max), lit(z, 1)), lit(z, 1)));
    {
        const auto t = bin(k::PrimOp::MulWrap, z, lit(z, max), lit(z, 2));
        require(!k::normalize(context, t, k::CoreLimits{}).has_value(), "native overflow must refuse normalization");
        closed_reflexivity(c, "proof-z-product-overflow", context, Z, t, 0);
        const auto p = k::Proposition::equality(Z, t, t);
        const auto a = lit(u8, 0);
        c.add("z-product-overflow-term",
              r::terms(context, {}, t, p, a, 0, std::optional<k::Type>(Z), std::nullopt, k::instantiate(t, a),
                       k::instantiate(p, a), k::shift(t, 1, 0), k::shift(p, 1, 0)));
    }
    const auto lhs = bin(k::PrimOp::MulWrap, z, lit(z, max), x);
    const auto rhs = bin(k::PrimOp::MulWrap, z, lit(z, -max), x);
    system_case(c, "builder-overflow-coefficients", {Z}, {k::Proposition::equality(Z, lhs, rhs)},
                k::Proposition::falsity());
    system_case(c, "builder-overflow-constants", {}, {k::Proposition::equality(Z, lit(z, max), lit(z, -max))},
                k::Proposition::falsity());
    system_case(c, "builder-order-and-rows", {U8, U8}, {k::Proposition::equality(U8, variable(0), lit(u8, 1))},
                k::Proposition::equality(U8, bin(k::PrimOp::AddWrap, u8, variable(0), variable(1)), variable(1)));
    for (const unsigned n : {255U, 256U, 257U})
        system_case(c, "builder-facts-" + std::to_string(n), {U8},
                    std::vector<k::Proposition>(n, k::Proposition::equality(U8, variable(0), lit(u8, 1))),
                    k::Proposition::falsity());
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 3)
        return 2;
    try {
        Cases cases{fs::path(argv[2])};
        fs::create_directories(cases.dir);
        const std::string_view mode(argv[1]);
        if (mode == "policy")
            policy(cases);
        else if (mode == "correspondence")
            correspondence(cases);
        else
            return 2;
        require(cases.count > 0, "no native cases generated");
        std::cout << cases.count << " native boundary observations\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
