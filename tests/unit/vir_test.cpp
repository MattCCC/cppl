// The Verification IR is typed, identified by content rather than by address,
// and carries provenance on every node (ARCHITECTURE.md 17).

#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <variant>

namespace {

using cppl::vir::Binary;
using cppl::vir::BinaryOp;
using cppl::vir::Call;
using cppl::vir::Expr;
using cppl::vir::ExprId;
using cppl::vir::Function;
using cppl::vir::FunctionId;
using cppl::vir::IntLiteral;
using cppl::vir::Law;
using cppl::vir::LawId;
using cppl::vir::Module;
using cppl::vir::Parameter;
using cppl::vir::ParameterRef;
using cppl::vir::Purity;
using cppl::vir::SymbolId;
using cppl::vir::Type;

Expr parameter(std::uint32_t index, std::string name, std::uint32_t id) {
    Expr expr;
    expr.id = ExprId{id};
    expr.type = Type::integer(32, true);
    expr.provenance.range.begin = cppl::source::SourceLocation{"main.cpp", 7, 5};
    expr.node = ParameterRef{index, std::move(name)};
    return expr;
}

Expr call(SymbolId callee, std::string name, Expr argument, std::uint32_t id) {
    Expr expr;
    expr.id = ExprId{id};
    expr.type = Type::integer(32, true);
    expr.provenance.range.begin = cppl::source::SourceLocation{"main.cpp", 7, 13};
    expr.node = Call{std::move(callee), std::move(name), {std::move(argument)}};
    return expr;
}

} // namespace

namespace {
namespace v = cppl::vir;

Expr value(Type type, auto node) {
    Expr expression;
    expression.type = std::move(type);
    expression.provenance.range.begin = {"tree.cpp", 11, 3};
    expression.node = std::move(node);
    return expression;
}

Expr test_value() {
    return value(Type::boolean(), IntLiteral{1});
}

Module body_of(Expr expression) {
    Module module;
    auto& function = module.functions.emplace_back();
    function.parameters = {{"x", Type::integer(32, true)}};
    function.result = expression.type;
    function.returned_value = std::move(expression);
    function.symbol = SymbolId{"fn"};
    return module;
}

bool valid(const Expr& expression) {
    return !v::check_structure(body_of(expression));
}

} // namespace

// SPEC: VERIFIED-037. The storage witness is distinct from nullness.
CPPL_TEST(vir_local_address_requires_a_direct_place_and_nonnull_projection) {
    auto pointer = Type::value();
    pointer.representation.kind = cppl::source::RepresentationKind::Pointer;
    std::get<v::ValueType>(pointer.node).projections.push_back(Type::boolean());
    const auto flag = value(Type::boolean(), IntLiteral{0});
    const auto integer = Type::integer(32, false);
    v::Place local;
    local.root.id = 3;
    const auto address = [&] {
        return value(pointer, v::Aggregate{{flag, value(integer, v::PlaceRef{5, local})}});
    };
    const auto good = address();
    CPPL_CHECK(valid(good));
    const auto* witness = v::addressed_local(good);
    CPPL_CHECK(witness != nullptr);
    CPPL_CHECK(witness->version == 5);
    CPPL_CHECK(witness->place == local);
    CPPL_CHECK(!v::addressed_local(value(pointer, v::Aggregate{{flag}})));
    CPPL_CHECK(!valid(value(pointer, v::Aggregate{{flag, parameter(0, "x", 1)}})));
    CPPL_CHECK(!valid(value(pointer, v::Aggregate{{test_value(), value(integer, v::PlaceRef{5, local})}})));
    CPPL_CHECK(!valid(value(pointer, v::Aggregate{{value(integer, v::PlaceRef{5, local}), flag}})));
    local.root.kind = v::PlaceRoot::Kind::Parameter;
    CPPL_CHECK(!valid(address()));
    local.root.kind = v::PlaceRoot::Kind::Deref;
    CPPL_CHECK(!valid(address()));
    local.root.kind = v::PlaceRoot::Kind::Local;
    local.root.version = 2;
    CPPL_CHECK(!valid(address()));
    local.root.version = 0;
    local.path.emplace_back();
    CPPL_CHECK(!valid(address()));
}

// SPEC: VERIFIED-001, ARITH-005, ARITH-006, FLOAT-002.
CPPL_TEST(vir_checks_operand_and_type_shapes_in_nested_values) {
    const auto x = parameter(0, "x", 1);
    auto record = Type::value();
    std::get<v::ValueType>(record.node).projections.push_back(x.type);
    const auto formed = value(record, v::Aggregate{{x}});
    CPPL_CHECK(valid(formed));
    CPPL_CHECK(!valid(value(record, v::Aggregate{})));
    CPPL_CHECK(valid(value(x.type, v::Projection{0, {formed}})));
    CPPL_CHECK(!valid(value(x.type, v::Projection{1, {formed}})));
    CPPL_CHECK(!valid(value(x.type, v::Projection{0, {}})));
    CPPL_CHECK(!valid(value(record, v::Aggregate{{value(Type::integer(65, false), IntLiteral{})}})));
    std::get<v::ValueType>(record.node).projections.front() = Type::floating(80);
    CPPL_CHECK(!valid(value(record, v::Aggregate{{x}})));
    CPPL_CHECK(valid(value(x.type, Binary{BinaryOp::Add, {x, x}})));
    CPPL_CHECK(!valid(value(x.type, Binary{BinaryOp::Add, {x}})));
    CPPL_CHECK(!valid(value(x.type, Binary{BinaryOp::Add, {x, x}, true})));
    CPPL_CHECK(valid(value(x.type, Binary{BinaryOp::ShiftLeft, {x, x}, true})));
    const auto unknown = std::bit_cast<BinaryOp>(std::uint8_t{255});
    CPPL_CHECK(!valid(value(x.type, Binary{unknown, {x, x}})));
    const auto fp = Type::floating(64);
    const auto literal = value(fp, v::Floating{});
    CPPL_CHECK(valid(value(fp, v::Floating{v::Floating::Op::Neg, 0, {literal}})));
    CPPL_CHECK(!valid(value(fp, v::Floating{v::Floating::Op::Neg, 0, {literal, literal}})));
    CPPL_CHECK(!valid(value(fp, v::Floating{v::Floating::Op::Mul, 0, {literal}})));
    CPPL_CHECK(!valid(value(fp, v::Floating{v::Floating::Op::Literal, 0, {literal}})));
    CPPL_CHECK(!valid(value(x.type, v::EntryValue{})));
    CPPL_CHECK(!valid(value(x.type, v::Conversion{})));
    CPPL_CHECK(!valid(value(x.type, v::Minus{})));
    CPPL_CHECK(!valid(value(x.type, v::Element{{x}})));
}

// SPEC: CONTRACT-001, CONTRACT-002, VERIFIED-037, VERIFIED-044, TRUSTED-003.
CPPL_TEST(vir_rechecks_every_redeclaration_effect_and_capability_channel) {
    const auto x = parameter(0, "x", 1);
    auto module = body_of(x);
    auto& fn = module.functions.front();
    auto& stated = fn.contract.emplace();
    stated.postcondition = test_value();
    auto& capability = stated.capabilities.emplace_back();
    capability.origin = v::CapabilityOrigin::Contract;
    capability.place.root.kind = v::PlaceRoot::Kind::Parameter;
    capability.location = {"header.hpp", 6, 8};
    fn.redeclared_contracts.push_back(stated);
    CPPL_CHECK(!v::check_structure(module));
    auto& later = fn.redeclared_contracts.front();
    auto& cap = later.capabilities.front();
    cap.trusted_law = "device";
    const auto rejected = v::check_structure(module);
    CPPL_CHECK(rejected.has_value());
    CPPL_CHECK_EQ(rejected->location, capability.location);
    cap.trusted_law.clear();
    cap.origin = v::CapabilityOrigin::TrustedLaw;
    CPPL_CHECK(v::check_structure(module).has_value());
    cap.origin = v::CapabilityOrigin::Contract;
    cap.kind = std::bit_cast<v::CapabilityKind>(std::uint8_t{255});
    CPPL_CHECK(v::check_structure(module).has_value());
    cap.kind = v::CapabilityKind::Writable;
    cap.extent.push_back(value(x.type, v::EntryValue{}));
    CPPL_CHECK(v::check_structure(module).has_value());
    cap.extent.clear();
    later.measures.push_back(value(x.type, v::Conversion{}));
    CPPL_CHECK(v::check_structure(module).has_value());
    later.measures.clear();
    later.preconditions.push_back(x);
    CPPL_CHECK(v::check_structure(module).has_value());
    later.preconditions.clear();
    later.postcondition = x;
    CPPL_CHECK(v::check_structure(module).has_value());
    later.postcondition = test_value();
    CPPL_CHECK(!v::check_structure(module));
    fn.contract.reset();
    CPPL_CHECK(v::check_structure(module).has_value());

    auto applied = call(SymbolId{"target"}, "target", x, 2);
    auto& effect = std::get<Call>(applied.node).effects.emplace_back();
    effect.declared = x.type;
    CPPL_CHECK(valid(applied));
    effect.argument = 1;
    CPPL_CHECK(!valid(applied));
    effect.argument = 0;
    effect.declared = Type::integer(129, false);
    CPPL_CHECK(!valid(applied));
}

// SPEC: VERIFIED-001, LOOP-002, UNSAFE-003, CASE-018, DEFINEDBEHAVIOR-010.
CPPL_TEST(vir_retains_each_continuation_and_loop_component) {
    const auto x = parameter(0, "x", 1);
    const auto test = test_value();
    const auto returned = value(x.type, v::ReturnState{{x, x}});
    const auto thrown = value(x.type, v::ExceptionalExit{});
    const auto either = value(x.type, v::ExceptionalEdge{{returned, thrown}});
    const auto invalid = value(x.type, v::UnsafeRegion{});
    const auto condition = [&](const Expr& left, const Expr& right) {
        return value(x.type, v::Conditional{{test, left, right}});
    };
    CPPL_CHECK(valid(condition(either, value(x.type, v::UnsafeRegion{{returned}}))));
    CPPL_CHECK(!valid(condition(either, invalid)));
    CPPL_CHECK(!valid(condition(invalid, either)));
    CPPL_CHECK(!valid(value(x.type, v::ExceptionalEdge{{returned}})));
    CPPL_CHECK(!valid(value(x.type, v::ExceptionalExit{{x, x}})));
    CPPL_CHECK(!valid(value(x.type, v::Conditional{{test, x}})));
    CPPL_CHECK(!valid(value(x.type, v::Conditional{{x, x, x}})));
    CPPL_CHECK(!valid(value(x.type, v::ReturnState{{x}})));
    CPPL_CHECK(!valid(value(x.type, v::ElementBound{{}, {x, returned}})));
    CPPL_CHECK(!valid(value(x.type, v::ElementBound{{invalid}, {x, returned}})));
    CPPL_CHECK(!valid(value(x.type, v::InitializedRead{{x, x}})));
    CPPL_CHECK(!valid(value(x.type, v::PlaceVersion{.operands = {x}})));
    CPPL_CHECK(!valid(value(x.type, v::UnknownVersion{})));
    v::CaseSplit split;
    split.product = true;
    split.arms.emplace_back();
    split.operands = {x, returned};
    CPPL_CHECK(valid(value(x.type, split)));
    split.discriminators = 1;
    CPPL_CHECK(!valid(value(x.type, split)));
    v::Loop loop{1, {2}, {{}}, 1, 1, {x, test, x, either}};
    CPPL_CHECK(valid(value(x.type, loop)));
    ++loop.measures;
    CPPL_CHECK(!valid(value(x.type, loop)));
    --loop.measures;
    loop.invariants = std::uint32_t{0xffffffffU};
    CPPL_CHECK(!valid(value(x.type, loop)));
    loop.invariants = 1;
    loop.places.clear();
    CPPL_CHECK(!valid(value(x.type, loop)));
}

// SPEC: FORALL-001, PROOF-002, TRUSTED-002, VERIFIED-003.
CPPL_TEST(vir_checks_inner_proof_steps_and_declaration_identities) {
    const auto predicate = test_value();
    const auto prop = Type::proposition();
    const auto integer = Type::integer(32, true);
    const auto invalid = value(prop, v::Universal{{integer}, {}});
    const auto either = value(prop, v::Implication{{predicate, predicate}});
    const auto good = value(prop, v::Universal{{integer}, {either}});
    CPPL_CHECK(valid(good));
    CPPL_CHECK(!valid(invalid));
    CPPL_CHECK(!valid(value(prop, v::Universal{{}, {either}})));
    CPPL_CHECK(!valid(value(prop, v::Existential{{prop}, {either}})));
    CPPL_CHECK(!valid(value(prop, v::Implication{{predicate}})));
    CPPL_CHECK(!valid(value(prop, v::Connective{v::Connective::Kind::Conjunction, {predicate, invalid}})));
    CPPL_CHECK(!valid(value(prop, v::FormalEquality{integer, {}})));

    Module module;
    auto& law = module.laws.emplace_back();
    law.proposition = good;
    law.trusted = true;
    auto& proof = module.proofs.emplace_back();
    proof.proposition = good;
    v::CasesStep cases;
    cases.subject = predicate;
    auto& arm = cases.arms.emplace_back();
    v::LetStep let;
    let.proposition = either;
    let.body.push_back({v::AssumeStep{"h", invalid}, {}});
    arm.steps.push_back({let, {}});
    proof.steps.push_back({cases, {}});
    CPPL_CHECK(v::check_structure(module).has_value());
    proof.steps.clear();
    CPPL_CHECK(!v::check_structure(module));
    law.premise = invalid;
    CPPL_CHECK(v::check_structure(module).has_value());
    law.premise.reset();
    module.laws.push_back(law);
    CPPL_CHECK(v::check_structure(module).has_value());
    module.laws.back().id = LawId{1};
    CPPL_CHECK(!v::check_structure(module));
    module.proofs.push_back(proof);
    CPPL_CHECK(v::check_structure(module).has_value());
    module.proofs.back().id = v::ProofId{1};
    CPPL_CHECK(!v::check_structure(module));
    module.refinements.emplace_back().predicate = value(integer, IntLiteral{1});
    CPPL_CHECK(v::check_structure(module).has_value());
}

CPPL_TEST(vir_nodes_carry_their_source_position) {
    const Expr expr = parameter(0, "x", 1);

    CPPL_CHECK_EQ(expr.provenance.range.begin.file, std::string("main.cpp"));
    CPPL_CHECK_EQ(expr.provenance.range.begin.line, 7u);
    CPPL_CHECK_EQ(expr.provenance.range.begin.column, 5u);
}

CPPL_TEST(identity_is_content_not_address) {
    const Expr first = parameter(0, "x", 1);
    const Expr second = parameter(0, "x", 1);

    CPPL_CHECK(&first != &second);
    CPPL_CHECK(first == second);

    const Expr other = parameter(1, "y", 1);
    CPPL_CHECK(!(first == other));
}

CPPL_TEST(symbols_identify_functions_across_structures) {
    Module module;

    Function function;
    function.id = FunctionId{0};
    function.symbol = SymbolId{"c:@F@identity#I#"};
    function.qualified_name = "identity";
    function.parameters = {Parameter{"x", Type::integer(32, true)}};
    function.result = Type::integer(32, true);
    function.purity = Purity::Pure;
    function.returned_value = parameter(0, "x", 1);
    module.functions.push_back(std::move(function));

    CPPL_CHECK(module.find(SymbolId{"c:@F@identity#I#"}) != nullptr);
    CPPL_CHECK(module.find(SymbolId{"c:@F@other#I#"}) == nullptr);
    CPPL_CHECK(module.find(SymbolId{"c:@F@identity#I#"})->purity == Purity::Pure);
}

CPPL_TEST(operators_are_typed_variants_not_text) {
    Expr equality;
    equality.id = ExprId{4};
    equality.type = Type::boolean();
    equality.node =
        Binary{BinaryOp::Equal,
               {call(SymbolId{"c:@F@identity#I#"}, "identity", parameter(0, "x", 1), 2), parameter(0, "x", 3)}};

    CPPL_CHECK(equality.type.is_boolean());
    CPPL_CHECK(std::get<Binary>(equality.node).op == BinaryOp::Equal);
    CPPL_CHECK_EQ(cppl::vir::describe(equality), std::string("(identity(x) == x)"));
}

CPPL_TEST(a_law_quantifies_over_its_parameters) {
    Law law;
    law.id = LawId{0};
    law.name = "identity_returns_input";
    law.parameters = {Parameter{"x", Type::integer(32, true)}};
    law.proposition = parameter(0, "x", 1);
    law.range.begin = cppl::source::SourceLocation{"main.cpp", 6, 5};

    CPPL_CHECK_EQ(law.parameters.size(), std::size_t{1});
    CPPL_CHECK_EQ(law.parameters[0].name, std::string("x"));
    CPPL_CHECK(law.parameters[0].type.is_integer());
    CPPL_CHECK_EQ(law.parameters[0].type.integer_type().width, std::uint16_t{32});
    CPPL_CHECK_EQ(law.range.begin.line, 6u);
}

CPPL_TEST(integer_types_record_width_and_signedness) {
    CPPL_CHECK_EQ(cppl::vir::describe(Type::integer(32, true)), std::string("i32"));
    CPPL_CHECK_EQ(cppl::vir::describe(Type::integer(64, false)), std::string("u64"));
    CPPL_CHECK_EQ(cppl::vir::describe(Type::boolean()), std::string("bool"));
    CPPL_CHECK(!(Type::integer(32, true) == Type::integer(32, false)));
}
