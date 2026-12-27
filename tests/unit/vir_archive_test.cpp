// SPEC: VERIFIED-001, VERIFIED-003, VERIFIED-037, VERIFIED-044, TRUSTED-003,
// UNSAFE-003, LOOP-002, PROOF-002, FORALL-001, TU-004
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/archive.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace {
namespace v = cppl::vir;
namespace s = cppl::source;
constexpr auto minimum = std::numeric_limits<std::int64_t>::min();
constexpr auto maximum = std::numeric_limits<std::uint64_t>::max();

v::Expr expr(v::Type type, auto node) {
    v::Expr value;
    value.id = v::ExprId{41};
    value.type = std::move(type);
    value.provenance.range = {{"model.rs", 17, 3}, {125, 9}};
    value.node = std::move(node);
    return value;
}

v::Archive encode(const v::Module& module) {
    const auto encoded = v::serialize(module);
    CPPL_CHECK(encoded.has_value());
    return *encoded;
}

v::Module round_trip(const v::Module& module) {
    const auto encoded = encode(module);
    const auto restored = v::deserialize(encoded.bytes);
    CPPL_CHECK(restored.has_value());
    CPPL_CHECK_EQ(encode(*restored).bytes, encoded.bytes);
    CPPL_CHECK_EQ(v::module_digest(*restored), encoded.digest);
    return *restored;
}

std::string frame(const std::string& payload) {
    return payload + s::hash_bytes(payload).to_hex() + "\n";
}

v::Module specimen() {
    v::Module module;
    const auto truth = expr(v::Type::boolean(), v::IntLiteral{1});
    auto word = v::Type::integer(64, true);
    word.refinements.push_back(
        {"Limit",
         {minimum, s::RefinementIndex::from_unsigned(maximum)},
         "module/Limit",
         {{3, 4, 64, true, false, s::IndexOperation::ShiftRightCxx20, minimum, {{1, 2, 32, false, true}}}}});
    word.representation.identity = "enum-id";
    word.representation.kind = s::RepresentationKind::ScopedEnum;
    word.representation.name = "Code";
    word.representation.rejection = "reason";
    word.representation.enumerators.push_back({"first", minimum});
    word.representation.components.push_back({"private", {"input.h", 3, 7}, false});
    const auto arg = expr(word, v::ParameterRef{0, "x"});
    const v::Place place{{v::PlaceRoot::Kind::Deref, 5, 6}, {{v::PlaceStep::Kind::SymbolicElement, 7, 8}}, "p[i]"};
    v::Capability cap{
        v::CapabilityKind::Writable, v::CapabilityOrigin::Contract, place, {arg}, true, {"a.cpp", 3, 1}, {}};
    v::Function function;
    function.id = v::FunctionId{17};
    function.symbol = v::SymbolId{std::string("f\0x", 3)};
    function.qualified_name = "owner::apply";
    function.parameters = {{"x", word, s::ParameterPassing::MutableReference}};
    function.result = word;
    function.purity = v::Purity::Pure;
    function.range = arg.provenance.range;
    function.contract = v::Contract{{truth}, {cap}, truth, function.range, {arg}, function.range};
    function.redeclared_contracts = {*function.contract};
    function.definition = arg;
    function.returned_value = expr(word, v::ReturnState{{arg, arg}});
    function.dispatch = v::Function::Dispatch{true, {{"base"}}, 1, {std::vector<std::size_t>{3}, std::nullopt}};
    function.constructed = 1;
    function.object_premises = {truth};
    function.external_linkage = true;
    function.linkage_name = "native";
    function.interface_type = s::hash_bytes("type");
    function.library_models = {s::RepresentationKind::Optional, s::RepresentationKind::PrefixEqual};
    module.functions.push_back(function);
    v::Law law;
    law.id = v::LawId{7};
    law.name = "binding";
    law.proposition = truth;
    law.premise = truth;
    law.parameters = function.parameters;
    law.range = law.proposition_range = law.premise_range = function.range;
    law.dependent_parameters = {arg};
    law.trusted = true;
    module.laws.push_back(law);
    cap.origin = v::CapabilityOrigin::TrustedLaw;
    cap.trusted_law = law.name;
    module.memory_assumptions.push_back({"permission", function.parameters, truth, {cap}, law.range, {arg}});
    module.refinements.push_back({"Limit", word, function.parameters, truth, law.range, law.range, "module/Limit"});
    return module;
}
} // namespace

// SPEC: STDMODEL-001, STDOBL-043. Imported model dependencies must
// survive serialization even when there is no body at the call site.
CPPL_TEST(vir_archive_preserves_integer_library_models) {
    using Kind = s::RepresentationKind;
    v::Module module;
    // SPEC: STDMODEL-018, STDOBL-018. A view keeps its own model identity.
    auto& models = module.functions.emplace_back().library_models;
    models = {Kind::RotateLeft, Kind::RotateRight, Kind::ByteSwap, Kind::BitCeil,
              Kind::Gcd,        Kind::Exchange,    Kind::Swap,     Kind::StringView};
    const auto restored = round_trip(module);
    CPPL_CHECK_EQ(restored.functions.at(0).library_models, models);
    auto& calls = module.functions.front().object_premises;
    const auto word = v::Type::integer(32, false);
    const auto x = expr(word, v::ParameterRef{0, "x"});
    const auto y = expr(word, v::ParameterRef{1, "y"});
    v::Call swap;
    swap.arguments = {x, y, x, y};
    swap.effects = {{0, 7, word}, {1, 8, word}};
    swap.library = s::LibraryCall{Kind::Swap, s::LibraryOperation::Transfer, 0};
    calls.push_back(expr(v::Type::void_type(), swap));
    const auto transferred = round_trip(module);
    CPPL_CHECK_EQ(transferred.functions.front().object_premises, calls);
    swap.library->operation = std::bit_cast<s::LibraryOperation>(std::uint8_t{255});
    calls.front() = expr(v::Type::void_type(), swap);
    CPPL_CHECK(!v::serialize(module));
    calls.clear();
    models.push_back(std::bit_cast<Kind>(std::uint8_t{255}));
    CPPL_CHECK(!v::serialize(module));
}

// SPEC: VERIFIED-049, STDMODEL-029. A view range must not decode
// as read permission or be smuggled onto a different kind of storage.
CPPL_TEST(vir_archive_checks_view_range_grants) {
    v::Module module;
    auto& fn = module.functions.emplace_back();
    auto view = v::Type::value();
    view.representation.kind = s::RepresentationKind::Span;
    const auto size = v::Type::integer(64, false);
    std::get<v::ValueType>(view.node).projections.push_back(size);
    fn.parameters.push_back({"s", view});
    fn.result = size;
    auto& contract = fn.contract.emplace();
    contract.postcondition = expr(v::Type::boolean(), v::IntLiteral{1});
    auto& grant = contract.capabilities.emplace_back();
    grant.kind = v::CapabilityKind::ValidRange;
    grant.origin = v::CapabilityOrigin::Contract;
    grant.place.root = {v::PlaceRoot::Kind::Parameter, 0, 0};
    const auto restored = round_trip(module);
    const auto& decoded = restored.functions.at(0).contract;
    if (!decoded) {
        CPPL_CHECK(decoded.has_value());
        return;
    }
    CPPL_CHECK_EQ(decoded->capabilities.at(0), grant);
    grant.kind = v::CapabilityKind::Readable;
    CPPL_CHECK(encode(module).digest != encode(restored).digest);
    grant.kind = v::CapabilityKind::ValidRange;
    grant.nullable = true;
    CPPL_CHECK(!v::serialize(module));
    grant.nullable = false;
    grant.extent = {expr(size, v::IntLiteral{0})};
    CPPL_CHECK(!v::serialize(module));
    grant.extent.clear();
    grant.place.root.id = 1;
    CPPL_CHECK(!v::serialize(module));
    grant.place.root.id = 0;
    fn.parameters.front().passing = s::ParameterPassing::MutableReference;
    CPPL_CHECK(!v::serialize(module));
    fn.parameters.front().passing = s::ParameterPassing::Value;
    fn.parameters.front().type = size;
    fn.parameters.front().type.representation.kind = s::RepresentationKind::StringView;
    CPPL_CHECK(!v::serialize(module));
}

CPPL_TEST(vir_archive_preserves_provenance_resource_and_boundary_fields) {
    const auto module = specimen();
    const auto restored = round_trip(module);
    const auto& fn = restored.functions.at(0);
    CPPL_CHECK_EQ(fn.symbol.usr, std::string("f\0x", 3));
    CPPL_CHECK_EQ(fn.range.span.offset, 125U);
    CPPL_CHECK_EQ(fn.interface_type, s::hash_bytes("type"));
    CPPL_CHECK_EQ(fn.dispatch, module.functions.front().dispatch);
    CPPL_CHECK_EQ(fn.result.refinements, module.functions.front().result.refinements);
    CPPL_CHECK_EQ(fn.result.representation.enumerators.front().value, minimum);
    CPPL_CHECK(!fn.result.representation.components.front().accessible);
    CPPL_CHECK_EQ(fn.result.representation.rejection, "reason");
    CPPL_CHECK(fn.contract && fn.contract->capabilities.at(0).place.spelling == "p[i]");
    CPPL_CHECK_EQ(restored.refinements.at(0).identity, "module/Limit");
    CPPL_CHECK_EQ(restored.memory_assumptions.at(0).capabilities.at(0).trusted_law, "binding");
    CPPL_CHECK(restored.laws.at(0).trusted);
    const auto expected = encode(module).digest;
    const auto changed = [&](auto edit) {
        auto other = module;
        edit(other);
        CPPL_CHECK(encode(other).digest != expected);
    };
    changed([](auto& m) { m.laws.front().trusted = false; });
    changed([](auto& m) { m.laws.front().proposition_range.begin.column++; });
    changed([](auto& m) { m.functions.front().interface_type.reset(); });
    changed([](auto& m) { m.functions.front().result.refinements.front().identity.clear(); });
    changed([](auto& m) { m.functions.front().result.representation.name += "2"; });
    changed([](auto& m) { m.functions.front().definition.reset(); });
    changed([](auto& m) { m.memory_assumptions.front().capabilities.front().place.root.version++; });
    changed([](auto& m) { m.memory_assumptions.front().capabilities.front().trusted_law += "2"; });
    changed([](auto& m) { m.refinements.front().predicate.provenance.range.span.length++; });
}

CPPL_TEST(vir_archive_preserves_guarded_index_identity_and_rejects_missing_callee) {
    auto module = specimen();
    auto& binding = module.functions.front().result.refinements.front().bindings.front();
    binding.operation = s::IndexOperation::GuardedCall;
    CPPL_CHECK(!v::serialize(module));
    binding.callee = "c:@F@checked#i#";
    const auto restored = round_trip(module);
    CPPL_CHECK_EQ(restored.functions.front().result.refinements, module.functions.front().result.refinements);
    binding.operation = s::IndexOperation::ShiftRightCxx20;
    CPPL_CHECK(!v::serialize(module));
}

CPPL_TEST(vir_archive_covers_all_expression_alternatives) {
    v::Module module;
    auto& fn = module.functions.emplace_back();
    auto& nodes = fn.object_premises;
    const auto word = v::Type::integer(32, false);
    const auto flag = v::Type::boolean();
    const auto prop = v::Type::proposition();
    auto record = v::Type::value();
    std::get<v::ValueType>(record.node).projections.push_back(word);
    const auto x = expr(word, v::ParameterRef{0, "arg"});
    const auto z = expr(word, v::IntLiteral{0});
    const auto p = expr(flag, v::Binary{v::BinaryOp::Less, {z, x}});
    const auto pair = expr(record, v::Aggregate{{x}});
    const v::Place place{{v::PlaceRoot::Kind::Parameter, 0, 9}, {{v::PlaceStep::Kind::Field, 2, 0}}, "value.field"};
    fn.parameters.push_back({"arg", word});
    fn.result = v::Type::void_type();
    nodes = {x,
             z,
             expr(word, v::Call{{"callee"},
                                "fun",
                                {x},
                                {{0, 22, word}},
                                s::LibraryCall{s::RepresentationKind::Vector, s::LibraryOperation::Store, 7},
                                "validation",
                                {{"override"}},
                                "membership",
                                true}),
             expr(word, v::Binary{v::BinaryOp::ShiftRight, {x, z}, true}),
             expr(flag, v::Negation{{p}}),
             expr(word, v::Conditional{{p, x, z}}),
             expr(word, v::PlaceVersion{8, place, {x, z}, word}),
             expr(word, v::PlaceRef{8, place}),
             expr(word, v::Loop{1, {8}, {place}, 1, 1, {x, p, z, x}}),
             expr(word, v::Iterate{1, {x}}),
             expr(word, v::Projection{0, {pair}}),
             expr(word, v::Element{{pair, z}}),
             expr(prop, v::FormalEquality{word, {x, z}}),
             expr(prop, v::Universal{{word}, {p}}),
             expr(prop, v::Implication{{p, p}}),
             expr(prop, v::Connective{v::Connective::Kind::Equivalence, {p, p}}),
             expr(word, v::ReturnState{{x, z}}),
             expr(word, v::UnknownVersion{22, place, word, {x}, true}),
             expr(word, v::ElementBound{{x}, {z, x}}),
             expr(word, v::PathContradiction{v::ProofId{9}, "why", {x}, "case"}),
             expr(word, v::CaseSplit{true, true, 1, {{2, "arm", {"foo", 3, 4}}}, {x, p, z}}),
             expr(word, v::UnsafeRegion{{x}}),
             expr(word, v::Minus{{x}}),
             expr(word, v::Conversion{{x}, true, true, true}),
             pair,
             expr(word, v::ExceptionalExit{{x}}),
             expr(word, v::ExceptionalEdge{{x, z}}),
             expr(prop, v::Existential{{word}, {p}}),
             expr(word, v::InitializedRead{{p, x}, v::InitializedRead::Site::Handed}),
             expr(word, v::EntryValue{{x}}),
             expr(v::Type::floating(64), v::Floating{v::Floating::Op::Literal, maximum, {}})};
    const auto restored = round_trip(module);
    const auto& copy = restored.functions.at(0).object_premises;
    CPPL_CHECK_EQ(copy.size(), std::variant_size_v<decltype(v::Expr::node)>);
    for (std::size_t i = 0; i < copy.size(); ++i) {
        CPPL_CHECK_EQ(copy.at(i).node.index(), i);
        CPPL_CHECK_EQ(copy.at(i), nodes.at(i));
    }
}

CPPL_TEST(vir_archive_covers_nested_proof_steps_and_reference_kinds) {
    v::Module module;
    auto& proof = module.proofs.emplace_back();
    const s::SourceLocation location{"logic", 4, 5};
    const auto truth = expr(v::Type::boolean(), v::IntLiteral{1});
    proof.name = "proof";
    proof.proposition = truth;
    proof.law = v::LawId{7};
    proof.dependent_parameters = {truth};
    const v::ProofStep refl{v::ReflexivityStep{}, location};
    const v::Reference trusted{v::TrustedLawRef{v::LawId{7}}, "authority"};
    proof.steps = {
        refl,
        {v::ExactStep{trusted, {truth}}, location},
        {v::ApplyStep{{v::ProofRef{v::ProofId{3}}, "prior"}, {truth}}, location},
        {v::AssumeStep{"given", truth}, location},
        {v::RewriteStep{{v::LawRef{v::LawId{2}}, "equal"}, {truth}}, location},
        {v::ContradictionStep{{v::HypothesisRef{3}, "false"}, {truth}}, location},
        {v::CasesStep{truth, {{4, "case", true, {refl}, location}}}, location},
        {v::ProductStep{truth, {refl}}, location},
        {v::InductionStep{2, "n", v::Type::integer(32, false), false, {refl}, {refl}, location, location, "k"},
         location},
        {v::LetStep{"claim", truth, trusted, {truth}, {refl}}, location}};
    const auto restored = round_trip(module);
    const auto& steps = restored.proofs.at(0).steps;
    CPPL_CHECK_EQ(steps.size(), std::variant_size_v<decltype(v::ProofStep::node)>);
    for (std::size_t i = 0; i < steps.size(); ++i)
        CPPL_CHECK_EQ(steps.at(i).node.index(), i);
    CPPL_CHECK(std::get<v::CasesStep>(steps.at(6).node).arms.at(0).omitted);
    CPPL_CHECK_EQ(std::get<v::LetStep>(steps.back().node).evidence, trusted);
    CPPL_CHECK_EQ(std::get<v::InductionStep>(steps.at(8).node).predecessor, "k");
}

// SPEC: TRUSTED-010. Structural inspection does not authorize the request.
CPPL_TEST(vir_archive_preserves_memory_request_binding_and_order) {
    auto module = specimen();
    auto& fn = module.functions.front();
    fn.definition.reset();
    fn.purity = v::Purity::Unknown;
    v::Capability grant;
    grant.origin = v::CapabilityOrigin::TrustedLaw;
    grant.trusted_law = "permission";
    grant.place.root = {v::PlaceRoot::Kind::Parameter, 0, 0};
    grant.location = {"input.cpp", 8, 5};
    fn.memory_uses.push_back({grant, {0}});
    const auto first = encode(module);
    CPPL_CHECK(first.bytes.starts_with("cppl-vir-archive-2 memory "));
    const auto restored = round_trip(module);
    CPPL_CHECK_EQ(restored.functions.front().memory_uses.at(0).requested, grant);
    CPPL_CHECK_EQ(restored.functions.front().memory_uses.at(0).arguments.at(0), 0U);
    fn.memory_uses.front().requested.kind = v::CapabilityKind::Writable;
    CPPL_CHECK(encode(module).bytes != first.bytes);
    fn.memory_uses.front().arguments.front() = 1;
    CPPL_CHECK(!v::serialize(module));
    CPPL_CHECK(!v::deserialize(frame("cppl-vir-archive-2 memory 0 0 0 0 0 ")));
}

CPPL_TEST(vir_archive_rejects_malformed_and_rehashed_input) {
    const std::string prefix = "cppl-vir-archive-1 ";
    const auto bytes = encode({}).bytes;
    CPPL_CHECK_EQ(bytes, prefix + "0 0 0 0 0 36f5791bd7b3a358313abce3bb99f70e1313343dc9471db6baf44e4b26d7933f\n");
    for (std::size_t length = 0; length < bytes.size(); ++length)
        CPPL_CHECK(!v::deserialize(std::string_view(bytes).substr(0, length)));
    CPPL_CHECK(!v::deserialize(bytes + "\n"));
    CPPL_CHECK(!v::deserialize(frame("cppl-vir-archive-2 0 0 0 0 0 ")));
    CPPL_CHECK(!v::deserialize(frame(prefix + "00 0 0 0 0 ")));
    CPPL_CHECK(!v::deserialize(frame(prefix + "0 0 0 0 0 0 ")));
    CPPL_CHECK(!v::deserialize(frame(prefix + "18446744073709551616 ")));
    CPPL_CHECK(!v::deserialize(frame(prefix + "1 0 1 zz")));
    CPPL_CHECK(!v::deserialize(frame(prefix + "1 0 0 0 0 88 ")));
    CPPL_CHECK(!v::deserialize(std::string(v::kMaxArchiveBytes + 1, ' ')));
    auto data = specimen();
    const auto original = encode(data).bytes;
    std::string payload = original.substr(0, original.size() - 65);
    const auto offset = payload.find("62696e64696e67");
    CPPL_CHECK(offset != std::string::npos);
    payload.at(offset) = '7';
    CPPL_CHECK(!v::deserialize(payload + original.substr(payload.size())));
    CPPL_CHECK(v::deserialize(frame(payload)).has_value()); // structural data, never proof authority
    auto& fn = data.functions.front();
    fn.result.refinements.front().bindings.front().operation = std::bit_cast<s::IndexOperation>(std::uint8_t{23});
    CPPL_CHECK(!v::serialize(data));
    fn.result = v::Type::integer(65, false);
    CPPL_CHECK(!v::serialize(data));
    fn.result = v::Type::boolean();
    fn.purity = std::bit_cast<v::Purity>(std::uint8_t{255});
    CPPL_CHECK(!v::module_digest(data));
    fn.purity = v::Purity::Unknown;
    CPPL_CHECK(fn.contract.has_value());
    fn.contract->capabilities.front().trusted_law = "forged";
    CPPL_CHECK(!v::serialize(data));
}

CPPL_TEST(vir_archive_checks_tags_and_shapes_after_recomputing_digest) {
    v::Module module;
    module.functions.emplace_back().result = v::Type::integer(32, true);
    const auto valid = encode(module).bytes;
    const std::string start = "cppl-vir-archive-1 1 0 0 0 0 ";
    CPPL_CHECK(valid.starts_with(start + "0 32 1 "));
    const auto replace = [&](const std::string& type, std::string_view reason) {
        const auto tail = valid.substr(start.size() + 7, valid.size() - start.size() - 7 - 65);
        const auto changed = v::deserialize(frame(start + type + tail));
        CPPL_CHECK(!changed);
        CPPL_CHECK(changed.error().contains(reason));
    };
    replace("0 65 1 ", "invalid function signature");
    replace("0 32 2 ", "invalid VIR Boolean");
    replace("99 32 1 ", "unknown VIR variant");
    replace("0 32x 1 ", "invalid VIR integer");
    replace("0 65536 1 ", "invalid VIR integer");
    const auto invalid = v::deserialize(frame("cppl-vir-archive-1 1 0 1 zz"));
    CPPL_CHECK(!invalid);
    CPPL_CHECK(invalid.error().contains("invalid VIR string octet"));
    const auto truncated = v::deserialize(frame("cppl-vir-archive-1 1 0 65536 ab"));
    CPPL_CHECK(!truncated);
    CPPL_CHECK(truncated.error().contains("truncated or excessive VIR string"));
    const auto inflated = v::deserialize(frame("cppl-vir-archive-1 4096 "));
    CPPL_CHECK(!inflated);
    CPPL_CHECK(inflated.error().contains("truncated VIR collection"));
}

CPPL_TEST(vir_archive_limits_recursive_inputs_and_collection_sizes) {
    v::Module module;
    auto& fn = module.functions.emplace_back();
    for (std::size_t i = 1; i < v::kMaxArchiveDepth; ++i) {
        auto parent = v::Type::value();
        std::get<v::ValueType>(parent.node).projections.push_back(std::move(fn.result));
        fn.result = std::move(parent);
    }
    const auto valid = encode(module);
    CPPL_CHECK(v::deserialize(valid.bytes).has_value());
    auto parent = v::Type::value();
    std::get<v::ValueType>(parent.node).projections.push_back(std::move(fn.result));
    fn.result = std::move(parent);
    CPPL_CHECK(!v::serialize(module));
    fn.result = v::Type::void_type();
    fn.qualified_name.assign(1048577, 'x');
    CPPL_CHECK(!v::serialize(module));
    fn.qualified_name.clear();
    fn.library_models.resize(65537);
    CPPL_CHECK(!v::serialize(module));
}
