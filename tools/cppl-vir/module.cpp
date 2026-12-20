#include "cppl/vir/module.hpp"

#include "cppl/json/json.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::interchange::detail {

namespace {
std::map<std::string, vir::Type> scalar_types() {
    return {{"bool", vir::Type::boolean()},         {"Z", vir::Type::integer(0, true)},
            {"N", vir::Type::integer(0, false)},    {"i8", vir::Type::integer(8, true)},
            {"u8", vir::Type::integer(8, false)},   {"i16", vir::Type::integer(16, true)},
            {"u16", vir::Type::integer(16, false)}, {"i32", vir::Type::integer(32, true)},
            {"u32", vir::Type::integer(32, false)}, {"i64", vir::Type::integer(64, true)},
            {"u64", vir::Type::integer(64, false)}, {"f32", vir::Type::floating(32)},
            {"f64", vir::Type::floating(64)}};
}

bool same_signature(const std::vector<vir::Parameter>& a, const std::vector<vir::Parameter>& b) {
    return std::ranges::equal(a, b, {}, &vir::Parameter::type, &vir::Parameter::type);
}
} // namespace

const std::set<std::string>& features() {
    static const std::set<std::string> supported{"math",      "machine", "floating",     "branches",    "calls",
                                                 "contracts", "laws",    "quantifiers",  "assumptions", "foreign",
                                                 "imports",   "loops",   "lawArguments", "sums",        "loopControl"};
    return supported;
}

void Decoder::needs(const std::string& feature) const {
    if (!capabilities.contains(feature))
        throw json::Error("missing frontend capability " + feature);
}

std::string Decoder::resolve(const std::string& reference) const {
    const auto slash = reference.find('/');
    if (slash == std::string::npos)
        return space + "/" + identifier(reference);
    require(imports.contains(reference.substr(0, slash)), "undeclared module reference");
    return reference.substr(0, slash + 1) + identifier(reference.substr(slash + 1));
}

vir::Type Decoder::type(const Value& value) const {
    const auto found = types.find(value.as_string());
    require(found != types.end(), "unknown or unsupported scalar type");
    const auto& scalar = found->second;
    if (scalar.is_value())
        needs("sums");
    else if (!scalar.is_boolean())
        needs(scalar.is_domain() ? "math" : scalar.is_float() ? "floating" : "machine");
    return scalar;
}

std::vector<vir::Parameter> Decoder::parameters(const Value& value) const {
    std::vector<vir::Parameter> params;
    std::set<std::string> used{"result"};
    for (const auto& pair : value.as_array()) {
        const auto& items = pair.as_array();
        require(items.size() == 2 && params.size() < 16, "invalid or excessive parameters");
        auto name = identifier(items.front());
        require(used.insert(name).second, "duplicate parameter or reserved result binder");
        params.push_back({std::move(name), type(items.back())});
    }
    return params;
}

void Decoder::module(const Value& document, bool library) {
    at = {};
    fields(document, {"format", "module", "frontend", "semantics", "capabilities", "unsupported", "types", "imports",
                      "declarations"});
    require(field(document, "format").as_string() == "cppl-vir-1", "unknown VIR version");
    space = identifier(field(document, "module"));
    static_cast<void>(identifier(field(document, "frontend")));
    require(field(document, "semantics").dump() == semantics().dump(), "unsupported or incomplete semantics");
    capabilities.clear();
    for (const auto& item : field(document, "capabilities").as_array()) {
        const auto feature = identifier(item);
        require(features().contains(feature) && capabilities.insert(feature).second, "unknown or duplicate capability");
    }
    std::set<std::string> unsupported;
    for (const auto& item : field(document, "unsupported").as_array()) {
        auto feature = identifier(item);
        require(!capabilities.contains(feature) && unsupported.size() < 64 && unsupported.insert(feature).second,
                "conflicting or excessive unsupported features");
    }
    imports.clear();
    for (const auto& [name, digest] : field(document, "imports").as_object()) {
        needs("imports");
        const auto dependency = result.dependencies.find(name);
        require(dependency != result.dependencies.end() && dependency->second.digest == digest.as_string(),
                "missing or stale dependency");
        imports.insert(name);
    }
    require(!imports.contains(space), "self import");
    const auto scalars = scalar_types();
    types = scalars;
    for (const auto& [alias, scalar] : field(document, "types").as_object()) {
        if (scalar.is_object()) {
            require(types.emplace(identifier(alias), sum_type(scalar, scalars)).second, "invalid sum type name");
            continue;
        }
        require(scalars.contains(scalar.as_string()) && types.emplace(identifier(alias), type(scalar)).second,
                "invalid scalar alias");
    }
    const auto& entries = field(document, "declarations").as_array();
    require(!entries.empty(), "empty module");
    for (const auto& entry : entries)
        declaration(entry, library);
}

void Decoder::declaration(const Value& entry, bool library) {
    at = {};
    at = position(field(entry, "at"));
    const auto name = space + "/" + identifier(field(entry, "name"));
    require(names.size() < 64 && names.insert(name).second, "duplicate or excessive declarations");
    scope = parameters(field(entry, "params"));
    const auto& kind = field(entry, "kind").as_string();
    if (kind == "function" || kind == "external")
        function(entry, name, kind == "external", library);
    else
        law(entry, name, kind, library);
}

void Decoder::law(const Value& entry, const std::string& name, const std::string& kind, bool library) {
    needs("laws");
    require(kind == "law" || kind == "obligation" || kind == "assumption", "unknown declaration kind");
    require(!library || kind == "law", "only closed laws and function bodies can be imported");
    if (kind == "obligation")
        result.explicit_obligations.insert(name);
    fields(entry, {"kind", "name", "at", "params", "requires", "claim", "by"});
    vir::Law stated;
    stated.name = name;
    stated.id = vir::LawId{static_cast<std::uint32_t>(result.module.laws.size())};
    stated.range.begin = stated.proposition_range.begin = stated.premise_range.begin = at;
    stated.parameters = scope;
    stated.trusted = kind == "assumption";
    if (stated.trusted)
        needs("assumptions");
    const auto& premise = field(entry, "requires");
    if (!premise.is_null())
        stated.premise = predicate(premise);
    stated.proposition = predicate(field(entry, "claim"));
    const auto& by = field(entry, "by");
    if (!by.is_null()) {
        require(!stated.trusted, "assumptions cannot request proofs");
        const bool instance = by.is_object();
        if (instance) {
            needs("lawArguments");
            if (by.find("premise"))
                fields(by, {"law", "arguments", "premise"});
            else
                fields(by, {"law", "arguments"});
        }
        const auto& reference = instance ? field(by, "law").as_string() : by.as_string();
        const auto source = resolve(reference);
        const auto& laws = result.module.laws;
        const auto prior = std::ranges::find(laws, source, &vir::Law::name);
        require(prior != laws.end() && (instance || same_signature(prior->parameters, scope)),
                "missing law or incompatible signature");
        if (!instance && reference.contains('/')) {
            // The portable proof must check against the consumer's independently
            // lowered goal. A name match or digest match cannot discharge it.
            result.reuse.emplace(name, source);
        } else {
            // Ordinary written-proof lowering checks the actual arguments,
            // the instantiated proposition and every trusted dependency.
            require(!by.find("premise") || (prior->premise && !stated.premise), "unexpected premise proof");
            vir::Proof proof;
            proof.id = vir::ProofId{static_cast<std::uint32_t>(result.module.proofs.size())};
            proof.name = name + "/proof";
            proof.range = stated.range;
            proof.law = stated.id;
            proof.parameters = scope;
            vir::ExactStep step;
            step.evidence.name = source;
            if (prior->trusted)
                step.evidence.node = vir::TrustedLawRef{prior->id};
            else
                step.evidence.node = vir::LawRef{prior->id};
            vir::Call claim{vir::SymbolId{name}, name, {}};
            for (const auto& parameter : scope)
                claim.arguments.push_back(expression(parameter.name));
            if (instance) {
                require(reference.contains('/') && !prior->trusted, "expected a qualified imported Law");
                const auto& terms = field(by, "arguments").as_array();
                require(terms.size() == prior->parameters.size(), "wrong Law argument count");
                for (const auto& term : terms) {
                    auto argument = expression(term);
                    require(argument.type == prior->parameters.at(step.arguments.size()).type,
                            "incompatible Law argument type");
                    step.arguments.push_back(std::move(argument));
                }
                result.instances.insert(source);
            } else {
                step.arguments = claim.arguments;
            }
            proof.proposition.type = vir::Type::proposition();
            proof.proposition.provenance.range = stated.range;
            require(expressions < 2048, "expression budget exhausted");
            proof.proposition.id = vir::ExprId{++expressions};
            proof.proposition.node = std::move(claim);
            if (prior->premise && !stated.premise) {
                // Apply exposes the instantiated premise as a real subgoal.
                // A supplied witness is an earlier Law at the caller's binders.
                proof.steps.push_back({vir::ApplyStep{std::move(step.evidence), std::move(step.arguments)}, at});
                if (const auto* witness = by.find("premise")) {
                    const auto selected = resolve(witness->as_string());
                    const auto lemma = std::ranges::find(laws, selected, &vir::Law::name);
                    require(lemma != laws.end() && !lemma->trusted && !lemma->premise &&
                                same_signature(lemma->parameters, scope),
                            "invalid premise Law");
                    vir::ExactStep discharge;
                    discharge.evidence = {vir::LawRef{lemma->id}, selected};
                    for (const auto& parameter : scope)
                        discharge.arguments.push_back(expression(parameter.name));
                    if (witness->as_string().contains('/'))
                        result.instances.insert(selected);
                    proof.steps.push_back({std::move(discharge), at});
                } else {
                    proof.steps.push_back({vir::ReflexivityStep{}, at});
                }
            } else {
                // Conditional consumers must prove the whole implication.
                proof.steps.push_back({std::move(step), at});
            }
            result.module.proofs.push_back(std::move(proof));
        }
    }
    result.module.laws.push_back(std::move(stated));
}

void Decoder::function(const Value& entry, const std::string& name, bool external, bool library) {
    needs("contracts");
    if (external) {
        needs("foreign");
        require(!library, "foreign implementations are not portable");
        fields(entry, {"kind", "name", "at", "params", "returns", "requires", "ensures", "trust", "abi"});
    } else {
        fields(entry, {"kind", "name", "at", "params", "returns", "requires", "ensures", "body"});
    }
    vir::Function function;
    function.id = vir::FunctionId{static_cast<std::uint32_t>(result.module.functions.size())};
    function.qualified_name = name;
    function.symbol = vir::SymbolId{name};
    function.parameters = scope;
    function.result = type(field(entry, "returns"));
    function.range.begin = at;
    vir::Contract contract;
    contract.range = function.range;
    for (const auto& precondition : field(entry, "requires").as_array()) {
        require(contract.preconditions.size() < 8, "too many preconditions");
        contract.preconditions.push_back(predicate(precondition));
    }
    scope.push_back({"result", function.result});
    contract.postcondition = predicate(field(entry, "ensures"));
    scope.pop_back();
    if (external) {
        const auto& trust = field(entry, "trust").as_string();
        const auto& abi = field(entry, "abi").as_string();
        require(abi == "C" || abi == "C++" || abi == "foreign", "unknown foreign ABI");
        require(trust == "trusted" || trust == "unverified", "invalid external contract status");
        if (trust == "trusted")
            needs("assumptions");
        // No symbol in the callable module and no premise about arbitrary
        // return values. This is a declared boundary only (TU-004).
        result.foreign.emplace_back(json::Object{{"name", name},
                                                 {"implementation", "UNVERIFIED"},
                                                 {"contract", trust == "trusted" ? "TRUSTED" : "UNVERIFIED"},
                                                 {"declaration", entry}});
        return;
    }
    function.contract = std::move(contract);
    executable = true;
    branches = calls = 0;
    const auto& body = field(entry, "body");
    if (body.is_object() && body.find("body"))
        function.returned_value = structured_loop(body, function.result);
    else
        function.returned_value = body.is_object() ? loop(body) : expression(body, 0, true);
    executable = false;
    require(function.result == function.returned_value->type, "function result type mismatch");
    result.module.functions.push_back(std::move(function));
}

} // namespace cppl::interchange::detail
