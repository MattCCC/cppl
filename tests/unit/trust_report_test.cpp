// The trust report as a JSON document (compiler/driver/src/trust_report.cpp;
// TRUST.md 36, Annex C).
//
// These cases build the summary directly, so every kind of dependency, every
// status and every byte a name can hold is exercised apart from what a source
// fixture happens to produce. Each document is parsed by the language server's
// JSON reader, an implementation independent of the writer, and checked to be
// printable ASCII, which with the parse makes it RFC 8259 JSON.

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/ids.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace d = cppl::driver;
namespace j = cppl::json;
namespace k = cppl::kernel;
namespace o = cppl::obligations;

o::ObligationId identity_of(std::string_view text) {
    return o::ObligationId{cppl::source::hash_bytes(text)};
}

cppl::source::SourceLocation at(std::uint32_t line) {
    return cppl::source::SourceLocation{"unit.cpp", line, 3};
}

d::BuildRecord build() {
    d::BuildRecord record;
    record.compiler = "0.0.1";
    record.source_revision = "0123456789abcdef";
    record.source_tag = "none";
    record.source_tree = "clean";
    record.compiler_build = cppl::source::hash_bytes("executable").to_hex();
    record.verification_semantics = "cppl-verification-3";
    record.verifier_semantics_digest = cppl::source::hash_bytes("semantics").to_hex();
    record.kernel = "cppl-kernel-0.9.0";
    record.formal_core = "cppl-core-0.9.0";
    record.interface_format = 3;
    record.clang = "clang version 22.1.8";
    record.runtime_compiler = "clang version 22.1.8";
    record.language = "c++20";
    record.target = "x86_64-unknown-linux-gnu";
    record.semantic_flags = {"-std=c++20", "-DMODE=\"fast\""};
    return record;
}

o::ClaimClosure claim(std::string subject, std::uint32_t line, o::ClaimKind kind = o::ClaimKind::Contract) {
    o::ClaimClosure closure;
    closure.kind = kind;
    closure.subject = std::move(subject);
    closure.location = at(line);
    closure.identity = identity_of(closure.subject);
    return closure;
}

o::TrustedPremise premise(std::string name, std::uint32_t line) {
    o::TrustedPremise law;
    law.law = cppl::vir::LawId{line};
    law.name = std::move(name);
    law.identity = identity_of(law.name);
    law.location = at(line);
    const k::IntType u32{32, k::Signedness::Unsigned};
    law.proposition = k::Proposition::equality(k::Type{u32}, k::Term::literal(u32, 1), k::Term::literal(u32, 1));
    law.direct = true;
    return law;
}

// Every byte `%XX` stands for, and every other byte as itself: the inverse of
// artifact::displayed.
std::string decoded(std::string_view shown) {
    std::string bytes;
    for (std::size_t index = 0; index < shown.size(); ++index) {
        if (shown[index] == '%' && index + 2 < shown.size()) {
            bytes.push_back(static_cast<char>(std::stoi(std::string(shown.substr(index + 1, 2)), nullptr, 16)));
            index += 2;
        } else {
            bytes.push_back(shown[index]);
        }
    }
    return bytes;
}

bool printable(std::string_view text) {
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (byte != '\n' && (byte < 0x20U || byte > 0x7EU)) {
            return false;
        }
    }
    return true;
}

// Renders, checks the document is JSON a reader accepts, and parses it.
j::Value document(const d::TrustSummary& summary) {
    const std::string text = d::render_trust_report(summary, build());
    CPPL_CHECK(text.starts_with(d::kTrustReportPrefix));
    CPPL_CHECK(text.ends_with("}\n"));
    CPPL_CHECK(printable(text));
    return j::parse(text);
}

const j::Value& member(const j::Value& object, std::string_view key) {
    const j::Value* found = object.find(std::string(key));
    CPPL_CHECK(found != nullptr);
    return *found;
}

double count(const j::Value& report, std::string_view key) {
    return member(member(report, "counts"), key).as_number();
}

const j::Array& array(const j::Value& report, std::string_view key) {
    return member(report, key).as_array();
}

bool has_component(const j::Value& report, std::string_view layer, std::string_view name) {
    const auto& layers = member(member(report, "trust_model"), "layers");
    return std::ranges::any_of(array(layers, layer), [&](const auto& value) { return value.as_string() == name; });
}

// The claim of the document whose subject is `subject`.
const j::Value& claim_named(const j::Value& report, std::string_view subject) {
    for (const j::Value& candidate : array(report, "claims")) {
        if (member(candidate, "subject").as_string() == subject) {
            return candidate;
        }
    }
    CPPL_CHECK(false);
    return array(report, "claims").front();
}

std::string read(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

} // namespace

// TRUST.md Annex C.1, C.4 -- the build is recorded, nothing is trusted without
// evidence, and what is not analysed says so.
CPPL_TEST(an_empty_summary_is_a_complete_document) {
    const j::Value report = document(d::TrustSummary{});
    CPPL_CHECK(member(report, "format").as_string() == "cppl-trust-report");
    CPPL_CHECK(member(report, "version").as_number() == static_cast<double>(d::kTrustReportVersion));
    CPPL_CHECK(member(report, "string_encoding").as_string() == "percent");
    const j::Value& record = member(report, "build");
    CPPL_CHECK(member(record, "kernel").as_string() == "cppl-kernel-0.9.0");
    CPPL_CHECK(member(record, "formal_core").as_string() == "cppl-core-0.9.0");
    CPPL_CHECK(member(record, "interface_format").as_number() == 3.0);
    CPPL_CHECK(member(record, "target").as_string() == "x86_64-unknown-linux-gnu");
    CPPL_CHECK(member(record, "semantic_flags").as_array().size() == 2);
    CPPL_CHECK(member(record, "semantic_flags").as_array()[1].as_string() == "-DMODE=\"fast\"");
    for (const char* key : {"claims", "trusted_laws", "imported_contracts", "unsafe_regions",
                            "runtime_validation_sites", "trusted_solvers", "directly_trusted_automation"}) {
        CPPL_CHECK(array(report, key).empty());
    }
    CPPL_CHECK(member(report, "unverified_ffi_boundaries").as_string() == "not_analysed");
    CPPL_CHECK(member(report, "interface_provenance").as_string() == "none_imported");
    CPPL_CHECK(member(report, "implementation_binding").as_string() == "none_relied");
    // TRUST.md 7 to 17, 29: the translation to the core is stated as trusted
    // and not verified, in every report.
    const j::Value& translation = member(report, "trusted_translation");
    CPPL_CHECK(!member(translation, "verified").as_boolean());
    CPPL_CHECK(member(translation, "components").as_array().size() == 5);
    for (const auto& [key, value] : member(report, "counts").as_object()) {
        CPPL_CHECK(value.as_number() == 0.0);
    }
}

// SPEC: TRUSTED-001, STATUS-002. TRUST.md TCB-LAYERS-001, TCB-CORE-010.
CPPL_TEST(the_kernel_has_no_primitive_axioms_or_external_proof_authorities) {
    const auto report = document(d::TrustSummary{});
    const auto& model = member(report, "trust_model");
    CPPL_CHECK(member(model, "version").as_number() == 1);
    CPPL_CHECK(member(model, "proof_authority").as_string() == "cppl_kernel");
    CPPL_CHECK(array(model, "primitive_axioms").empty());
    CPPL_CHECK(member(model, "layers").as_object().size() == 5);
    CPPL_CHECK(has_component(report, "logical", "cppl_kernel"));
    CPPL_CHECK(has_component(report, "logical", "arithmetic_certificates"));
    CPPL_CHECK(has_component(report, "logical", "cxx_standard_library"));
    CPPL_CHECK(has_component(report, "correspondence", "obligation_construction"));
    CPPL_CHECK(has_component(report, "runtime", "abi_correspondence"));
    CPPL_CHECK(has_component(report, "artifact_reuse", "claim_inventory"));
    CPPL_CHECK(has_component(report, "reporting", "trust_closure"));
    CPPL_CHECK(!has_component(report, "logical", "clang_semantics"));
    CPPL_CHECK(!has_component(report, "logical", "resource_checker"));
    CPPL_CHECK(!has_component(report, "correspondence", "resource_checker"));
    CPPL_CHECK(!has_component(report, "correspondence", "library_models"));
    CPPL_CHECK(!has_component(report, "runtime", "runtime_validation"));
    CPPL_CHECK(!has_component(report, "artifact_reuse", "interface_reader"));
}

// SPEC: STATUS-002. The memory profile has a separate checker for
// resource claims. It cannot grant a verdict for a logical proposition.
CPPL_TEST(a_decided_profile_adds_a_separate_correspondence_dependency) {
    d::TrustSummary summary;
    summary.memory_safety.emplace();
    CPPL_CHECK(!has_component(document(summary), "correspondence", "resource_checker"));
    summary.memory_safety->decided = true;
    const auto report = document(summary);
    CPPL_CHECK(has_component(report, "correspondence", "resource_checker"));
    CPPL_CHECK(has_component(report, "correspondence", "memory_profile_lowering"));
    CPPL_CHECK(!has_component(report, "logical", "resource_checker"));
}

// SPEC: FFI-010. Scope is independent of claims and boundary scan results.
CPPL_TEST(objective_cpp_reports_name_each_unit_and_limit_the_checked_regions) {
    d::TrustSummary summary;
    CPPL_CHECK(document(summary).find("objective_cpp") == nullptr);
    summary.objective_cpp_units = {"a%file.mm", "selected\nunit.cpp"};
    const auto report = document(summary);
    const auto& scope = member(report, "objective_cpp");
    const auto& units = array(scope, "units");
    CPPL_CHECK_EQ(units.size(), std::size_t{2});
    CPPL_CHECK(units.at(0).as_string() == "a%25file.mm");
    CPPL_CHECK(units.at(1).as_string() == "selected%0Aunit.cpp");
    const auto& checked = array(scope, "checked");
    CPPL_CHECK_EQ(checked.size(), std::size_t{3});
    CPPL_CHECK(checked.at(0).as_string() == "verified_functions");
    CPPL_CHECK(checked.at(1).as_string() == "laws");
    CPPL_CHECK(checked.at(2).as_string() == "proof_declarations");
    CPPL_CHECK(member(scope, "objective_c").as_string() == "UNVERIFIED");
    CPPL_CHECK(member(scope, "other_functions").as_string() == "UNVERIFIED");
    CPPL_CHECK(array(report, "claims").empty());
}

// SPEC: FFI-001, FFI-002. An incomplete AST traversal and an empty
// completed traversal carry different information even without any site.
CPPL_TEST(a_partial_boundary_scan_keeps_its_observations_and_scope) {
    d::TrustSummary summary;
    summary.boundary_scans.push_back({"unavailable.cpp", false, {}});
    summary.boundary_scans.push_back({"empty.cpp", true, {}});
    summary.boundary_scans.push_back(
        {"partial.cpp", false, {{cppl::clangbridge::BoundaryKind::ExternalCall, at(7), "read\nvalue", "usr"}}});
    const auto report = document(summary);
    const auto& scans = array(report, "boundary_scans");
    CPPL_CHECK_EQ(scans.size(), std::size_t{3});
    CPPL_CHECK(!member(scans.at(0), "complete").as_boolean());
    CPPL_CHECK(member(scans.at(1), "complete").as_boolean());
    CPPL_CHECK(!member(scans.at(2), "complete").as_boolean());
    CPPL_CHECK(member(scans.at(2), "scope").as_string() == "non_system_runtime_syntax");
    const auto& site = array(scans.at(2), "sites").at(0);
    CPPL_CHECK(member(site, "status").as_string() == "UNVERIFIED");
    CPPL_CHECK(member(site, "name").as_string() == "read%0Avalue");
    CPPL_CHECK(member(site, "symbol").as_string() == "usr");
    CPPL_CHECK(array(report, "claims").empty());
}

// SPEC: FFI-008, FFI-011. The same definition has a checked contract
// and an entry through which a caller can supply unchecked arguments.
CPPL_TEST(a_proven_contract_does_not_verify_native_callers) {
    d::TrustSummary summary;
    summary.claims.push_back(claim("clamp", 7));
    summary.boundary_scans.push_back(
        {"unit.cpp", true, {{cppl::clangbridge::BoundaryKind::NativeEntry, at(7), "clamp", "c:@F@clamp"}}});
    const auto report = document(summary);
    const auto& sites = array(array(report, "boundary_scans").at(0), "sites");
    CPPL_CHECK_EQ(sites.size(), std::size_t{1});
    const auto& entry = sites.at(0);
    CPPL_CHECK(member(entry, "kind").as_string() == "native_entry");
    CPPL_CHECK(member(entry, "name").as_string() == "clamp");
    CPPL_CHECK(member(entry, "symbol").as_string() == "c:@F@clamp");
    CPPL_CHECK(member(entry, "status").as_string() == "UNVERIFIED");
    CPPL_CHECK_EQ(array(report, "claims").size(), std::size_t{1});
    const auto& contract = claim_named(report, "clamp");
    CPPL_CHECK(member(contract, "status").as_string() == "PROVEN");
    CPPL_CHECK(member(contract, "assumption_free").as_boolean());
}

// TRUST.md Annex C.5 -- whether a PROVEN claim's trusted closure is empty is
// stated outright, and assumption-free means resting on nothing at all.
CPPL_TEST(each_claim_says_whether_it_rests_on_anything) {
    d::TrustSummary summary;
    summary.claims.push_back(claim("outright", 1));

    o::ClaimClosure trusted = claim("trusted", 2);
    trusted.premises.push_back(premise("sensor", 40));
    summary.claims.push_back(trusted);

    o::ClaimClosure unsafe = claim("unsafe", 3);
    unsafe.unsafe.push_back(o::UnsafeDependency{at(30), true});
    summary.claims.push_back(unsafe);

    o::ClaimClosure modeled = claim("modeled", 4);
    modeled.library.push_back(o::LibraryDependency{cppl::source::RepresentationKind::Vector, false});
    summary.claims.push_back(modeled);

    o::ClaimClosure checked = claim("checked", 5);
    checked.runtime.push_back(o::RuntimeCheck{at(31), "Positive", "value > 0", "admit", true});
    summary.claims.push_back(checked);

    o::ClaimClosure recorded = claim("recorded", 6);
    o::ImportedDependency record;
    record.name = "withdraw";
    record.symbol = "c:@F@withdraw#i#";
    record.origin = "account.cppli";
    record.entry = cppl::source::hash_bytes("entry");
    record.direct = true;
    recorded.imported.push_back(record);
    summary.claims.push_back(recorded);

    o::ClaimClosure relayed = claim("relayed", 7);
    record.premises.push_back(
        cppl::artifact::Premise{cppl::source::hash_bytes("calibrated"), "calibrated", "account.hpp", 9});
    relayed.imported.push_back(record);
    summary.claims.push_back(relayed);

    const j::Value report = document(summary);
    struct Expected {
        const char* subject;
        bool assumption_free;
        bool closure_empty;
    };
    for (const Expected& expected :
         {Expected{"outright", true, true}, Expected{"trusted", false, false}, Expected{"unsafe", false, true},
          Expected{"modeled", false, true}, Expected{"checked", true, true}, Expected{"recorded", false, true},
          Expected{"relayed", false, false}}) {
        const j::Value& found = claim_named(report, expected.subject);
        CPPL_CHECK(member(found, "status").as_string() == "PROVEN");
        CPPL_CHECK(member(found, "assumption_free").as_boolean() == expected.assumption_free);
        CPPL_CHECK(member(found, "trusted_closure_empty").as_boolean() == expected.closure_empty);
    }
    CPPL_CHECK(count(report, "assumption_free_claims") == 2.0);
    CPPL_CHECK(count(report, "trust_dependent_claims") == 2.0);
    CPPL_CHECK(count(report, "unsafe_dependent_claims") == 1.0);
    CPPL_CHECK(count(report, "library_model_dependent_claims") == 1.0);
    CPPL_CHECK(count(report, "runtime_check_dependent_claims") == 1.0);
    CPPL_CHECK(count(report, "interface_dependent_claims") == 2.0);

    const j::Value& modeled_claim = claim_named(report, "modeled");
    CPPL_CHECK(member(member(modeled_claim, "library_models").as_array()[0], "model").as_string() == "std::vector");
    const j::Value& relayed_claim = claim_named(report, "relayed");
    const j::Value& imported = member(relayed_claim, "imported_contracts").as_array()[0];
    CPPL_CHECK(member(imported, "interface").as_string() == "account.cppli");
    CPPL_CHECK(member(imported, "direct").as_boolean());
    CPPL_CHECK(member(imported, "entry").as_string() == cppl::source::hash_bytes("entry").to_hex());
    CPPL_CHECK(member(member(imported, "trusted_laws").as_array()[0], "name").as_string() == "calibrated");
    const j::Value& trusted_claim = claim_named(report, "trusted");
    CPPL_CHECK(has_component(report, "correspondence", "library_models"));
    CPPL_CHECK(member(trusted_claim, "identity").as_string() == identity_of("trusted").digest.to_hex());
    CPPL_CHECK(has_component(report, "runtime", "runtime_validation"));
    CPPL_CHECK(member(trusted_claim, "correctness").as_string() == "total");
}

// A contract says whether it is total; any other claim has no correctness.
CPPL_TEST(only_a_contract_states_its_correctness) {
    d::TrustSummary summary;
    o::ClaimClosure partial = claim("partial", 1);
    partial.total = false;
    summary.claims.push_back(partial);
    summary.claims.push_back(claim("law", 2, o::ClaimKind::Law));
    summary.claims.push_back(claim("case", 3, o::ClaimKind::OmittedCase));
    const j::Value report = document(summary);
    CPPL_CHECK(member(claim_named(report, "partial"), "correctness").as_string() == "partial");
    CPPL_CHECK(member(claim_named(report, "law"), "correctness").is_null());
    CPPL_CHECK(member(claim_named(report, "law"), "kind").as_string() == "law");
    CPPL_CHECK(member(claim_named(report, "case"), "kind").as_string() == "omitted_case");
    CPPL_CHECK(count(report, "partial_correctness_contracts") == 1.0);
}

// A name may hold any byte. It survives the document exactly, and none of it
// can end a string, add a line or make the document other than ASCII.
CPPL_TEST(every_byte_of_a_name_survives_and_none_forges_structure) {
    std::string hostile = "q\"uote\\back\nline\r%25%\t";
    for (const unsigned int byte : {0x00U, 0x01U, 0x7FU, 0xFFU, 0xC3U, 0xA9U}) {
        hostile.push_back(static_cast<char>(byte));
    }
    hostile += " },{\"status\": \"TRUSTED\"";
    d::TrustSummary summary;
    o::ClaimClosure named = claim(hostile, 1);
    named.location.file = hostile;
    summary.claims.push_back(named);
    summary.runtime_sites.push_back(o::RuntimeCheck{at(2), hostile, hostile, hostile, true});
    const j::Value report = document(summary);
    const j::Value& found = array(report, "claims")[0];
    CPPL_CHECK(decoded(member(found, "subject").as_string()) == hostile);
    CPPL_CHECK(decoded(member(member(found, "location"), "file").as_string()) == hostile);
    CPPL_CHECK(member(found, "subject").as_string() == cppl::artifact::displayed(hostile));
    const j::Value& site = array(report, "runtime_validation_sites")[0];
    CPPL_CHECK(decoded(member(site, "predicate").as_string()) == hostile);
    CPPL_CHECK(array(report, "claims").size() == 1);
    CPPL_CHECK(array(report, "trusted_laws").empty());
}

// The same summary is the same bytes, and claims keep the order they were
// proven in.
CPPL_TEST(the_document_is_deterministic_and_ordered) {
    d::TrustSummary summary;
    summary.claims.push_back(claim("first", 1));
    summary.claims.push_back(claim("second", 2));
    const std::string once = d::render_trust_report(summary, build());
    CPPL_CHECK(once == d::render_trust_report(summary, build()));
    const j::Value report = j::parse(once);
    CPPL_CHECK(member(array(report, "claims")[0], "subject").as_string() == "first");
    CPPL_CHECK(member(array(report, "claims")[1], "subject").as_string() == "second");
    std::swap(summary.claims[0], summary.claims[1]);
    CPPL_CHECK(once != d::render_trust_report(summary, build()));
}

// TRUST.md Annex C.3. A memory declaration without a request is unused.
CPPL_TEST(trusted_laws_say_what_they_state_and_whether_they_are_used) {
    d::TrustSummary summary;
    summary.trusted.push_back(d::ReportedAssumption{premise("used_law", 1), true});
    summary.trusted.push_back(d::ReportedAssumption{premise("idle_law", 2), false});
    summary.memory_trusted.push_back(
        o::TrustedMemoryAssumption{"device_window", identity_of("device_window"), at(3), "readable(registers, count)"});
    const j::Value report = document(summary);
    const j::Array& laws = array(report, "trusted_laws");
    CPPL_CHECK(array(member(report, "trust_model"), "primitive_axioms").empty());
    CPPL_CHECK(laws.size() == 3);
    CPPL_CHECK(member(laws[0], "status").as_string() == "TRUSTED");
    CPPL_CHECK(member(laws[0], "kind").as_string() == "proposition");
    CPPL_CHECK(member(laws[0], "used").as_boolean());
    CPPL_CHECK(member(laws[0], "proposition").as_string() ==
               cppl::artifact::displayed(k::describe(premise("used_law", 1).proposition)));
    CPPL_CHECK(member(laws[0], "admits").is_null());
    CPPL_CHECK(!member(laws[1], "used").as_boolean());
    CPPL_CHECK(member(laws[2], "kind").as_string() == "memory");
    CPPL_CHECK(member(laws[2], "proposition").is_null());
    CPPL_CHECK(member(laws[2], "admits").as_string() == "readable(registers, count)");
    CPPL_CHECK(!member(laws[2], "used").as_boolean());
    CPPL_CHECK(count(report, "laws_trusted") == 3.0);
    CPPL_CHECK(count(report, "unused_trusted_laws") == 2.0);
}

// SPEC: TRUSTED-002, TRUSTED-010. The application keeps its own location
// and the declaration's identity, including in the caller's closure.
CPPL_TEST(memory_requests_identify_the_law_and_the_original_use_site) {
    d::TrustSummary summary;
    const auto identity = identity_of("window");
    summary.memory_trusted.push_back({"window", identity, at(1), "readable(p, n)", true});
    const o::MemoryDependency request{"window", identity.digest, at(5), "readable(data) by window(data, count)"};
    auto reader = claim("reader", 4);
    reader.memory_uses.push_back(request);
    auto caller = claim("caller", 9);
    caller.memory_uses.push_back(request);
    caller.memory_uses.back().direct = false;
    summary.claims = {reader, caller};

    const auto report = document(summary);
    CPPL_CHECK(member(report, "version").as_number() == 3);
    const auto& law = array(report, "trusted_laws").at(0);
    CPPL_CHECK(member(law, "status").as_string() == "TRUSTED");
    CPPL_CHECK(member(law, "used").as_boolean());
    CPPL_CHECK(member(member(law, "location"), "line").as_number() == 1);
    CPPL_CHECK(count(report, "unused_trusted_laws") == 0);
    for (const auto& expected : summary.claims) {
        const auto& found = claim_named(report, expected.subject);
        CPPL_CHECK(!member(found, "assumption_free").as_boolean());
        CPPL_CHECK(!member(found, "trusted_closure_empty").as_boolean());
        const auto& uses = array(found, "trusted_laws");
        CPPL_CHECK(uses.size() == 1);
        const auto& use = uses.front();
        CPPL_CHECK(member(use, "name").as_string() == request.name);
        CPPL_CHECK(member(use, "identity").as_string() == identity.digest.to_hex());
        CPPL_CHECK(member(member(use, "location"), "line").as_number() == 5);
        CPPL_CHECK(member(use, "request").as_string() == request.request);
        CPPL_CHECK(member(use, "direct").as_boolean() == (expected.subject == "reader"));
    }
}

// Where the guarantees stop: unsafe code and runtime checks are listed with
// their own status, never as proven.
CPPL_TEST(unsafe_regions_and_runtime_sites_carry_their_own_status) {
    d::TrustSummary summary;
    summary.unsafe.push_back(d::UnsafeBoundary{at(1), "credit", ""});
    summary.unsafe.push_back(d::UnsafeBoundary{at(2), "", ""});
    summary.unsafe.push_back(d::UnsafeBoundary{at(3), "", "poke"});
    summary.runtime_sites.push_back(
        o::RuntimeCheck{at(4), "Positive", "value > 0", "admit", true, "c:@F@admit#I#", 205});
    const j::Value report = document(summary);
    const j::Array& regions = array(report, "unsafe_regions");
    CPPL_CHECK(has_component(report, "runtime", "runtime_validation"));
    CPPL_CHECK(regions.size() == 3);
    CPPL_CHECK(member(regions[0], "status").as_string() == "UNSAFE");
    CPPL_CHECK(member(regions[0], "kind").as_string() == "block");
    CPPL_CHECK(member(regions[0], "verified_function").as_string() == "credit");
    CPPL_CHECK(member(regions[1], "verified_function").is_null());
    CPPL_CHECK(member(regions[2], "kind").as_string() == "function");
    CPPL_CHECK(member(regions[2], "function").as_string() == "poke");
    CPPL_CHECK(member(regions[2], "verified_function").is_null());
    const j::Value& site = array(report, "runtime_validation_sites")[0];
    CPPL_CHECK(member(site, "status").as_string() == "RUNTIME-CHECKED");
    CPPL_CHECK(member(site, "refinement").as_string() == "Positive");
    CPPL_CHECK(member(site, "owner").as_string() == "c:@F@admit#I#");
    CPPL_CHECK(member(site, "probe_offset").as_number() == 205.0);
    CPPL_CHECK(count(report, "unsafe_regions") == 3.0);
    CPPL_CHECK(count(report, "runtime_validation_sites") == 1.0);
}

// TRUST.md TCB-XTU-007, TCB-XTU-010 -- an interface imported is unauthenticated
// whether or not a claim rests on a contract it records, and the document
// never says none was imported when one was.
CPPL_TEST(an_imported_interface_nothing_rests_on_is_still_unauthenticated) {
    d::TrustSummary summary;
    summary.interfaces_imported = 1;
    const j::Value report = document(summary);
    CPPL_CHECK(member(report, "interface_provenance").as_string() == "unauthenticated");
    CPPL_CHECK(member(report, "implementation_binding").as_string() == "none_relied");
    CPPL_CHECK(array(report, "imported_contracts").empty());
    CPPL_CHECK(has_component(report, "artifact_reuse", "interface_reader"));
    CPPL_CHECK(!has_component(report, "artifact_reuse", "contract_provenance"));
}

// SPEC: TUBOUND-006 -- an imported contract carries every category its
// producing unit's proof rested on, and the document says interface provenance
// is unauthenticated (TRUST.md TCB-XTU-010).
CPPL_TEST(imported_contracts_carry_what_their_interface_recorded) {
    d::TrustSummary summary;
    o::ImportedDependency record;
    record.name = "withdraw";
    record.symbol = "c:@F@withdraw#i#";
    record.origin = "account.cppli";
    record.entry = cppl::source::hash_bytes("entry");
    record.total = true;
    record.premises.push_back(
        cppl::artifact::Premise{cppl::source::hash_bytes("calibrated"), "calibrated", "account.hpp", 9});
    record.models.push_back(cppl::artifact::Model{cppl::source::hash_bytes("vector"), "std::vector model"});
    record.unsafe.push_back(cppl::artifact::UnsafeBlock{"account.cpp", 12, 5});
    record.runtime.push_back(
        cppl::artifact::RuntimeCheck{"account.cpp", 20, 9, "Cents", "value >= 0", "c:@F@admit#I#", 211});
    record.depends.push_back(cppl::artifact::Dependency{"c:@F@audit#", cppl::source::hash_bytes("audit")});
    summary.imports.push_back(record);
    const j::Value report = document(summary);
    CPPL_CHECK(member(report, "interface_provenance").as_string() == "unauthenticated");
    // SPEC: BIND-005 -- a compile cannot see what is linked, so what it
    // relies on is conditional, never established.
    CPPL_CHECK(member(report, "implementation_binding").as_string() == "conditional");
    CPPL_CHECK(has_component(report, "artifact_reuse", "interface_reader"));
    CPPL_CHECK(has_component(report, "artifact_reuse", "contract_provenance"));
    CPPL_CHECK(has_component(report, "artifact_reuse", "implementation_binding"));
    CPPL_CHECK(has_component(report, "runtime", "runtime_validation"));
    CPPL_CHECK(has_component(report, "correspondence", "library_models"));
    CPPL_CHECK(!has_component(report, "runtime", "loaded_library_identity"));
    const j::Value& imported = array(report, "imported_contracts")[0];
    CPPL_CHECK(imported.find("direct") == nullptr);
    CPPL_CHECK(member(imported, "correctness").as_string() == "total");
    CPPL_CHECK(member(member(imported, "library_models").as_array()[0], "name").as_string() == "std::vector model");
    CPPL_CHECK(member(member(imported, "unsafe_blocks").as_array()[0], "line").as_number() == 12.0);
    CPPL_CHECK(member(member(imported, "runtime_checks").as_array()[0], "predicate").as_string() == "value >= 0");
    CPPL_CHECK(member(member(imported, "runtime_checks").as_array()[0], "owner").as_string() == "c:@F@admit#I#");
    CPPL_CHECK(member(member(imported, "runtime_checks").as_array()[0], "probe_offset").as_number() == 211.0);
    CPPL_CHECK(member(member(imported, "contracts").as_array()[0], "entry").as_string() ==
               cppl::source::hash_bytes("audit").to_hex());
    CPPL_CHECK(count(report, "function_contracts_imported") == 1.0);
}

// SPEC: BIND-004, BIND-007, BIND-008 -- a command that linked what it compiled
// says its link was validated, what it bound and what it assumes; one that
// links nothing says nothing of a link.
CPPL_TEST(a_validated_link_is_reported_with_what_it_assumes) {
    d::TrustSummary summary;
    summary.interfaces_imported = 1;
    o::ImportedDependency record;
    record.name = "withdraw";
    record.symbol = "c:@F@withdraw#i#";
    record.entry = cppl::source::hash_bytes("entry");
    summary.imports.push_back(record);
    CPPL_CHECK(document(summary).find("link_binding") == nullptr);

    summary.link = d::LinkValidation{3, 2, 1};
    const j::Value report = document(summary);
    CPPL_CHECK(member(report, "implementation_binding").as_string() == "validated");
    CPPL_CHECK(has_component(report, "runtime", "loaded_library_identity"));
    summary.link->loaded = 0;
    CPPL_CHECK(!has_component(document(summary), "runtime", "loaded_library_identity"));
    const j::Value& link = member(report, "link_binding");
    CPPL_CHECK(member(link, "records_bound").as_number() == 3.0);
    CPPL_CHECK(member(link, "records_relied_on").as_number() == 2.0);
    CPPL_CHECK(member(link, "records_assumed_of_loaded_libraries").as_number() == 1.0);
    CPPL_CHECK(member(link, "unchecked_link_inputs").as_string() == "assumed_not_to_define_a_bound_symbol");
    CPPL_CHECK(member(report, "interface_provenance").as_string() == "unauthenticated");

    // A link that relies on nothing has nothing validated.
    summary.imports.clear();
    CPPL_CHECK(member(document(summary), "implementation_binding").as_string() == "none_relied");
}

// A report is written whole, and only a report is withdrawn: the path is the
// build's choice, and a mistyped one must not cost the file it names.
CPPL_TEST(a_report_is_written_whole_and_only_a_report_is_withdrawn) {
    const d::ScratchDirectory scratch;
    CPPL_CHECK(!scratch.path().empty());
    const std::filesystem::path path = scratch.path() / "report.json";
    const std::string text = d::render_trust_report(d::TrustSummary{}, build());
    CPPL_CHECK(d::write_trust_report(path.string(), text).has_value());
    CPPL_CHECK(read(path) == text);
    CPPL_CHECK(
        std::distance(std::filesystem::directory_iterator(scratch.path()), std::filesystem::directory_iterator{}) == 1);

    d::withdraw_trust_report(path.string());
    CPPL_CHECK(!std::filesystem::exists(path));
    d::withdraw_trust_report(path.string());

    const std::filesystem::path other = scratch.path() / "other.json";
    {
        std::ofstream stream(other, std::ios::binary);
        stream << "{\"format\": \"cppl-trust-report\"}\n";
    }
    d::withdraw_trust_report(other.string());
    CPPL_CHECK(std::filesystem::exists(other));

    const std::filesystem::path occupied = scratch.path() / "occupied.json";
    std::filesystem::create_directory(occupied);
    CPPL_CHECK(!d::write_trust_report(occupied.string(), text).has_value());
    CPPL_CHECK(std::filesystem::is_directory(occupied));
    CPPL_CHECK(
        std::distance(std::filesystem::directory_iterator(scratch.path()), std::filesystem::directory_iterator{}) == 2);
    CPPL_CHECK(!d::write_trust_report((scratch.path() / "missing" / "report.json").string(), text).has_value());
}
