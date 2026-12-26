#include "profile_domain.hpp"

#include "arguments.hpp"
#include "code_meaning.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"
#include "library_specification.hpp"
#include "profile_artifacts.hpp"
#include "resource_gate.hpp"
#include "resource_implicit.hpp"
#include "target.hpp"
#include "unit_code.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail {

namespace {

// What a checked definition that makes or deletes dynamic storage rests on
// beyond its certificate: the program models the library's allocation and
// deallocation functions, and a replacement of one that another translation
// unit defines is program code no compile of this unit sees (SPEC.md MEM-056,
// TRUST.md TCB-RES-002).
constexpr std::string_view kAllocationFunctions =
    "it relies on the allocation and deallocation functions that run behaving as C++ requires of them "
    "([new.delete.single], [new.delete.array], [res.on.functions]): the library's do, and a replacement another "
    "translation unit defines is assumed to (SPEC.md MEM-056)";

bool uses_dynamic_storage(const resource::Function& program) {
    return std::ranges::any_of(program.nodes, [](const resource::Node& node) {
        const auto* acquire = std::get_if<resource::Acquire>(&node.operation);
        const auto* release = std::get_if<resource::Release>(&node.operation);
        return (acquire != nullptr && acquire->storage == resource::StorageKind::Dynamic) ||
               (release != nullptr && release->form != resource::ReleaseForm::ScopeEnd);
    });
}

DefinitionKind convert(clangbridge::RuntimeDefinitionKind kind) {
    switch (kind) {
        case clangbridge::RuntimeDefinitionKind::Function:
            return DefinitionKind::Function;
        case clangbridge::RuntimeDefinitionKind::StaticStorage:
            return DefinitionKind::StaticStorage;
        case clangbridge::RuntimeDefinitionKind::ExplicitInstantiation:
            return DefinitionKind::ExplicitInstantiation;
        case clangbridge::RuntimeDefinitionKind::FileScopeAssembly:
            return DefinitionKind::FileScopeAssembly;
        case clangbridge::RuntimeDefinitionKind::Unclassified:
            return DefinitionKind::Unclassified;
    }
    return DefinitionKind::Unclassified;
}

// Options that change what is linked, where a library is looked for, or where
// and how the program starts. Each would put code in the linked domain that no
// evidence binds, or change its roots, so the closure cannot account for it
// until library evidence is bound (RFC 0032 CLI-030). Matched as written:
// the option alone, or with its value joined.
constexpr auto kLinkPrefixes = std::to_array<std::string_view>({
    "-l",
    "-L",
    "-Wl,",
    "-B",
    "-fuse-ld=",
    "--ld-path=",
    "-T",
    "-Xlinker",
    "--for-linker",
    "--force-link",
    "-force_load",
    "-framework",
    "-weak_framework",
    "-weak_library",
    "-weak-l",
    "-reexport",
    "-lazy_",
    "-filelist",
    "-bundle_loader",
    "-dylib_file",
    "-exported_symbols_list",
    "-unexported_symbols_list",
    "-Xoffload-linker",
    "--library-directory",
    "-rpath",
});
constexpr auto kLinkWords = std::to_array<std::string_view>({
    "-e",
    "-u",
    "-z",
    "-r",
    "-nostartfiles",
    "-nostdlib",
    "-nostdlib++",
    "-nodefaultlibs",
    "-rdynamic",
    "-init",
    "-undefined",
    "--entry",
});

// Options that have the compiler put code into every definition, or change
// what it emits in a way no C++ semantics describes: instrumentation, whose
// calls run code nothing checks, and plugins and raw frontend options (MSP-002,
// MSP-050). Clang's own `--profile` among them keeps its meaning: it reaches
// Clang unchanged, and the profile refuses the mcount calls it inserts.
constexpr auto kEmissionPrefixes = std::to_array<std::string_view>({
    "-fsanitize=",
    "-fsanitize-coverage",
    "-fprofile-generate",
    "-fprofile-instr-generate",
    "-fcs-profile-generate",
    "-finstrument-function",
    "-fxray-instrument",
    "-fpatchable-function-entry",
    "-fplugin=",
    "-fpass-plugin=",
});
constexpr auto kEmissionWords = std::to_array<std::string_view>({
    "-p",
    "-pg",
    "--profile",
    "-fprofile-arcs",
    "-ftest-coverage",
    "--coverage",
    "-mfentry",
    "-mrecord-mcount",
    "-mnop-mcount",
    "-Xclang",
    "-mllvm",
});

// Options that have the compile read declarations from a precompiled header
// or a module, whose definitions the preprocessed text the runtime domain is
// read from does not hold. A forced include among them, since Clang reads a
// precompiled form of the header in its place where one is found.
constexpr auto kUnreadPrefixes = std::to_array<std::string_view>({
    "-include",
    "-fmodule-file=",
    "-fmodules",
    "-fcxx-modules",
    "-fmodule-map-file=",
    "-fimplicit-module-maps",
    "-fprebuilt-module-path=",
    "-fprebuilt-implicit-modules",
    "-fmodule-name=",
    "--precompile",
});
constexpr auto kUnreadWords = std::to_array<std::string_view>({"-emit-module", "-emit-module-interface"});

bool matches(std::string_view argument, const auto& prefixes, const auto& words) {
    return std::ranges::contains(words, argument) ||
           std::ranges::any_of(prefixes, [argument](std::string_view prefix) { return argument.starts_with(prefix); });
}

std::string profile_of(const Domain& domain) {
    return std::string(describe(domain.policy)) + " profile: ";
}

std::string written(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

void report(diagnostics::Engine& engine, diagnostics::Severity severity, diagnostics::Category category,
            std::string message, source::SourceLocation location, std::vector<diagnostics::Note> notes = {}) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = severity;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    diagnostic.location = std::move(location);
    diagnostic.notes = std::move(notes);
    engine.report(std::move(diagnostic));
}

void exclude_once(Domain& domain, Exclusion exclusion) {
    const bool known = std::ranges::any_of(domain.exclusions, [&exclusion](const Exclusion& existing) {
        return existing.subject == exclusion.subject && existing.reason == exclusion.reason;
    });
    if (!known) {
        domain.exclusions.push_back(std::move(exclusion));
    }
}

// The configuration the library models are bound to in `input`, read from
// what the unit defines once preprocessed as it is compiled, after its own
// standard-library headers, which alone define the library's macros (SPEC.md
// STDOBL-044, STDOBL-063). Where the unit shows none, why not, by name.
LibraryModels library_models(const Options& options, const Input& input) {
    LibraryModels bound;
    bound.unit = input.path;
    const std::expected<std::string, std::string> dump =
        unit_macros(options.clang, base_arguments(options), input.type, input.path);
    if (!dump) {
        bound.refusal = "what the unit defines could not be read: " + dump.error();
        return bound;
    }
    const auto macros = library_definitions(*dump);
    const std::expected<resource::models::Configuration, std::string> configuration =
        resource::models::read_configuration(macros);
    if (!configuration) {
        bound.refusal = configuration.error();
        return bound;
    }
    bound.configuration = resource::models::describe(*configuration);
    bound.binding = resource::models::configuration_component(*configuration);
    return bound;
}

} // namespace

void scan_unit(const Options& options, const Input& input, const std::string& analyzed,
               const std::vector<UnsafeBoundary>& unsafe, Domain& domain, std::string_view runtime_digest,
               BoundaryScan* boundaries, const ProfileInputs& inputs) {
    const DerivedResourceContracts& contracts = inputs.resource_contracts;
    // What the driver compiles with and libclang does not read is outside the
    // analysis, and an option it adds outside the closure: the environment
    // variable by which the driver edits its arguments, and its configuration
    // files, which the closure does not read for the options they add
    // (TRUST.md TCB-CLANG-006).
    if (const std::optional<std::string> variable = argument_editing_environment()) {
        exclude_once(domain, Exclusion{"the environment variable " + *variable,
                                       "the Clang driver edits the arguments it compiles the program with by it, and "
                                       "neither the runtime domain's analysis nor its closure reads it",
                                       {},
                                       false});
        return;
    }
    // The profile reads C++ and Objective-C++ that compiles to code.
    if (input.language == Language::Unsupported) {
        domain.exclusions.push_back(Exclusion{"'" + input.path + "'",
                                              "it is compiled as '" + input.type + "', selected by '" +
                                                  input.selected_by + "', a language the profile does not read",
                                              {},
                                              false});
        return;
    }
    if (input.is_header) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'",
            "a header compiled on its own is a precompiled header, whose declarations a unit reads without their text",
            {},
            false});
        return;
    }
    const std::expected<CompileTarget, std::string> target =
        compile_target(options.clang, base_arguments(options), input.language);
    if (!target) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'", "what the driver compiles it for could not be read: " + target.error(), {}, false});
        return;
    }
    for (const std::string& file : target->configuration_files) {
        exclude_once(domain, Exclusion{"the configuration file '" + file + "'",
                                       "the Clang driver reads options from it, which the closure does not account for",
                                       {},
                                       false});
    }
    // The analysis is made for the target, language mode and configuration
    // the program is compiled with, as a unit holding C++L is analyzed.
    clangbridge::RuntimeDomainRequest request;
    request.path = analyzed;
    request.language = preprocessed_type(input.language);
    request.arguments = analysis_arguments(base_arguments(options), *target);
    // Ordinary input may be preprocessed again by the native driver. It must
    // not inherit a certificate about this snapshot. Objective-C++ has its
    // own runtime semantics and is outside this initial certificate slice.
    request.observe_boundaries = boundaries != nullptr;
    request.certify_runtime = !runtime_digest.empty() && input.language == Language::Cpp;
    for (const UnsafeBoundary& boundary : unsafe) {
        (boundary.function.empty() ? request.unsafe_blocks : request.unsafe_functions).push_back(boundary.location);
    }
    // The lowering of each certified definition is given the summaries the
    // verified definitions state; the gate checks each program's own contract
    // against them and ties each to its definition (SPEC.md MEM-059).
    for (const auto& [symbol, derived] : contracts) {
        if (request.certify_runtime && derived.summary) {
            request.resource_summaries.emplace(symbol, *derived.summary);
        }
    }
    // A modeled program that may iterate is admitted only where the ordinary
    // verification proved that each loop of its definition ends (MEM-060).
    if (request.certify_runtime) {
        request.terminating_loops = inputs.terminating;
    }
    auto scanned = clangbridge::scan_runtime_domain(request);
    if (!scanned) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'", "its runtime domain could not be analyzed: " + scanned.error(), {}, false});
        return;
    }
    if (!scanned->errors.empty()) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'",
            "Clang could not analyze the program compiled for it, so which of its definitions run is not known: " +
                scanned->errors.front(),
            {},
            false});
        return;
    }
    if (scanned->target != target->effective) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'", "the runtime-domain target differs from the native compile target", {}, false});
        return;
    }
    if (request.certify_runtime && scanned->runtime_digest != runtime_digest) {
        domain.exclusions.push_back(Exclusion{
            "'" + input.path + "'", "the runtime-domain scan did not read the checked erased bytes", {}, false});
        return;
    }
    if (boundaries != nullptr) {
        boundaries->complete = !scanned->truncated && target->configuration_files.empty();
        boundaries->sites = std::move(scanned->boundaries);
    }
    const std::string configuration =
        target->effective + ";" + target->language.identity() + ";" + std::string(describe(domain.policy));
    // Every function of the unit with a modeled program is certified in one
    // document, since a call is checked against its callee's own certificate
    // (SPEC.md MEM-058). A successful lowering is not evidence: coverage is
    // assigned only after independent logical and resource replay, for the
    // exact runtime bytes and the resolved definition's identity.
    // A function with no program is given to the gate too, with why, so a
    // call of it says why its caller is not covered.
    std::vector<RuntimeFunction> certified;
    std::vector<std::size_t> certified_of(scanned->definitions.size(), scanned->definitions.size());
    for (std::size_t index = 0; index < scanned->definitions.size(); ++index) {
        const clangbridge::RuntimeDefinition& found = scanned->definitions[index];
        if (!request.certify_runtime || found.kind != clangbridge::RuntimeDefinitionKind::Function ||
            found.symbol.empty()) {
            continue;
        }
        RuntimeFunction function{nullptr, found.name, found.location, found.symbol, found.reason};
        if (found.unsafe) {
            function.refusal = "it is declared unsafe, so its body runs unchecked";
        } else if (!found.unsafe_blocks.empty()) {
            function.refusal = "it contains an unsafe block, which runs unchecked";
        } else if (found.resource_program) {
            function.program = &*found.resource_program;
            certified_of[index] = certified.size();
        } else if (contracts.contains(found.symbol)) {
            // Why its contract is not modeled, or not its own, says more than
            // why its lowering refused it (MEM-059).
            certified_of[index] = certified.size();
        }
        certified.push_back(std::move(function));
    }
    const std::vector<RuntimeJudgment> judged = judge_runtime_unit(certified, runtime_digest, configuration, contracts);
    for (std::size_t index = 0; index < scanned->definitions.size(); ++index) {
        const clangbridge::RuntimeDefinition& found = scanned->definitions[index];
        Definition definition;
        definition.kind = convert(found.kind);
        definition.name = found.name;
        definition.symbol = found.symbol;
        definition.location = found.location;
        definition.coverage = found.unsafe ? Coverage::DeclaredUnsafe : Coverage::NotModeled;
        definition.reason = found.reason;
        definition.external = found.external;
        definition.main = found.main;
        if (const auto derived = contracts.find(found.symbol); derived != contracts.end() && derived->second.summary) {
            const resource::Summary& stated = *derived->second.summary;
            definition.entry_contract = !stated.pre.chunks.empty() || !stated.pre.guarded.empty() ||
                                        !stated.pre.releases.empty() || !stated.preconditions.empty() ||
                                        !stated.live.empty();
        }
        // So does a destructor's or member function's summary of the object
        // `this` designates (MEM-065, MEM-067).
        if (found.resource_program && implicit_entry_contract(*found.resource_program)) {
            definition.entry_contract = true;
        }
        if (certified_of[index] < judged.size()) {
            const auto& checked = judged[certified_of[index]].result;
            if (checked) {
                definition.coverage = Coverage::Checked;
                definition.reason.clear();
                // What its coverage rests on of the verification, named
                // beside its verdict (SPEC.md MEM-060, TRUST.md TCB-RES-009).
                if (!found.terminating_loops.empty()) {
                    definition.reason = "it relies on the proof, by the kernel in its verification, that its loop";
                    definition.reason += found.terminating_loops.size() == 1 ? " at " : "s at ";
                    for (std::size_t loop = 0; loop < found.terminating_loops.size(); ++loop) {
                        definition.reason += (loop == 0 ? "" : ", ") + source::describe(found.terminating_loops[loop]);
                    }
                    definition.reason += found.terminating_loops.size() == 1 ? " ends" : " end";
                    definition.reason += " (SPEC.md MEM-060)";
                }
                if (found.resource_program && uses_dynamic_storage(found.resource_program->program)) {
                    definition.reason += definition.reason.empty() ? "" : "; ";
                    definition.reason += kAllocationFunctions;
                }
            } else {
                definition.reason = checked.error();
                definition.refused_by = judged[certified_of[index]].rule;
            }
        }
        // An unsafe block within a function declared unsafe is part of its
        // region, not a boundary of its own.
        if (!found.unsafe) {
            for (const source::SourceLocation& block : found.unsafe_blocks) {
                definition.dependencies.push_back(Dependency{DependencyKind::UnsafeCode, {}, block});
            }
        }
        domain.definitions.push_back(std::move(definition));
    }
    if (domain.policy != Policy::Ordinary)
        domain.libraries.push_back(library_models(options, input));
}

// A profile covers every runtime definition (MEM-036, MEM-043). A proof
// about one copy of an inline function cannot cover a call that the linker
// resolves to a different copy. Read the same runtime inputs as scan_unit.
// Compare all external definitions, including callees and initializers,
// because a name in a body stands for the definition the link selects.
void check_shared_definitions(const Options& options, const std::vector<std::string>& programs,
                              const std::filesystem::path& scratch, std::string_view target, Domain& domain) {
    if (domain.scope == Scope::Modular || options.inputs.size() < 2 || !domain.exclusions.empty()) {
        return;
    }
    struct DefinitionSite {
        std::string path;
        std::optional<CodeMeaning> meaning;
    };
    std::map<std::string, DefinitionSite> definitions;
    const auto arguments = runtime_arguments(base_arguments(options), target);
    for (std::size_t index = 0; index < options.inputs.size(); ++index) {
        const Input& input = options.inputs[index];
        const auto refuse = [&](std::string reason) {
            domain.exclusions.push_back(Exclusion{"'" + input.path + "'", std::move(reason), {}, false});
        };
        if (index >= programs.size() || programs[index].empty()) {
            refuse("its runtime program is unavailable for comparison");
            return;
        }
        // Ask for definitions before optimization can inline or discard
        // them. Clang emits available_externally bodies at -O1.
        auto command = arguments;
        command.insert(command.end(),
                       {"-O1", "-Xclang", "-disable-llvm-passes", "-Xclang", "-mno-constructor-aliases", "-w", "-S",
                        "-emit-llvm", "-x", preprocessed_type(input.language), programs[index], "-o", "-"});
        auto text = ask_driver(options.clang, command, scratch / ("definitions-" + std::to_string(index) + ".ll"));
        if (!text) {
            refuse("Clang's definitions for the profile link cannot be read whole");
            return;
        }
        auto code = UnitCode::read(std::move(*text), {});
        if (!code || !code->understood()) {
            refuse("the definitions for the profile link cannot be compared" +
                   (code ? std::string{} : ": " + code.error()));
            return;
        }
        Meanings meanings(*code);
        for (const auto& [symbol, definition] : code->definitions()) {
            if (definition.internal) {
                continue;
            }
            auto meaning = meanings.of(symbol);
            const auto prior = definitions.find(symbol);
            if (prior == definitions.end()) {
                definitions.emplace(symbol, DefinitionSite{input.path, std::move(meaning)});
            } else if (!meaning || meaning != prior->second.meaning) {
                refuse("cannot establish a common implementation of '" + symbol + "' with '" + prior->second.path +
                       "' (SPEC.md MEM-043)");
                return;
            }
        }
    }
}

// What the domain declares, its scope, and what its closure cannot account for
// (SPEC.md MEM-039, MEM-043, MEM-044).
void close_domain(const Options& options, const TrustSummary& summary, Domain& domain) {
    for (const ReportedAssumption& law : summary.trusted) {
        domain.declared.push_back(Dependency{DependencyKind::TrustedLaw, law.premise.name, law.premise.location});
    }
    for (const obligations::TrustedMemoryAssumption& law : summary.memory_trusted) {
        domain.declared.push_back(Dependency{DependencyKind::TrustedMemoryLaw, law.name, law.location});
    }
    judge_imports(options, domain);

    // A command that links makes a claim about what it links; one that only
    // compiles makes a modular claim (MSP-043).
    const bool links = options.command == Command::Build && !options.compile_only;
    if (links) {
        const bool shared = std::ranges::any_of(options.arguments, [](const std::string& argument) {
            return argument == "-shared" || argument == "-dynamiclib";
        });
        domain.scope = shared ? Scope::SharedLibrary : Scope::Executable;
    }
    // A function whose resource contract requires something of its caller is
    // shown safe only for checked callers. An unsafe function of the domain
    // may call it without meeting the contract, so its coverage rests on each
    // (MSP-044, SPEC.md MEM-059); a caller outside the domain makes it an
    // open entry, which the claim accounts for.
    std::vector<Dependency> unchecked;
    for (const Definition& definition : domain.definitions) {
        if (definition.kind == DefinitionKind::Function && definition.coverage == Coverage::DeclaredUnsafe) {
            unchecked.push_back(Dependency{DependencyKind::UnsafeCode, definition.name, definition.location});
        }
    }
    for (Definition& definition : domain.definitions) {
        if (definition.entry_contract && definition.coverage == Coverage::Checked) {
            definition.dependencies.insert(definition.dependencies.end(), unchecked.begin(), unchecked.end());
        }
    }

    std::vector<bool> compiled(options.arguments.size(), false);
    for (const Input& input : options.inputs) {
        if (input.argument_index < compiled.size()) {
            compiled[input.argument_index] = true;
        }
    }
    for (const std::size_t index : options.positional) {
        if (index >= compiled.size() || compiled[index]) {
            continue;
        }
        domain.exclusions.push_back(Exclusion{
            "'" + options.arguments[index] + "'",
            links ? "it is linked into the program, and no evidence binds what it implements to the checked domain "
                    "(RFC 0031 MSP-043, RFC 0032 CLI-030)"
                  : "it is handed to the compile without C++L, so nothing of it is in the checked domain (RFC 0031 "
                    "MSP-041, RFC 0032 CLI-022)",
            {},
            false});
    }

    // What `-Wp,` and `-Xpreprocessor` hand on reaches the compile of a unit
    // without C++L, and not the preprocessed text the domain is read from.
    if (const std::optional<HandedOption> handed = handed_options(options.arguments).other) {
        domain.exclusions.push_back(
            Exclusion{"'" + handed->written + "'",
                      "it hands the compiler the option '" + handed->option +
                          "', which the runtime domain was not analyzed with (RFC 0031 MSP-041)",
                      {},
                      false});
    }

    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        const std::string& argument = options.arguments[index];
        if (argument.starts_with('@')) {
            domain.exclusions.push_back(
                Exclusion{"'" + argument + "'",
                          "the arguments a response file holds are not the ones the runtime domain was analyzed with",
                          {},
                          false});
            continue;
        }
        if (!argument.starts_with('-') || argument == "-") {
            continue;
        }
        if (matches(argument, kUnreadPrefixes, kUnreadWords)) {
            domain.exclusions.push_back(
                Exclusion{"'" + argument + "'",
                          "it has the compile read declarations from a precompiled header or a module, whose "
                          "definitions the runtime domain is not read from (RFC 0031 MSP-041)",
                          {},
                          false});
        } else if (matches(argument, kEmissionPrefixes, kEmissionWords)) {
            domain.exclusions.push_back(Exclusion{
                "'" + argument + "'",
                "it has the compiler emit code into the program that C++ semantics does not describe and nothing "
                "checks (RFC 0031 MSP-002, MSP-050)",
                {},
                false});
        } else if (links && matches(argument, kLinkPrefixes, kLinkWords)) {
            domain.exclusions.push_back(Exclusion{
                "'" + argument + "'",
                "it changes what the program links or where it starts, which the link closure cannot account for until "
                "library evidence is bound (RFC 0031 MSP-042, MSP-043, RFC 0032 CLI-030)",
                {},
                false});
        }
    }
}

// Each refusal by name, and the claim: an error where it is Rejected, so the
// command writes nothing (SPEC.md MEM-037, MEM-042).
Claim decide(const Domain& domain, diagnostics::Engine& engine) {
    using diagnostics::Category;
    using diagnostics::Severity;
    const std::string profile = profile_of(domain);
    for (const Definition& definition : domain.definitions) {
        const std::string named = std::string(describe(definition.kind)) + " '" + definition.name + "'";
        const Verdict verdict = judge(domain.policy, definition);
        if (verdict.outcome == Outcome::Rejected) {
            if (verdict.policy) {
                report(engine, Severity::Error, Category::Policy, profile + named + " is refused: " + verdict.reason,
                       definition.location,
                       {diagnostics::Note{"'--cppl-profile=memory-safe' admits a declared boundary and reports what "
                                          "rests on it as Unchecked",
                                          definition.location}});
            } else {
                // Not modeled, or modeled and not established by the check
                // (RFC 0031 section 10); neither is a finding that it is unsafe.
                std::string note = definition.refused_by.empty()
                                       ? "not modeled: the profile does not check this yet, which is not a finding "
                                         "that it is unsafe"
                                       : "modeled and checked: the profile could not establish that it is "
                                         "memory-safe under SPEC.md " +
                                             definition.refused_by +
                                             "; the resource calculus is sound, not complete, so this is not a "
                                             "finding that it is unsafe";
                report(engine, Severity::Error, Category::UnsupportedSemantics,
                       profile + named + " is not covered: " + verdict.reason +
                           ", so its memory safety cannot be established (RFC 0031 MSP-002, MSP-003)",
                       definition.location, {diagnostics::Note{std::move(note), definition.location}});
            }
        }
        // Each boundary a definition reaches is named with the definition
        // that reaches it, whatever the definition's own coverage (MSP-027).
        for (const Dependency& dependency : definition.dependencies) {
            const Verdict rests = judge(domain.policy, dependency);
            if (rests.outcome == Outcome::Rejected) {
                std::string message = profile;
                message += subject_of(dependency);
                message += ", which " + named + " reaches, is refused: ";
                message += rests.reason;
                report(engine, Severity::Error, rests.policy ? Category::Policy : Category::UnsupportedSemantics,
                       std::move(message), dependency.location,
                       {diagnostics::Note{"reached through " + named + " (" + written(definition.location) + ")",
                                          definition.location}});
            }
        }
    }
    for (const Dependency& dependency : domain.declared) {
        const Verdict verdict = judge_declared(domain.policy, dependency);
        if (verdict.outcome == Outcome::Rejected) {
            report(engine, Severity::Error, Category::Policy, profile + verdict.reason, dependency.location);
        }
    }
    for (const Exclusion& exclusion : domain.exclusions) {
        report(engine, Severity::Error, exclusion.policy ? Category::Policy : Category::UnsupportedSemantics,
               profile + exclusion.subject + " is refused: " + exclusion.reason, exclusion.location);
    }

    const Claim claim = evaluate(domain);
    const std::size_t total = domain.definitions.size();
    const std::string counted = std::to_string(claim.definitions.at(static_cast<std::size_t>(Outcome::Rejected))) +
                                " of " + std::to_string(total) + " runtime-bearing definitions refused, " +
                                std::to_string(domain.exclusions.size()) + " inputs or options refused";
    if (claim.outcome == Outcome::Rejected) {
        report(engine, Severity::Error, Category::Policy,
               profile + "the memory-safety claim of this compile is Rejected (RFC 0031 MSP-038): " + counted, {});
    } else if (claim.outcome == Outcome::Unchecked) {
        report(engine, Severity::Warning, Category::Policy,
               profile + "the memory-safety claim of this compile is Unchecked (RFC 0031 MSP-038): " +
                   std::to_string(claim.definitions.at(static_cast<std::size_t>(Outcome::Unchecked))) + " of " +
                   std::to_string(total) +
                   " runtime-bearing definitions run unchecked; '--cppl-trust-report' names them",
               {});
    }
    return claim;
}

} // namespace cppl::driver::detail
