#include "memory_safety_report.hpp"

#include "cppl/driver/memory_safety.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <ostream>
#include <string>
#include <string_view>

namespace cppl::driver::detail {

namespace {

std::string written(const source::SourceLocation& location) {
    if (!location.is_valid()) {
        return "no location";
    }
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

std::string requested(const Domain& domain) {
    std::string text;
    for (const Policy policy : domain.requested) {
        text += (text.empty() ? "" : ", ") + std::string(describe(policy));
    }
    return text;
}

std::string_view scope_text(Scope scope) {
    switch (scope) {
        case Scope::Modular:
            return "modular: the units this command compiles, linked to nothing; a function another unit may call is "
                   "an open entry point";
        case Scope::Executable:
            return "executable: what this command links, closed over main and every unit's initialization and "
                   "teardown";
        case Scope::SharedLibrary:
            return "shared library: what this command links, with every function it exports an open entry point";
    }
    return "modular";
}

} // namespace

void print_memory_safety(const MemorySafety& safety, std::ostream& out) {
    const Domain& domain = safety.domain;
    out << "Memory safety profile:       " << describe(domain.policy) << " (requested: " << requested(domain) << ")\n";
    if (!safety.decided) {
        out << "  claim:                     not decided\n";
        return;
    }
    const Claim& claim = safety.claim;
    out << "  claim:                     " << describe(claim.outcome) << "\n";
    out << "  scope:                     " << scope_text(domain.scope) << "\n";
    out << "  closed:                    " << (claim.closed ? "yes" : "no") << "\n";
    const auto count = [&claim](Outcome outcome) {
        return claim.definitions.at(static_cast<std::size_t>(outcome));
    };
    out << "  runtime-bearing definitions: " << domain.definitions.size() << " (" << count(Outcome::Checked)
        << " checked, " << count(Outcome::Conditional) << " conditional, " << count(Outcome::Unchecked)
        << " unchecked, " << count(Outcome::Rejected) << " rejected)\n";
    for (const Definition& definition : domain.definitions) {
        const Verdict verdict = judge(domain.policy, definition);
        out << "    " << key_of(verdict.outcome) << ": " << describe(definition.kind) << " " << definition.name << " ("
            << written(definition.location) << "), " << verdict.reason << "\n";
        for (const Dependency& dependency : definition.dependencies) {
            const Verdict rests = judge(domain.policy, dependency);
            out << "      reaches " << subject_of(dependency) << ", " << key_of(rests.outcome) << ": " << rests.reason
                << "\n";
        }
    }
    out << "  open entry points:         " << claim.open_entries.size() << "\n";
    for (const std::string& entry : claim.open_entries) {
        out << "    " << entry << ", whose memory safety holds only for callers that meet its entry contract\n";
    }
    out << "  declared dependencies:     " << domain.declared.size() << "\n";
    for (const Dependency& dependency : domain.declared) {
        const Verdict verdict = judge_declared(domain.policy, dependency);
        out << "    " << subject_of(dependency) << ", " << key_of(verdict.outcome) << ": " << verdict.reason << "\n";
    }
    // What the library models are bound to in each unit (SPEC.md STDOBL-063).
    // Nothing rests on a model yet, so this changes no claim.
    out << "  library models:            " << domain.libraries.size()
        << (domain.libraries.size() == 1 ? " unit" : " units") << "\n";
    for (const LibraryModels& library : domain.libraries) {
        if (library.refusal.empty()) {
            out << "    '" << library.unit << "': bound to " << library.configuration << " (" << library.binding
                << ")\n";
        } else {
            out << "    '" << library.unit << "': no model applies: " << library.refusal << "\n";
        }
    }
    // Every claim rests on these, checked or not, and nothing in them is
    // particular to the program (MSP-052).
    out << "  baseline:                  version " << kBaselineVersion << "\n";
    for (const BaselineAssumption& assumption : baseline()) {
        out << "    " << assumption.identity << ": " << assumption.statement << "\n";
    }
    out << "\n";
}

void print_memory_safety_status(const MemorySafety& safety, std::ostream& out) {
    out << "memory safety (" << describe(safety.domain.policy)
        << "): " << (safety.decided ? std::string(describe(safety.claim.outcome)) : std::string("not decided")) << "\n";
}

} // namespace cppl::driver::detail
