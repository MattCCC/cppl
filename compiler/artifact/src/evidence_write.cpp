#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "evidence_writer.hpp"

#include <cstdint>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

using detail::Writer;

using detail::ObligationView;

namespace {

void begin_document(Writer& writer, std::string_view kernel_version, std::string_view core_version,
                    bool typed = false) {
    writer.open(kEvidenceMagic);
    writer.number(typed ? kTypedEvidenceVersion : kEvidenceVersion);
    writer.line();
    writer.open("kernel");
    writer.string(kernel_version);
    writer.close();
    writer.line();
    writer.open("core");
    writer.string(core_version);
    writer.close();
    writer.line();

    writer.open("definitions");
}

void write_definition(Writer& writer, const kernel::Definition& definition) {
    writer.line();
    writer.open("define");
    writer.number(writer.number_of(definition.id.value));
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

void begin_obligations(Writer& writer) {
    writer.close();
    writer.line();
    writer.open("obligations");
}

void write_obligation(Writer& writer, const ObligationView& obligation) {
    writer.line();
    writer.open(obligation.schema.empty() ? "obligation" : "typed_law");
    if (!obligation.schema.empty())
        writer.string(obligation.schema);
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
    if (obligation.proof != nullptr) {
        writer.open("proof");
        writer.proof(*obligation.proof);
    } else {
        writer.open("trusted");
    }
    writer.close();
    writer.close();
}

std::string finish_document(Writer& writer) {
    writer.close();
    writer.close();
    writer.line();
    return std::move(writer.text);
}
} // namespace

std::string write_evidence(const EvidenceDocument& document) {
    Writer writer;
    bool typed = false;
    for (const auto& entry : document.obligations)
        typed |= !entry.schema.empty();
    begin_document(writer, document.kernel, document.core, typed);
    for (const auto& definition : document.definitions) {
        write_definition(writer, definition);
    }
    begin_obligations(writer);
    for (const auto& entry : document.obligations) {
        write_obligation(writer, {entry.id, entry.origin, entry.subject, entry.location, entry.strategy, entry.goal,
                                  entry.premises, entry.proof ? &*entry.proof : nullptr, entry.schema});
    }
    return finish_document(writer);
}

std::string detail::portable_document(Writer& writer, const std::vector<const kernel::Definition*>& definitions,
                                      const Numbers& numbers, const ObligationView& obligation) {
    writer.numbers = &numbers;
    begin_document(writer, kernel::kKernelVersion, kernel::kFormalCoreVersion);
    for (const auto* definition : definitions) {
        if (writer.overflow) {
            return {};
        }
        write_definition(writer, *definition);
    }
    begin_obligations(writer);
    write_obligation(writer, obligation);
    return finish_document(writer);
}

std::vector<std::uint32_t> called_definitions(const kernel::Proposition& goal, const kernel::ProofTerm* proof) {
    std::vector<std::uint32_t> callees;
    Writer writer;
    writer.callees = &callees;
    writer.proposition(goal);
    if (proof != nullptr) {
        writer.proof(*proof);
    }
    return callees;
}

std::vector<std::uint32_t> called_definitions(const kernel::Definition& definition) {
    std::vector<std::uint32_t> callees;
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
