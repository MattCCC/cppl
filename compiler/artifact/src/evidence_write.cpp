#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_writer.hpp"

#include <cstdint>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <vector>

namespace cppl::artifact {

using detail::Writer;

std::string detail::document_text(const EvidenceDocument& document, const detail::Numbers* numbers) {
    Writer writer;
    writer.numbers = numbers;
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

std::string write_evidence(const EvidenceDocument& document) {
    return detail::document_text(document, nullptr);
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
