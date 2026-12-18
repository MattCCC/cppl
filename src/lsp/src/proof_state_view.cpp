#include "cppl/lsp/proof_state_view.hpp"

#include "cppl/driver/buffer_compile.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/lsp/document.hpp"
#include "cppl/lsp/editor_view.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::lsp {

namespace {

// The statement whose keyword is at `offset`, searched through arms and the
// nested proofs of `let`.
const frontend::ProofStatement* statement_at(const std::vector<frontend::ProofStatement>& statements,
                                             std::size_t offset) {
    for (const frontend::ProofStatement& statement : statements) {
        const source::ByteSpan& keyword = statement.keyword;
        if (keyword.length != 0 && offset >= keyword.offset && offset <= keyword.end()) {
            return &statement;
        }
        for (const frontend::ProofArm& arm : statement.arms) {
            if (const frontend::ProofStatement* nested = statement_at(arm.statements, offset)) {
                return nested;
            }
        }
        if (const frontend::ProofStatement* nested = statement_at(statement.body, offset)) {
            return nested;
        }
    }
    return nullptr;
}

struct Recorded {
    const obligations::ProofTrace* proof = nullptr;
    std::size_t state = 0;
};

// The state recorded where `location` is. One without a statement is a goal
// nothing is written for, which is stated at a statement that is not its own.
std::optional<Recorded> recorded_at(const Document& document, const source::SourceLocation& location) {
    const std::string file = normal_path(location.file);
    for (const driver::ObligationRecord& record : document.obligations()) {
        for (const obligations::ProofTrace& proof : record.proofs) {
            for (std::size_t index = 0; index < proof.states.size(); ++index) {
                const obligations::ProofState& state = proof.states[index];
                if (!state.statement.empty() && state.location.line == location.line &&
                    state.location.column == location.column && normal_path(state.location.file) == file) {
                    return Recorded{&proof, index};
                }
            }
        }
    }
    return std::nullopt;
}

void describe_goal(const obligations::ProofState& state, const std::string& indent, std::string& markdown) {
    for (const obligations::ProofPremise& premise : state.premises) {
        markdown += indent + "- given ";
        if (!premise.name.empty()) {
            markdown += "`" + premise.name + "` : ";
        }
        markdown += "`" + premise.proposition + "`\n";
    }
    for (const std::string& assumption : state.assumptions) {
        markdown.append(indent).append("- assuming `").append(assumption).append("`\n");
    }
    markdown += indent + "- to prove `" + state.goal + "`\n";
}

} // namespace

std::optional<Hover> proof_state_hover(const Document& document, std::size_t offset) {
    const frontend::Syntax* syntax = document.syntax();
    if (syntax == nullptr || !document.verified() || document.verified_version() != document.version()) {
        return std::nullopt;
    }
    const frontend::ProofStatement* statement = nullptr;
    for (const frontend::ProofDeclaration& proof : syntax->proofs) {
        statement = statement_at(proof.statements, offset);
        if (statement != nullptr) {
            break;
        }
    }
    if (statement == nullptr) {
        return std::nullopt;
    }
    const std::optional<Recorded> found = recorded_at(document, statement->location);
    if (!found.has_value()) {
        return std::nullopt;
    }

    const obligations::ProofTrace& proof = *found->proof;
    const obligations::ProofState& state = proof.states[found->state];
    std::string markdown = "**proof state** at `" + state.statement + "`\n\n";
    if (!state.variables.empty()) {
        markdown += "Over ";
        for (std::size_t index = 0; index < state.variables.size(); ++index) {
            const obligations::ProofVariable& variable = state.variables[index];
            markdown += index == 0 ? "`" : ", `";
            markdown += variable.name + " : " + variable.type + "`";
        }
        markdown += ".\n\n";
    }
    describe_goal(state, "", markdown);

    std::vector<const obligations::ProofState*> left;
    for (const obligations::ProofState& each : proof.states) {
        if (each.parent == found->state) {
            left.push_back(&each);
        }
    }
    markdown += "\n";
    if (state.outcome == obligations::GoalOutcome::Refused) {
        markdown += "The statement is refused; its diagnostic says why.";
    } else if (!left.empty()) {
        markdown += "It leaves:\n\n";
        for (const obligations::ProofState* each : left) {
            const bool named = !each->branch.empty();
            if (named) {
                markdown += "- " + each->branch + "\n";
            }
            describe_goal(*each, named ? "  " : "", markdown);
            if (each->statement.empty()) {
                markdown += std::string(named ? "  " : "") + "- no statement is written for this goal\n";
            }
        }
        if (!proof.accepted) {
            markdown += "\nThe kernel did not accept this proof.";
        }
    } else if (state.outcome == obligations::GoalOutcome::Offered) {
        markdown += proof.accepted ? "It closes the goal, in a proof the kernel accepted."
                                   : "It offers evidence for the goal, in a proof the kernel did not accept.";
    } else {
        markdown += "It leaves its goal open.";
    }
    if (proof.truncated) {
        markdown += "\n\nThe proof has more goals than were recorded, so this may not be all of them.";
    }

    const PositionMapper mapper(document.text());
    return Hover{std::move(markdown), Range{mapper.byte_offset_to_position(statement->keyword.offset),
                                            mapper.byte_offset_to_position(statement->keyword.end())}};
}

} // namespace cppl::lsp
