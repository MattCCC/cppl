#include "explain_states.hpp"

#include "cppl/obligations/proof_states.hpp"
#include "cppl/source/location.hpp"
#include "report_json.hpp"

#include <cstddef>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

namespace {

// A proof as an indented outline: each goal, the statement given it, and what
// that statement left, with each of several goals under a heading of its own.
class Outline {
  public:
    Outline(const obligations::ProofTrace& proof, std::ostream& out)
        : proof_(proof),
          out_(out),
          left_(proof.states.size()) {
        for (std::size_t index = 0; index < proof.states.size(); ++index) {
            if (const std::optional<std::size_t> parent = proof.states[index].parent; parent.has_value()) {
                left_[*parent].push_back(index);
            }
        }
    }

    void print() {
        if (proof_.states.empty()) {
            return;
        }
        goal(0, kIndent);
        follow(0, kIndent);
        if (proof_.truncated) {
            line(kIndent, "the proof has more goals than the " + std::to_string(proof_.states.size()) + " shown");
        }
    }

  private:
    static constexpr std::size_t kIndent = 4;

    void line(std::size_t indent, const std::string& text) {
        out_ << std::string(indent, ' ') << text << "\n";
    }

    void goal(std::size_t index, std::size_t indent) {
        const obligations::ProofState& state = proof_.states[index];
        for (const obligations::ProofPremise& premise : state.premises) {
            line(indent, "given " + (premise.name.empty() ? "" : premise.name + " : ") + premise.proposition);
        }
        for (const std::string& assumption : state.assumptions) {
            line(indent, "assuming " + assumption);
        }
        line(indent, "to prove " + state.goal);
    }

    // The statement written for the goal at `index`, then what it left.
    void follow(std::size_t index, std::size_t indent) {
        std::optional<std::size_t> at = index;
        while (at.has_value()) {
            const obligations::ProofState& state = proof_.states[*at];
            line(indent, written_at(state.location) + ": " +
                             (state.statement.empty() ? "no statement is written for this goal" : state.statement));
            if (state.outcome == obligations::GoalOutcome::Refused) {
                line(indent + 2, "refused: the error reported here says why");
            } else if (state.outcome == obligations::GoalOutcome::Offered && left_[*at].empty()) {
                line(indent + 2, proof_.accepted
                                     ? "closes the goal"
                                     : "offers evidence for the goal, in a proof the kernel did not accept");
            }
            std::optional<std::size_t> next;
            for (const std::size_t left : left_[*at]) {
                if (proof_.states[left].branch.empty()) {
                    next = left;
                    continue;
                }
                line(indent + 2, proof_.states[left].branch + ":");
                goal(left, indent + 4);
                follow(left, indent + 4);
            }
            if (next.has_value()) {
                goal(*next, indent + 2);
            }
            at = next;
        }
    }

    [[nodiscard]] std::string written_at(const source::SourceLocation& location) const {
        const std::string position = std::to_string(location.line) + ":" + std::to_string(location.column);
        return location.file == proof_.location.file ? position : location.file + ":" + position;
    }

    const obligations::ProofTrace& proof_;
    std::ostream& out_;
    std::vector<std::vector<std::size_t>> left_;
};

std::string_view spelled(obligations::GoalOutcome outcome) {
    switch (outcome) {
        case obligations::GoalOutcome::Offered:
            return "offered";
        case obligations::GoalOutcome::Refused:
            return "refused";
        case obligations::GoalOutcome::Open:
            return "open";
    }
    return "open";
}

void write_state(Writer& json, const obligations::ProofState& state) {
    json.begin_object();
    json.key("parent");
    if (state.parent.has_value()) {
        json.number(*state.parent);
    } else {
        json.null();
    }
    json.key("branch");
    optional_string(json, state.branch);
    json.key("location");
    location(json, state.location);
    json.key("variables");
    json.begin_array();
    for (const obligations::ProofVariable& variable : state.variables) {
        json.begin_object();
        json.key("name");
        json.string(variable.name);
        json.key("type");
        json.string(variable.type);
        json.end_object();
    }
    json.end_array();
    json.key("premises");
    json.begin_array();
    for (const obligations::ProofPremise& premise : state.premises) {
        json.begin_object();
        json.key("name");
        optional_string(json, premise.name);
        json.key("proposition");
        json.string(premise.proposition);
        json.end_object();
    }
    json.end_array();
    json.key("assumptions");
    json.begin_array();
    for (const std::string& assumption : state.assumptions) {
        json.string(assumption);
    }
    json.end_array();
    json.key("to_prove");
    json.string(state.goal);
    json.key("statement");
    optional_string(json, state.statement);
    json.key("evidence");
    json.string(spelled(state.outcome));
    json.end_object();
}

} // namespace

void print_proof_states(const obligations::ProofTrace& proof, std::ostream& out) {
    Outline(proof, out).print();
}

void write_proof_states(Writer& json, const std::vector<obligations::ProofTrace>& proofs) {
    json.begin_array();
    for (const obligations::ProofTrace& proof : proofs) {
        json.begin_object();
        json.key("name");
        json.string(proof.name);
        json.key("location");
        location(json, proof.location);
        json.key("accepted");
        json.boolean(proof.accepted);
        json.key("truncated");
        json.boolean(proof.truncated);
        json.key("states");
        json.begin_array();
        for (const obligations::ProofState& state : proof.states) {
            write_state(json, state);
        }
        json.end_array();
        json.end_object();
    }
    json.end_array();
}

} // namespace cppl::driver::detail
