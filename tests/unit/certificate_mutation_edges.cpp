// The mutants of a certificate's edge proofs and of the edges they prove:
// each edge proof omitted, duplicated, put at another edge or made
// infeasible; each ghost step removed or pointed at another atom; steps that
// would manufacture authority; each discharge forged; an edge given another
// kind, and the exceptional edge of a throwing node dropped (RFC 0031 section
// 12).

#include "certificate_mutation_test_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace certificate_mutation {
namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using Certificate = resource::Certificate;

// The atoms a step on a stored leaf names pointed at others, or at none, and
// what a closed leaf owns changed (MEM-071).
template <typename Step, typename Bump>
void stored_retargets(const Step& ghost, const resource::ResourceState& state, const Bump& bump) {
    for (std::uint32_t other = 0; other <= state.stored.size(); ++other) {
        if (other != ghost.stored) {
            bump("pointed at stored leaf " + std::to_string(other),
                 [other](auto& step) { std::get<Step>(step).stored = other; });
        }
    }
    if constexpr (std::is_same_v<Step, resource::Close>) {
        const auto choices = [&](const std::optional<std::uint32_t>& current, std::size_t held, const char* what,
                                 auto member) {
            for (std::uint32_t other = 0; other <= held; ++other) {
                if (current != other) {
                    bump(std::string("closed over ") + what + " " + std::to_string(other),
                         [other, member](auto& step) { std::get<Step>(step).*member = other; });
                }
            }
            if (current) {
                bump(std::string("closed over no ") + what,
                     [member](auto& step) { (std::get<Step>(step).*member).reset(); });
            }
        };
        choices(ghost.chunk, state.chunks.size(), "chunk", &resource::Close::chunk);
        choices(ghost.token, state.releases.size(), "authority", &resource::Close::token);
        bump("owning one leaf more", [](auto& step) { ++std::get<Step>(step).owns.leaves; });
        bump("owning by another form", [](auto& step) {
            auto& owns = std::get<Step>(step).owns;
            owns.form = owns.form == resource::ReleaseForm::DeleteScalar ? resource::ReleaseForm::DeleteArray
                                                                         : resource::ReleaseForm::DeleteScalar;
        });
        bump("owning indeterminate objects", [](auto& step) {
            auto& owns = std::get<Step>(step).owns;
            owns.state = owns.state == resource::ObjectState::Initialized ? resource::ObjectState::Indeterminate
                                                                          : resource::ObjectState::Initialized;
        });
    }
}

std::string at(std::size_t function, std::size_t node, std::size_t edge) {
    return "function " + std::to_string(function) + " node " + std::to_string(node) + " edge " + std::to_string(edge);
}

bool holds_false(const std::vector<kernel::Proposition>& context) {
    return std::find(context.begin(), context.end(), kernel::Proposition::falsity()) != context.end();
}

// The summary a call names, among the document's.
const resource::Summary* summary_of(const Certificate& certificate, const resource::Callee& callee) {
    for (const auto& function : certificate.functions) {
        const auto& contract = function.program.contract;
        if (contract.symbol == callee.symbol && contract.implementation == callee.implementation) {
            return &contract;
        }
    }
    for (const auto& summary : certificate.imports) {
        if (summary.symbol == callee.symbol && summary.implementation == callee.implementation) {
            return &summary;
        }
    }
    return nullptr;
}

// Whether a node's operation may leave by an exception, so its exceptional
// edge is required (MEM-017, MEM-019).
bool may_throw(const Certificate& certificate, const resource::Function& program, const resource::Node& node) {
    if (const auto* acquire = std::get_if<resource::Acquire>(&node.operation)) {
        return acquire->storage == resource::StorageKind::Dynamic && !acquire->may_return_null &&
               acquire->form != resource::ReleaseForm::Free && acquire->form != resource::ReleaseForm::Custom;
    }
    if (const auto* call = std::get_if<resource::Call>(&node.operation)) {
        const resource::Summary* summary = summary_of(certificate, program.callees.at(call->callee));
        return summary != nullptr && summary->exceptional.has_value();
    }
    return false;
}

class EdgeMutants {
  public:
    EdgeMutants(const Case& base, Tally& tally) : base_(base), tally_(tally) {}

    void run() {
        for (std::size_t function = 0; function < base_.certificate.functions.size(); ++function) {
            const auto& certificate = base_.certificate.functions[function];
            for (std::uint32_t node = 0; node < certificate.nodes.size(); ++node) {
                auto derived = resource::derive_node(base_.certificate, *base_.definitions, function, node,
                                                     certificate.nodes[node]);
                if (!derived) {
                    cppl::testing::fail(__FILE__, __LINE__, base_.name + ": an accepted node is not derived");
                }
                for (std::size_t edge = 0; edge < certificate.program.nodes[node].edges.size(); ++edge) {
                    proofs(function, node, edge, derived->edges[edge]);
                    kinds(function, node, edge);
                }
            }
        }
    }

  private:
    const Case& base_;
    Tally& tally_;
    // The state the edge whose steps are mutated leaves from, while they are.
    const resource::NodeState* left_ = nullptr;

    void proofs(std::size_t function, std::uint32_t node, std::size_t edge, const resource::NodeState& left) {
        const auto& certificate = base_.certificate.functions[function];
        const std::size_t position = edge_proof(certificate, node, edge);
        const resource::EdgeProof& original = certificate.edges[position];
        const std::string where = at(function, node, edge);
        const auto changed = [&](const std::string& what, const auto& change) {
            Certificate mutant = base_.certificate;
            change(mutant.functions[function].edges);
            put(base_, tally_, where + "'s proof " + what, mutant);
        };
        changed("omitted", [&](auto& edges) { edges.erase(edges.begin() + static_cast<std::ptrdiff_t>(position)); });
        changed("duplicated", [&](auto& edges) {
            edges.insert(edges.begin() + static_cast<std::ptrdiff_t>(position), edges[position]);
        });
        for (std::uint32_t other = 0; other <= certificate.nodes.size(); ++other) {
            if (other != node) {
                changed("put at node " + std::to_string(other), [&](auto& edges) { edges[position].node = other; });
            }
        }
        for (std::uint32_t other = 0; other <= 2; ++other) {
            if (other != edge) {
                changed("put at edge " + std::to_string(other), [&](auto& edges) { edges[position].edge = other; });
            }
        }
        const auto locate = [function, position](Certificate& mutant) -> std::vector<resource::Discharge>& {
            return mutant.functions[function].edges[position].discharges;
        };
        forge_discharges(base_, tally_, certificate.program, left.context, original.discharges, where, locate);
        if (original.infeasible) {
            return;
        }
        infeasible(function, position, left, where);
        steps(function, position, left, where);
    }

    // The edge claimed infeasible, with each discharge of `false` it could
    // name.
    void infeasible(std::size_t function, std::size_t position, const resource::NodeState& left,
                    const std::string& where) {
        if (holds_false(left.context)) {
            tally_.skip("an edge proven infeasible whose own context holds false");
            return;
        }
        const resource::Function& program = base_.certificate.functions[function].program;
        std::vector<std::vector<resource::Discharge>> options = {{}};
        for (std::uint32_t member = 0; member <= left.context.size(); ++member) {
            options.push_back({resource::FromContext{member}});
        }
        const kernel::Proposition goal = resource::closure(program, left.context, kernel::Proposition::falsity());
        for (std::uint32_t obligation = 0; obligation <= base_.obligations.size(); ++obligation) {
            if (obligation < base_.obligations.size() && base_.obligations[obligation].goal == goal &&
                base_.obligations[obligation].status != resource::EvidenceEntry::Status::Unproven) {
                tally_.skip("evidence that proves the edge infeasible");
                continue;
            }
            options.push_back({resource::FromEvidence{obligation}});
        }
        for (std::size_t option = 0; option < options.size(); ++option) {
            Certificate mutant = base_.certificate;
            auto& proof = mutant.functions[function].edges[position];
            proof.infeasible = true;
            proof.steps.clear();
            proof.discharges = options[option];
            put(base_, tally_, where + " claimed infeasible by discharge option " + std::to_string(option), mutant);
        }
    }

    void with_steps(std::size_t function, std::size_t position, const std::string& what,
                    const std::vector<resource::GhostStep>& steps) {
        Certificate mutant = base_.certificate;
        auto& proof = mutant.functions[function].edges[position];
        // Steps the rules derive to what the original steps derive -- the same
        // propositions owed and the same state left, as dropping two chunks in
        // the other order -- are the same edge proof to the checker.
        if (left_ != nullptr) {
            const resource::Function& program = mutant.functions[function].program;
            const auto mine = resource::derive_edge(program, *left_, steps);
            const auto theirs = resource::derive_edge(program, *left_, proof.steps);
            if (mine && theirs && mine->owed == theirs->owed && mine->state == theirs->state) {
                tally_.skip("steps deriving the state and the propositions the original steps derive");
                return;
            }
        }
        proof.steps = steps;
        put(base_, tally_, what, mutant);
    }

    void steps(std::size_t function, std::size_t position, const resource::NodeState& left, const std::string& where) {
        left_ = &left;
        const resource::Function& program = base_.certificate.functions[function].program;
        const std::vector<resource::GhostStep>& original = base_.certificate.functions[function].edges[position].steps;
        for (std::size_t step = 0; step < original.size(); ++step) {
            const std::string which = where + "'s step " + std::to_string(step);
            std::vector<resource::GhostStep> removed = original;
            removed.erase(removed.begin() + static_cast<std::ptrdiff_t>(step));
            with_steps(function, position, which + " removed", removed);
            const auto before = resource::derive_edge(program, left, std::span(original).first(step));
            if (!before) {
                cppl::testing::fail(__FILE__, __LINE__, base_.name + ": an accepted edge's steps are not derived");
            }
            retarget(function, position, which, original, step, before->state.resources);
        }
        const auto after = resource::derive_edge(program, left, original);
        if (!after) {
            cppl::testing::fail(__FILE__, __LINE__, base_.name + ": an accepted edge's steps are not derived");
        }
        manufactured(function, position, where, original, after->state.resources);
        left_ = nullptr;
    }

    // Each atom index of step `step` pointed at another atom, or at none.
    void retarget(std::size_t function, std::size_t position, const std::string& which,
                  const std::vector<resource::GhostStep>& original, std::size_t step,
                  const resource::ResourceState& state) {
        const auto chunk_choices = [&](std::uint32_t current, const auto& assign) {
            for (std::uint32_t other = 0; other <= state.chunks.size(); ++other) {
                if (other == current) {
                    continue;
                }
                if (other < state.chunks.size() && current < state.chunks.size() &&
                    state.chunks[other] == state.chunks[current]) {
                    tally_.skip("a step pointed at a chunk equal to its own");
                    continue;
                }
                std::vector<resource::GhostStep> changed = original;
                assign(changed[step], other);
                with_steps(function, position, which + " pointed at chunk " + std::to_string(other), changed);
            }
        };
        const auto bump = [&](const std::string& what, const auto& change) {
            std::vector<resource::GhostStep> changed = original;
            change(changed[step]);
            with_steps(function, position, which + " " + what, changed);
        };
        std::visit(
            [&](const auto& ghost) {
                using Step = std::decay_t<decltype(ghost)>;
                if constexpr (std::is_same_v<Step, resource::SplitRange>) {
                    chunk_choices(ghost.chunk, [](auto& target, std::uint32_t to) {
                        std::get<resource::SplitRange>(target).chunk = to;
                    });
                    bump("split one leaf later", [](auto& target) {
                        auto& split = std::get<resource::SplitRange>(target);
                        split.at = resource::plus(split.at, resource::integer(1));
                    });
                } else if constexpr (std::is_same_v<Step, resource::JoinRange> ||
                                     std::is_same_v<Step, resource::JoinPermission>) {
                    chunk_choices(ghost.first,
                                  [](auto& target, std::uint32_t to) { std::get<Step>(target).first = to; });
                    chunk_choices(ghost.second,
                                  [](auto& target, std::uint32_t to) { std::get<Step>(target).second = to; });
                    if constexpr (std::is_same_v<Step, resource::JoinRange>) {
                        bump("joined at another version", [](auto& target) { ++std::get<Step>(target).version.value; });
                    }
                } else if constexpr (std::is_same_v<Step, resource::DropRelease>) {
                    for (std::uint32_t other = 0; other <= state.releases.size(); ++other) {
                        if (other != ghost.token) {
                            bump("pointed at authority " + std::to_string(other),
                                 [other](auto& target) { std::get<Step>(target).token = other; });
                        }
                    }
                } else if constexpr (std::is_same_v<Step, resource::DropGuarded>) {
                    for (std::uint32_t other = 0; other <= state.guarded.size(); ++other) {
                        if (other != ghost.guarded) {
                            bump("pointed at guarded " + std::to_string(other),
                                 [other](auto& target) { std::get<Step>(target).guarded = other; });
                        }
                    }
                } else if constexpr (std::is_same_v<Step, resource::Close> || std::is_same_v<Step, resource::Weaken> ||
                                     std::is_same_v<Step, resource::Unhold>) {
                    // A stored leaf's step (MEM-071), mutated by its own family
                    // (certificate_mutation_stored.cpp).
                    stored_retargets(ghost, state, bump);
                } else {
                    chunk_choices(ghost.chunk,
                                  [](auto& target, std::uint32_t to) { std::get<Step>(target).chunk = to; });
                    if constexpr (std::is_same_v<Step, resource::Revise>) {
                        bump("revised to another version",
                             [](auto& target) { ++std::get<Step>(target).version.value; });
                    }
                }
            },
            original[step]);
    }

    // Steps that leave exactly the state the edge's own steps leave, and so
    // arrive where the edge does, if one step that would manufacture
    // authority were accepted: two chunks joined that differ in object
    // state, in permission, or that are not adjacent (MEM-018).
    void manufactured(std::size_t function, std::size_t position, const std::string& where,
                      const std::vector<resource::GhostStep>& original, const resource::ResourceState& state) {
        const auto count = static_cast<std::uint32_t>(state.chunks.size());
        for (std::uint32_t chunk = 0; chunk < count; ++chunk) {
            const resource::Chunk& held = state.chunks[chunk];
            const auto lo = resource::integer_value(held.footprint.lo);
            const auto hi = resource::integer_value(held.footprint.hi);
            if (!lo || !hi || *lo > *hi) {
                tally_.skip("a chunk whose split owes a proposition");
                continue;
            }
            const std::string which = where + " chunk " + std::to_string(chunk) + ": ";
            const resource::Version version = held.version;
            const auto appended = [&](std::vector<resource::GhostStep> added) {
                std::vector<resource::GhostStep> steps = original;
                steps.insert(steps.end(), added.begin(), added.end());
                return steps;
            };
            const resource::SplitRange at_end{chunk, held.footprint.hi};
            if (held.state == resource::ObjectState::Initialized) {
                with_steps(function, position, which + "joined to a part of another object state",
                           appended({at_end, resource::Forget{count}, resource::JoinRange{count - 1, count, version}}));
            }
            if (resource::half(held.permission)) {
                with_steps(function, position, which + "joined to a part of another permission",
                           appended({at_end, resource::SplitPermission{count},
                                     resource::JoinRange{count - 1, count, version}, resource::DropChunk{count - 1}}));
            }
            if (*lo != *hi) {
                with_steps(function, position, which + "joined across a gap",
                           appended({at_end, resource::SplitRange{count - 1, held.footprint.lo},
                                     resource::JoinRange{count, count - 1, version}, resource::DropChunk{count - 1}}));
            }
        }
    }

    // The edge given each other kind; an exceptional edge dropped where its
    // node may throw.
    void kinds(std::size_t function, std::uint32_t node, std::size_t edge) {
        const auto& certificate = base_.certificate.functions[function];
        const resource::Node& original = certificate.program.nodes[node];
        for (std::uint8_t kind = 0; kind <= static_cast<std::uint8_t>(resource::EdgeKind::Null); ++kind) {
            if (kind == static_cast<std::uint8_t>(original.edges[edge].kind)) {
                continue;
            }
            Certificate mutant = base_.certificate;
            mutant.functions[function].program.nodes[node].edges[edge].kind = static_cast<resource::EdgeKind>(kind);
            put(base_, tally_, at(function, node, edge) + " of kind " + std::to_string(kind), mutant);
        }
        if (original.edges[edge].kind != resource::EdgeKind::Exceptional) {
            return;
        }
        if (!may_throw(base_.certificate, certificate.program, original)) {
            tally_.skip("the exceptional edge of a node that cannot throw, which is optional");
            return;
        }
        Certificate mutant = base_.certificate;
        auto& changed = mutant.functions[function];
        auto& edges = changed.program.nodes[node].edges;
        edges.erase(edges.begin() + static_cast<std::ptrdiff_t>(edge));
        const std::size_t position = edge_proof(certificate, node, edge);
        changed.edges.erase(changed.edges.begin() + static_cast<std::ptrdiff_t>(position));
        for (auto& proof : changed.edges) {
            if (proof.node == node && proof.edge > edge) {
                --proof.edge;
            }
        }
        put(base_, tally_, at(function, node, edge) + ", the exceptional edge of a throwing node, dropped", mutant);
    }
};

} // namespace

void forge_discharges(const Case& base, Tally& tally, const resource::Function& program,
                      const std::vector<kernel::Proposition>& context,
                      const std::vector<resource::Discharge>& discharges, const std::string& where,
                      const std::function<std::vector<resource::Discharge>&(Certificate&)>& locate) {
    const auto& obligations = base.obligations;
    const auto changed = [&](const std::string& what, const auto& change) {
        Certificate mutant = base.certificate;
        change(locate(mutant));
        put(base, tally, where + "'s " + what, mutant);
    };
    changed("discharge added", [](auto& list) { list.emplace_back(resource::FromContext{0}); });
    for (std::size_t position = 0; position < discharges.size(); ++position) {
        const std::string which = "discharge " + std::to_string(position);
        changed(which + " omitted",
                [&](auto& list) { list.erase(list.begin() + static_cast<std::ptrdiff_t>(position)); });
        changed(which + " duplicated",
                [&](auto& list) { list.insert(list.begin() + static_cast<std::ptrdiff_t>(position), list[position]); });
        const auto* member = std::get_if<resource::FromContext>(&discharges[position]);
        const auto* cited = std::get_if<resource::FromEvidence>(&discharges[position]);
        // What an obligation meeting the proposition owed states.
        const kernel::Proposition goal = member != nullptr
                                             ? resource::closure(program, context, context.at(member->index))
                                             : obligations.at(cited->obligation).goal;
        for (std::uint32_t index = 0; index <= context.size(); ++index) {
            if (member != nullptr && member->index == index) {
                continue;
            }
            if (index < context.size() && resource::closure(program, context, context[index]) == goal) {
                tally.skip("a context member that is the proposition owed");
                continue;
            }
            changed(which + " from context member " + std::to_string(index),
                    [&](auto& list) { list[position] = resource::FromContext{index}; });
        }
        for (std::uint32_t index = 0; index <= obligations.size(); ++index) {
            if (cited != nullptr && cited->obligation == index) {
                continue;
            }
            if (index < obligations.size() && obligations[index].goal == goal &&
                obligations[index].status != resource::EvidenceEntry::Status::Unproven) {
                tally.skip("evidence stating the proposition owed");
                continue;
            }
            changed(which + " from evidence obligation " + std::to_string(index),
                    [&](auto& list) { list[position] = resource::FromEvidence{index}; });
        }
        if (cited == nullptr) {
            continue;
        }
        const auto evidence = [&](const std::string& what, const auto& change) {
            std::vector<resource::EvidenceEntry> forged = obligations;
            change(forged[cited->obligation]);
            std::string named = where;
            named += "'s ";
            named += which;
            named += ": ";
            named += what;
            put(base, tally, named, base.certificate, forged);
        };
        evidence("unproven", [](auto& entry) { entry.status = resource::EvidenceEntry::Status::Unproven; });
        evidence("relative to no premise", [](auto& entry) {
            entry.status = resource::EvidenceEntry::Status::ProvenRelative;
            entry.premises.clear();
        });
        evidence("stating false", [](auto& entry) { entry.goal = kernel::Proposition::falsity(); });
    }
}

void mutate_edges(const Case& base, Tally& tally) {
    EdgeMutants mutants(base, tally);
    mutants.run();
}

} // namespace certificate_mutation
