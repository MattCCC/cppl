// The mutants of a certificate's node proofs: each proof omitted, each input
// atom changed, the chunk a rule takes, a call's or an exit's instantiation,
// and each discharge forged (RFC 0031 section 12).

#include "certificate_mutation_test_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace certificate_mutation {
namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using Certificate = resource::Certificate;
using Obligations = std::vector<resource::EvidenceEntry>;

std::string at(std::size_t function, std::size_t node) {
    return "function " + std::to_string(function) + " node " + std::to_string(node);
}

bool instantiates(const resource::Operation& operation) {
    return std::holds_alternative<resource::Call>(operation) || std::holds_alternative<resource::Return>(operation) ||
           std::holds_alternative<resource::Unwind>(operation);
}

bool takes_chunk(const resource::Operation& operation) {
    return std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
           std::holds_alternative<resource::ReadPointer>(operation) ||
           std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
           std::holds_alternative<resource::Release>(operation) ||
           std::holds_alternative<resource::Launder>(operation) ||
           std::holds_alternative<resource::Offset>(operation) || std::holds_alternative<resource::Member>(operation) ||
           std::holds_alternative<resource::Store>(operation);
}

// Each change to one chunk's permission, state, version, generation, region
// and bounds, as a function of the chunk; the permissions over one are
// refused as malformed (MEM-010).
std::vector<std::pair<std::string, std::function<void(resource::Chunk&)>>> chunk_changes(std::uint32_t regions) {
    std::vector<std::pair<std::string, std::function<void(resource::Chunk&)>>> changes;
    changes.emplace_back("permission halved", [](resource::Chunk& chunk) {
        chunk.permission = resource::half(chunk.permission).value_or(resource::Fraction{3, 1});
    });
    changes.emplace_back("permission 3/2", [](resource::Chunk& chunk) { chunk.permission = {3, 1}; });
    changes.emplace_back("permission 2/1", [](resource::Chunk& chunk) { chunk.permission = {2, 0}; });
    changes.emplace_back("permission 2/2", [](resource::Chunk& chunk) { chunk.permission = {2, 1}; });
    changes.emplace_back("permission 0", [](resource::Chunk& chunk) { chunk.permission = {0, 0}; });
    changes.emplace_back("permission 1/2^63", [](resource::Chunk& chunk) { chunk.permission = {1, 63}; });
    for (const auto state :
         {resource::ObjectState::Absent, resource::ObjectState::Indeterminate, resource::ObjectState::Initialized}) {
        changes.emplace_back("state " + resource::describe(state), [state](resource::Chunk& chunk) {
            chunk.state = chunk.state == state ? std::bit_cast<resource::ObjectState>(std::uint8_t{3}) : state;
        });
    }
    changes.emplace_back("version + 1", [](resource::Chunk& chunk) { ++chunk.version.value; });
    changes.emplace_back("version - 1", [](resource::Chunk& chunk) { --chunk.version.value; });
    changes.emplace_back("generation + 1", [](resource::Chunk& chunk) { ++chunk.footprint.generation.value; });
    for (std::uint32_t region = 0; region <= regions; ++region) {
        changes.emplace_back("region " + std::to_string(region), [region, regions](resource::Chunk& chunk) {
            chunk.footprint.region = resource::RegionVar{region == chunk.footprint.region.value ? regions : region};
        });
    }
    changes.emplace_back("lo + 1", [](resource::Chunk& chunk) {
        chunk.footprint.lo = resource::plus(chunk.footprint.lo, resource::integer(1));
    });
    changes.emplace_back("hi + 1", [](resource::Chunk& chunk) {
        chunk.footprint.hi = resource::plus(chunk.footprint.hi, resource::integer(1));
    });
    return changes;
}

class NodeMutants {
  public:
    NodeMutants(const Case& base, Tally& tally) : base_(base), tally_(tally) {}

    void run() {
        for (std::size_t function = 0; function < base_.certificate.functions.size(); ++function) {
            const auto& certificate = base_.certificate.functions[function];
            const std::vector<bool> live = reached(certificate);
            for (std::size_t node = 0; node < certificate.nodes.size(); ++node) {
                {
                    Certificate mutant = base_.certificate;
                    auto& nodes = mutant.functions[function].nodes;
                    nodes.erase(nodes.begin() + static_cast<std::ptrdiff_t>(node));
                    put(base_, tally_, at(function, node) + "'s proof omitted", mutant);
                }
                discharges(function, node);
                taken(function, node);
                instantiation(function, node);
                if (!live[node]) {
                    // Its input is never assumed, so any is as good.
                    tally_.skip("an input of a node no feasible edge reaches");
                    continue;
                }
                inputs(function, node);
            }
        }
    }

  private:
    const Case& base_;
    Tally& tally_;

    resource::NodeProof& proof(Certificate& mutant, std::size_t function, std::size_t node) const {
        return mutant.functions[function].nodes[node];
    }

    template <typename Change>
    void input(std::size_t function, std::size_t node, const std::string& what, const Change& change) {
        Certificate mutant = base_.certificate;
        change(proof(mutant, function, node).input);
        put(base_, tally_, at(function, node) + "'s input: " + what, mutant);
    }

    void inputs(std::size_t function, std::size_t node) {
        const resource::Function& program = base_.certificate.functions[function].program;
        const resource::NodeState& state = base_.certificate.functions[function].nodes[node].input;
        input(function, node, "assumes false",
              [](resource::NodeState& input) { input.context.push_back(kernel::Proposition::falsity()); });
        const auto changes = chunk_changes(program.regions);
        for (std::size_t chunk = 0; chunk < state.resources.chunks.size(); ++chunk) {
            const std::string which = "chunk " + std::to_string(chunk) + " ";
            for (const auto& [what, change] : changes) {
                input(function, node, which + what,
                      [&](resource::NodeState& input) { change(input.resources.chunks[chunk]); });
            }
            input(function, node, which + "duplicated",
                  [&](resource::NodeState& input) { input.resources.chunks.push_back(input.resources.chunks[chunk]); });
            input(function, node, which + "dropped without a step", [&](resource::NodeState& input) {
                input.resources.chunks.erase(input.resources.chunks.begin() + static_cast<std::ptrdiff_t>(chunk));
            });
        }
        for (std::size_t token = 0; token < state.resources.releases.size(); ++token) {
            const std::string which = "authority " + std::to_string(token) + " ";
            for (std::uint8_t form = 0; form <= static_cast<std::uint8_t>(resource::ReleaseForm::Unspecified); ++form) {
                const auto other = static_cast<resource::ReleaseForm>(form);
                if (other == state.resources.releases[token].form) {
                    continue;
                }
                input(function, node, which + "form " + resource::describe(other), [&](resource::NodeState& input) {
                    auto& held = input.resources.releases[token];
                    held.form = other;
                    held.deallocator = other == resource::ReleaseForm::Custom ? "c:@F@release#" : "";
                });
            }
            input(function, node, which + "of another region", [&](resource::NodeState& input) {
                auto& held = input.resources.releases[token];
                held.region.value = (held.region.value + 1) % (program.regions + 1);
            });
            input(function, node, which + "duplicated", [&](resource::NodeState& input) {
                input.resources.releases.push_back(input.resources.releases[token]);
            });
            input(function, node, which + "dropped without a step", [&](resource::NodeState& input) {
                input.resources.releases.erase(input.resources.releases.begin() + static_cast<std::ptrdiff_t>(token));
            });
        }
        for (std::size_t guarded = 0; guarded < state.resources.guarded.size(); ++guarded) {
            const std::string which = "guarded " + std::to_string(guarded) + " ";
            input(function, node, which + "duplicated", [&](resource::NodeState& input) {
                input.resources.guarded.push_back(input.resources.guarded[guarded]);
            });
            input(function, node, which + "opened without a test", [&](resource::NodeState& input) {
                const resource::Guarded opened = input.resources.guarded[guarded];
                input.resources.guarded.erase(input.resources.guarded.begin() + static_cast<std::ptrdiff_t>(guarded));
                input.resources.chunks.insert(input.resources.chunks.end(), opened.chunks.begin(), opened.chunks.end());
                input.resources.provenance.push_back(opened.provenance);
            });
            for (std::size_t chunk = 0; chunk < state.resources.guarded[guarded].chunks.size(); ++chunk) {
                const std::string held = which + "chunk " + std::to_string(chunk) + " ";
                for (const auto& [what, change] : changes) {
                    input(function, node, held + what,
                          [&](resource::NodeState& input) { change(input.resources.guarded[guarded].chunks[chunk]); });
                }
            }
        }
        facts(function, node, state.resources);
    }

    // Persistent facts no edge establishes (MEM-018).
    void facts(std::size_t function, std::size_t node, const resource::ResourceState& state) {
        const resource::Function& program = base_.certificate.functions[function].program;
        for (std::size_t fact = 0; fact < state.provenance.size(); ++fact) {
            const std::string which = "provenance " + std::to_string(fact) + " ";
            input(function, node, which + "generation + 1",
                  [&](resource::NodeState& input) { ++input.resources.provenance[fact].generation.value; });
            input(function, node, which + "offset + 1", [&](resource::NodeState& input) {
                auto& moved = input.resources.provenance[fact];
                moved.offset = resource::plus(moved.offset, resource::integer(1));
            });
            input(function, node, which + "object end + 1", [&](resource::NodeState& input) {
                auto& moved = input.resources.provenance[fact];
                moved.object_hi = resource::plus(moved.object_hi, resource::integer(1));
            });
            input(function, node, which + "of another region", [&](resource::NodeState& input) {
                auto& moved = input.resources.provenance[fact];
                moved.region.value = (moved.region.value + 1) % (program.regions + 1);
            });
        }
        for (std::size_t extent = 0; extent < state.extents.size(); ++extent) {
            input(function, node, "extent " + std::to_string(extent) + " + 1", [&](resource::NodeState& input) {
                auto& grown = input.resources.extents[extent];
                grown.leaves = resource::plus(grown.leaves, resource::integer(1));
            });
        }
        for (std::uint32_t pointer = 0; pointer < program.pointers; ++pointer) {
            bool known = false;
            for (const auto null : state.null) {
                known = known || null.value == pointer;
            }
            if (!known) {
                input(function, node, "pointer " + std::to_string(pointer) + " null", [&](resource::NodeState& input) {
                    input.resources.null.push_back(resource::PointerVar{pointer});
                });
            }
        }
    }

    void taken(std::size_t function, std::size_t node) {
        const auto& certificate = base_.certificate.functions[function];
        const resource::NodeProof& original = certificate.nodes[node];
        if (std::holds_alternative<resource::ReadStored>(certificate.program.nodes[node].operation)) {
            stored_taken(function, node);
            return;
        }
        if (!takes_chunk(certificate.program.nodes[node].operation)) {
            Certificate mutant = base_.certificate;
            proof(mutant, function, node).chunk = 0;
            put(base_, tally_, at(function, node) + " takes a chunk its rule does not", mutant);
            return;
        }
        CPPL_CHECK(original.chunk.has_value());
        const auto& chunks = original.input.resources.chunks;
        for (std::uint32_t chunk = 0; chunk <= chunks.size(); ++chunk) {
            if (chunk == original.chunk) {
                continue;
            }
            if (chunk < chunks.size() && chunks[chunk] == chunks[*original.chunk]) {
                tally_.skip("a taken chunk equal to the one taken");
                continue;
            }
            Certificate mutant = base_.certificate;
            proof(mutant, function, node).chunk = chunk;
            put(base_, tally_, at(function, node) + " takes chunk " + std::to_string(chunk), mutant);
        }
        Certificate mutant = base_.certificate;
        proof(mutant, function, node).chunk.reset();
        put(base_, tally_, at(function, node) + " takes no chunk", mutant);
    }

    // A stored read names the stored leaf it reads (MEM-070): each other one,
    // and none.
    void stored_taken(std::size_t function, std::size_t node) {
        const resource::NodeProof& original = base_.certificate.functions[function].nodes[node];
        CPPL_CHECK(original.chunk.has_value());
        const auto& stored = original.input.resources.stored;
        for (std::uint32_t leaf = 0; leaf <= stored.size(); ++leaf) {
            if (leaf == original.chunk) {
                continue;
            }
            if (leaf < stored.size() && *original.chunk < stored.size() && stored[leaf] == stored[*original.chunk]) {
                tally_.skip("a stored leaf equal to the one read");
                continue;
            }
            Certificate mutant = base_.certificate;
            proof(mutant, function, node).chunk = leaf;
            put(base_, tally_, at(function, node) + " reads stored leaf " + std::to_string(leaf), mutant);
        }
        Certificate mutant = base_.certificate;
        proof(mutant, function, node).chunk.reset();
        put(base_, tally_, at(function, node) + " reads no stored leaf", mutant);
    }

    template <typename Change>
    void instantiated(std::size_t function, std::size_t node, const std::string& what, const Change& change) {
        Certificate mutant = base_.certificate;
        std::optional<resource::Instantiation>& forged = proof(mutant, function, node).instantiation;
        CPPL_CHECK(forged.has_value());
        change(*forged);
        put(base_, tally_, at(function, node) + "'s instantiation: " + what, mutant);
    }

    void instantiation(std::size_t function, std::size_t node) {
        const auto& certificate = base_.certificate.functions[function];
        const resource::NodeProof& original = certificate.nodes[node];
        if (!original.instantiation) {
            if (instantiates(certificate.program.nodes[node].operation)) {
                tally_.skip("an empty instantiation of an exit, which is the absent one");
                return;
            }
            Certificate mutant = base_.certificate;
            proof(mutant, function, node).instantiation = resource::Instantiation{};
            put(base_, tally_, at(function, node) + " instantiates a summary its operation does not use", mutant);
            return;
        }
        const resource::Instantiation& with = *original.instantiation;
        const resource::Function& program = certificate.program;
        {
            Certificate mutant = base_.certificate;
            proof(mutant, function, node).instantiation.reset();
            put(base_, tally_, at(function, node) + "'s instantiation omitted", mutant);
        }
        for (std::size_t index = 0; index < with.regions.size(); ++index) {
            for (std::uint32_t region = 0; region <= program.regions; ++region) {
                if (region != with.regions[index].value) {
                    instantiated(function, node, "region " + std::to_string(index) + " is " + std::to_string(region),
                                 [&](resource::Instantiation& changed) { changed.regions[index].value = region; });
                }
            }
            instantiated(function, node, "generation " + std::to_string(index) + " + 1",
                         [&](resource::Instantiation& changed) { ++changed.generations[index].value; });
        }
        for (std::size_t index = 0; index < with.fresh.size(); ++index) {
            for (std::uint32_t region = 0; region <= program.regions; ++region) {
                if (region != with.fresh[index].value) {
                    instantiated(function, node, "fresh " + std::to_string(index) + " is " + std::to_string(region),
                                 [&](resource::Instantiation& changed) { changed.fresh[index].value = region; });
                }
            }
        }
        for (std::size_t index = 0; index < with.versions.size(); ++index) {
            for (std::uint32_t version = 0; version <= program.versions; ++version) {
                if (version != with.versions[index].value) {
                    instantiated(function, node, "version " + std::to_string(index) + " is " + std::to_string(version),
                                 [&](resource::Instantiation& changed) { changed.versions[index].value = version; });
                }
            }
        }
        for (std::size_t index = 0; index < with.logical.size(); ++index) {
            instantiated(function, node, "ghost argument " + std::to_string(index) + " + 1",
                         [&](resource::Instantiation& changed) {
                             changed.logical[index] = resource::plus(changed.logical[index], resource::integer(1));
                         });
        }
        instantiated(function, node, "one region more",
                     [](resource::Instantiation& changed) { changed.regions.push_back(resource::RegionVar{0}); });
        instantiated(function, node, "one fresh region more",
                     [&](resource::Instantiation& changed) { changed.fresh.push_back(resource::RegionVar{0}); });
    }

    void discharges(std::size_t function, std::size_t node) {
        const auto& certificate = base_.certificate.functions[function];
        const resource::NodeProof& original = certificate.nodes[node];
        forge_discharges(base_, tally_, certificate.program, original.input.context, original.discharges,
                         at(function, node), [&](Certificate& mutant) -> std::vector<resource::Discharge>& {
                             return proof(mutant, function, node).discharges;
                         });
    }
};

} // namespace

std::vector<bool> reached(const resource::FunctionCertificate& function) {
    std::vector<bool> seen(function.program.nodes.size(), false);
    std::vector<std::size_t> work = {0};
    seen[0] = true;
    while (!work.empty()) {
        const std::size_t node = work.back();
        work.pop_back();
        const auto& edges = function.program.nodes[node].edges;
        for (std::size_t edge = 0; edge < edges.size(); ++edge) {
            const std::size_t target = edges[edge].target;
            if (function.edges[edge_proof(function, node, edge)].infeasible || seen[target]) {
                continue;
            }
            seen[target] = true;
            work.push_back(target);
        }
    }
    return seen;
}

std::size_t edge_proof(const resource::FunctionCertificate& function, std::size_t node, std::size_t edge) {
    std::size_t position = 0;
    for (std::size_t before = 0; before < node; ++before) {
        position += function.program.nodes[before].edges.size();
    }
    return position + edge;
}

void mutate_nodes(const Case& base, Tally& tally) {
    NodeMutants mutants(base, tally);
    mutants.run();
}

} // namespace certificate_mutation
