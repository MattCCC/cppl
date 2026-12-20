// RFC 0031 6.2 and 6.5, and each operation that invalidates what a library
// model gives out, put to the resource checker (SPEC.md STDOBL-047,
// STDOBL-050, STDOBL-056 to STDOBL-062; MEM-019; RFC 0031 MSP-022, MSP-055).
//
// Each test is a modeled program that calls the library models' summaries as
// a producer would lower it. Its certificate is made through the checker's own
// rules (`derive_node`, `derive_edge`, `arrive`), and every proposition a rule
// owes is met by the context, none by evidence. A program that uses an
// iterator, or a pointer an owner gave out, after an operation that
// invalidates it is refused by the rule, by name. The same program with the use
// before that operation is checked, and conditional on exactly the asserted
// models it calls, which the catalog built from the binding's configuration
// holds.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iostream>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace models = cppl::resource::models;
namespace resource = cppl::resource;

using models::Family;
using models::Holding;
using models::Operation;
using models::Standard;

constexpr auto kStandards =
    std::to_array<Standard>({Standard::Cxx17, Standard::Cxx20, Standard::Cxx23, Standard::Cxx26});
const kernel::Type kZ{kernel::kMathInteger};
const std::string kDigest(64, 'a');
constexpr std::uint32_t kVectorLeaves = 3;

std::string spelled(Standard standard) {
    switch (standard) {
        case Standard::Cxx17:
            return "c++17";
        case Standard::Cxx20:
            return "c++20";
        case Standard::Cxx23:
            return "c++23";
        case Standard::Cxx26:
            break;
    }
    return "c++26";
}

// The binding's configuration of a compile in `standard` against libstdc++ 16.
std::string configuration(Standard standard) {
    const models::Configuration bound{standard, models::LibraryFamily::Libstdcxx, 16};
    return models::configuration_component(bound) + ";standard=" + spelled(standard) + ";target=x86_64-linux";
}

// A key for a call of `operation` on a scalar specialization of `family`, as a
// producer reads it from Clang.
models::SpecializationKey key(Standard standard, Family family, Operation operation, bool may_throw = false) {
    models::SpecializationKey made;
    made.configuration = models::Configuration{standard, models::LibraryFamily::Libstdcxx, 16};
    made.specialization.family = family;
    made.specialization.scalar_element = true;
    made.operation = operation;
    made.may_throw = may_throw;
    made.object_leaves = family == Family::Vector ? kVectorLeaves : 1;
    const std::string name = std::to_string(static_cast<int>(operation));
    switch (family) {
        case Family::UniquePtr:
            made.object = Holding::Engaged;
            made.symbol = operation == Operation::MakeUnique ? "c:@N@std@FT@>2#T#pTmake_unique#P&&t0.1#"
                                                             : "c:@N@std@S@unique_ptr@F@operation" + name + "#";
            break;
        case Family::Iterator:
            made.symbol = "c:@N@__gnu_cxx@S@__normal_iterator@F@operation" + name + "#";
            break;
        default:
            made.symbol = "c:@N@std@S@vector@F@operation" + name + "#";
            break;
    }
    return made;
}

kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

// ---------------------------------------------------------------------------
// The program.

// A straight program whose parameters are a seed summary's: the state a
// function holds where it is about to make the seed's call. Node 0 does
// nothing, so the edge out of it can hold the ghost steps the first call needs.
struct Program {
    Standard standard;
    std::vector<models::SpecializationKey> keys;
    resource::Function function;
    std::vector<resource::Node> chain;
    std::vector<resource::Node> exits;

    Program(Standard selected, const resource::Summary& seed) : standard(selected) {
        resource::Summary& contract = function.contract;
        contract.symbol = "c:@F@example#";
        contract.implementation = "sha256:example";
        contract.logical_parameters = seed.logical_parameters;
        contract.ghost_parameters = seed.ghost_parameters;
        contract.pointer_parameters = seed.pointer_parameters;
        contract.regions = seed.regions;
        contract.pre = seed.pre;
        contract.preconditions = seed.preconditions;
        function.logical = seed.logical_parameters;
        function.logical.insert(function.logical.end(), seed.ghost_parameters.begin(), seed.ghost_parameters.end());
        function.pointers = seed.pointer_parameters + 1;
        function.regions = seed.regions + 64;
        function.versions = 256;
        chain.push_back(resource::Node{resource::Null{resource::PointerVar{seed.pointer_parameters}}, {}});
    }

    std::uint32_t logical(const kernel::Type& type) {
        function.logical.push_back(type);
        return static_cast<std::uint32_t>(function.logical.size() - 1);
    }

    // A call of the model `called` on `pointers`, with `arguments`; the
    // pointer variable of its first pointer result, where it has one.
    std::uint32_t call(const models::SpecializationKey& called, const std::vector<std::uint32_t>& pointers,
                       std::vector<kernel::Term> arguments = {}) {
        const std::expected<resource::Summary, std::string> made = models::summary(called);
        CPPL_CHECK(made.has_value());
        const auto found = std::ranges::find(keys, called);
        const auto callee = static_cast<std::uint32_t>(found - keys.begin());
        if (found == keys.end()) {
            keys.push_back(called);
        }
        resource::Call operation;
        operation.callee = callee;
        operation.logical = std::move(arguments);
        for (const std::uint32_t pointer : pointers) {
            operation.pointers.emplace_back(pointer);
        }
        for (const kernel::Type& type : made->logical_results) {
            operation.logical_results.emplace_back(logical(type));
            operation.saved.emplace_back(logical(type));
        }
        const std::uint32_t first = function.pointers;
        for (std::uint32_t index = 0; index < made->pointer_results; ++index) {
            operation.pointer_results.emplace_back(function.pointers++);
        }
        resource::Node node{operation, {}};
        if (made->exceptional) {
            // Where it throws, the example ends.
            node.edges.push_back(
                resource::Edge{resource::EdgeKind::Exceptional, static_cast<std::uint32_t>(1000 + exits.size())});
            exits.push_back(resource::Node{resource::Terminate{}, {}});
        }
        chain.push_back(std::move(node));
        return first;
    }

    // `*pointer`, read as an integer; the version is the producer's to name.
    void read(std::uint32_t pointer) {
        const std::uint32_t target = logical(kZ);
        const std::uint32_t saved = logical(kZ);
        chain.push_back(resource::Node{resource::Read{resource::LogicalVar{target}, resource::LogicalVar{saved},
                                                      resource::PointerVar{pointer}, 1, resource::Version{0}},
                                       {}});
    }

    // The callees in the identity order the checker indexes them by, and the
    // nodes laid out: the chain, its end, then each exceptional exit.
    [[nodiscard]] resource::Function finish() const {
        resource::Function made = function;
        const auto end = static_cast<std::uint32_t>(chain.size());
        for (std::uint32_t index = 0; index < chain.size(); ++index) {
            resource::Node node = chain[index];
            for (resource::Edge& edge : node.edges) {
                edge.target = edge.target - 1000 + end + 1;
            }
            node.edges.insert(node.edges.begin(), resource::Edge{resource::EdgeKind::Normal, index + 1});
            made.nodes.push_back(std::move(node));
        }
        made.nodes.push_back(resource::Node{resource::Terminate{}, {}});
        made.nodes.insert(made.nodes.end(), exits.begin(), exits.end());
        for (const models::SpecializationKey& called : keys) {
            const std::expected<std::string, std::string> identity = models::implementation_of(called);
            CPPL_CHECK(identity.has_value());
            made.callees.push_back(resource::Callee{called.symbol, *identity});
        }
        return made;
    }
};

// ---------------------------------------------------------------------------
// The producer: each node's input is what the edge into it leaves; a call is
// instantiated by matching its summary's places with the caller's, and the
// edge into it splits or joins the permissions it needs.

struct Fixture {
    kernel::Context definitions;
    resource::Evidence evidence;
    resource::Certificate certificate;
    std::vector<resource::Summary> catalog;

    explicit Fixture(Standard standard) {
        evidence.digest = kDigest;
        evidence.context = &definitions;
        certificate.binding =
            resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                              std::string(kernel::kFormalCoreVersion), configuration(standard), kDigest};
    }
    Fixture(const Fixture&) = delete;
    Fixture& operator=(const Fixture&) = delete;
    Fixture(Fixture&&) = delete;
    Fixture& operator=(Fixture&&) = delete;
    ~Fixture() = default;
};

std::uint32_t versions_named(const resource::Summary& summary) {
    std::uint32_t count = 0;
    const auto add = [&count](const resource::ResourceState& state) {
        for (const resource::Chunk& chunk : state.chunks) {
            count = std::max(count, chunk.version.value + 1);
        }
        for (const resource::Guarded& guarded : state.guarded) {
            for (const resource::Chunk& chunk : guarded.chunks) {
                count = std::max(count, chunk.version.value + 1);
            }
        }
    };
    add(summary.pre);
    add(summary.normal.state);
    if (summary.exceptional) {
        add(summary.exceptional->state);
    }
    return count;
}

const resource::Provenance* provenance_of(const resource::ResourceState& state, resource::PointerVar pointer) {
    for (const resource::Provenance& fact : state.provenance) {
        if (fact.pointer == pointer) {
            return &fact;
        }
    }
    for (const resource::Guarded& guarded : state.guarded) {
        if (guarded.pointer == pointer) {
            return &guarded.provenance;
        }
    }
    return nullptr;
}

struct Producer {
    Fixture& fixture;
    std::uint32_t next_region = 0;
    std::uint32_t next_version = 128;
    std::string refusal;

    bool refused(std::string message) {
        refusal = std::move(message);
        return false;
    }

    bool refused_by(const std::string& words) const {
        if (refusal.find(words) != std::string::npos) {
            return true;
        }
        std::cerr << "     refused otherwise: " << refusal << "\n";
        return false;
    }

    // The instantiation of `summary` at a call on `pointers` from `held`: each
    // region and ghost read from the caller's provenance of the pointer the
    // summary's provenance names, each version the summary requires from the
    // caller's chunk of that region, and fresh ones for what the call leaves.
    std::optional<resource::Instantiation> instantiate(const resource::Summary& summary, const resource::Call& call,
                                                       const resource::ResourceState& held) {
        std::vector<std::optional<resource::RegionVar>> regions(summary.regions);
        std::vector<resource::Generation> generations(summary.regions);
        std::vector<std::optional<kernel::Term>> ghosts(summary.ghost_parameters.size());
        const auto first_ghost = static_cast<std::uint32_t>(summary.logical_parameters.size());
        const auto bind = [&](const kernel::Term& stated, const kernel::Term& given) {
            const auto* variable = std::get_if<kernel::Var>(&stated.node);
            if (variable != nullptr && variable->index.value >= first_ghost &&
                variable->index.value < first_ghost + ghosts.size()) {
                ghosts[variable->index.value - first_ghost] = given;
            }
        };
        std::vector<const resource::Provenance*> stated;
        stated.reserve(summary.pre.provenance.size() + summary.pre.guarded.size());
        for (const resource::Provenance& fact : summary.pre.provenance) {
            stated.push_back(&fact);
        }
        for (const resource::Guarded& guarded : summary.pre.guarded) {
            stated.push_back(&guarded.provenance);
        }
        for (const resource::Provenance* fact : stated) {
            if (fact->pointer.value >= call.pointers.size()) {
                continue;
            }
            const resource::Provenance* given = provenance_of(held, call.pointers[fact->pointer.value]);
            if (given == nullptr) {
                refusal = "no provenance of a pointer argument";
                return std::nullopt;
            }
            regions[fact->region.value] = given->region;
            generations[fact->region.value] = given->generation;
            bind(fact->offset, given->offset);
            bind(fact->object_lo, given->object_lo);
            bind(fact->object_hi, given->object_hi);
        }
        resource::Instantiation made;
        for (const std::optional<resource::RegionVar>& region : regions) {
            if (!region.has_value()) {
                refusal = "a summary region no pointer argument names";
                return std::nullopt;
            }
            made.regions.push_back(*region);
        }
        made.generations = generations;
        for (const std::optional<kernel::Term>& ghost : ghosts) {
            if (!ghost) {
                refusal = "a ghost parameter no pointer argument names";
                return std::nullopt;
            }
            made.logical.push_back(*ghost);
        }
        for (std::uint32_t index = 0; index < summary.fresh_regions; ++index) {
            made.fresh.emplace_back(next_region++);
        }
        std::vector<std::optional<resource::Version>> versions(versions_named(summary));
        std::vector<resource::Chunk> required_chunks = summary.pre.chunks;
        for (const resource::Guarded& guarded : summary.pre.guarded) {
            required_chunks.insert(required_chunks.end(), guarded.chunks.begin(), guarded.chunks.end());
        }
        for (const resource::Chunk& required : required_chunks) {
            const resource::RegionVar region = made.regions[required.footprint.region.value];
            for (const resource::Chunk& chunk : held.chunks) {
                if (chunk.footprint.region == region) {
                    versions[required.version.value] = chunk.version;
                }
            }
        }
        for (const std::optional<resource::Version>& version : versions) {
            made.versions.push_back(version ? *version : resource::Version{next_version++});
        }
        return made;
    }

    // The ghost steps that give the caller the permissions `summary` requires
    // of its chunks: a whole one split where a half is required, two halves
    // joined where the whole is.
    static std::vector<resource::GhostStep> permissions(const resource::Summary& summary,
                                                        const resource::Instantiation& with,
                                                        const resource::ResourceState& held) {
        std::vector<resource::GhostStep> steps;
        std::vector<resource::Chunk> chunks = held.chunks;
        for (const resource::Chunk& required : summary.pre.chunks) {
            const resource::RegionVar region = with.regions[required.footprint.region.value];
            std::vector<std::uint32_t> found;
            for (std::uint32_t index = 0; index < chunks.size(); ++index) {
                if (chunks[index].footprint.region == region) {
                    found.push_back(index);
                }
            }
            if (found.size() == 1 && !required.permission.is_whole() && chunks[found.front()].permission.is_whole()) {
                steps.emplace_back(resource::SplitPermission{found.front()});
                resource::Chunk half = chunks[found.front()];
                half.permission = required.permission;
                chunks.erase(chunks.begin() + found.front());
                chunks.push_back(half);
                chunks.push_back(half);
            } else if (found.size() == 2 && required.permission.is_whole()) {
                steps.emplace_back(resource::JoinPermission{found[0], found[1]});
                resource::Chunk whole = chunks[found[0]];
                whole.permission = resource::Fraction::whole();
                chunks.erase(chunks.begin() + found[1]);
                chunks.erase(chunks.begin() + found[0]);
                chunks.push_back(whole);
            }
        }
        return steps;
    }

    std::optional<std::vector<resource::Discharge>> discharge(const std::vector<kernel::Proposition>& context,
                                                              const std::vector<kernel::Proposition>& owed) {
        std::vector<resource::Discharge> discharges;
        for (const kernel::Proposition& proposition : owed) {
            const auto found = std::ranges::find(context, proposition);
            if (found == context.end()) {
                refusal = "a proposition the context does not hold is owed";
                return std::nullopt;
            }
            discharges.emplace_back(resource::FromContext{static_cast<std::uint32_t>(found - context.begin())});
        }
        return discharges;
    }

    // Produces the certificate of `function` and adds it; false, with the
    // rule's refusal, where a rule refuses.
    bool produce(const resource::Function& function) {
        next_region = function.contract.regions;
        next_version = 128;
        fixture.certificate.functions.push_back(resource::FunctionCertificate{function, {}, {}});
        const std::size_t position = fixture.certificate.functions.size() - 1;
        std::vector<std::optional<resource::NodeState>> known(function.nodes.size());
        std::vector<std::optional<resource::Instantiation>> instantiations(function.nodes.size());
        known[0] = resource::NodeState{function.contract.preconditions, function.contract.pre};
        std::vector<resource::NodeProof> nodes(function.nodes.size());
        std::vector<resource::EdgeProof> edges;
        for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
            if (!known[node]) {
                return refused("node " + std::to_string(node) + " is reached by no edge");
            }
            resource::NodeProof proof{*known[node], {}, std::nullopt, instantiations[node]};
            auto& operation = fixture.certificate.functions[position].program.nodes[node].operation;
            if (auto* read = std::get_if<resource::Read>(&operation)) {
                // The chunk of the region the pointer designates, at its version.
                const resource::Provenance* fact = provenance_of(proof.input.resources, read->pointer);
                proof.chunk = 0;
                for (std::uint32_t index = 0; fact != nullptr && index < proof.input.resources.chunks.size(); ++index) {
                    if (proof.input.resources.chunks[index].footprint.region == fact->region) {
                        proof.chunk = index;
                        read->version = proof.input.resources.chunks[index].version;
                    }
                }
            }
            auto derived = resource::derive_node(fixture.certificate, fixture.definitions, position, node, proof);
            if (!derived) {
                return refused(derived.error());
            }
            auto owed = discharge(proof.input.context, derived->owed);
            if (!owed) {
                return false;
            }
            proof.discharges = std::move(*owed);
            nodes[node] = proof;
            const resource::Function& program = fixture.certificate.functions[position].program;
            for (std::uint32_t index = 0; index < program.nodes[node].edges.size(); ++index) {
                const resource::NodeState& left = derived->edges[index];
                const std::uint32_t target = program.nodes[node].edges[index].target;
                resource::EdgeProof edge{node, index, false, {}, {}};
                if (const auto* call = std::get_if<resource::Call>(&program.nodes[target].operation)) {
                    const resource::Summary& summary = fixture.certificate.imports[call->callee];
                    auto with = instantiate(summary, *call, left.resources);
                    if (!with) {
                        return false;
                    }
                    edge.steps = permissions(summary, *with, left.resources);
                }
                auto stepped = resource::derive_edge(program, left, edge.steps);
                if (!stepped) {
                    return refused(stepped.error());
                }
                if (const auto* call = std::get_if<resource::Call>(&program.nodes[target].operation)) {
                    instantiations[target] =
                        instantiate(fixture.certificate.imports[call->callee], *call, stepped->state.resources);
                }
                known[target] = stepped->state;
                auto arrival = resource::arrive(stepped->state, *known[target]);
                if (!arrival) {
                    return refused(arrival.error());
                }
                auto edge_owed = stepped->owed;
                edge_owed.insert(edge_owed.end(), arrival->begin(), arrival->end());
                auto met = discharge(left.context, edge_owed);
                if (!met) {
                    return false;
                }
                edge.discharges = std::move(*met);
                edges.push_back(std::move(edge));
            }
        }
        fixture.certificate.functions[position].nodes = std::move(nodes);
        fixture.certificate.functions[position].edges = std::move(edges);
        return true;
    }
};

// The imports of `program`: one asserted summary for each model it calls, in
// callee order, and the catalog the checker is given for the binding.
void import(Fixture& fixture, const Program& program) {
    std::vector<resource::Summary> imports;
    for (const models::SpecializationKey& called : program.keys) {
        const std::expected<resource::Summary, std::string> made = models::summary(called);
        CPPL_CHECK(made.has_value());
        imports.push_back(*made);
    }
    fixture.certificate.imports = imports;
    fixture.catalog = models::library_summaries(fixture.certificate.binding.configuration, program.keys);
}

// Whether `program` is checked, conditional on exactly the models it calls.
bool checked(const Program& program) {
    Fixture fixture(program.standard);
    import(fixture, program);
    Producer producer{fixture, 0, 0, {}};
    if (!producer.produce(program.finish())) {
        std::cerr << "     not produced: " << producer.refusal << "\n";
        return false;
    }
    const resource::Verdict verdict = resource::check(fixture.certificate, fixture.evidence, fixture.catalog);
    if (verdict.assurance != resource::Assurance::Conditional) {
        std::cerr << "     not checked: " << verdict.refusal << "\n";
        return false;
    }
    return verdict.assumptions.size() == program.keys.size() &&
           std::ranges::all_of(verdict.assumptions, [](const resource::Assumption& assumption) {
               return assumption.kind == resource::Assumption::Kind::AssertedSummary;
           });
}

// Whether the rule refuses `program`, naming `words`.
bool refused(const Program& program, const std::string& words) {
    Fixture fixture(program.standard);
    import(fixture, program);
    Producer producer{fixture, 0, 0, {}};
    return !producer.produce(program.finish()) && producer.refused_by(words);
}

} // namespace

namespace {

// `seed` and `other` side by side: the state of a function holding what each
// requires, `other`'s variables numbered after `seed`'s. Neither may have
// logical parameters other than ghosts, or a release authority.
resource::Summary beside(const resource::Summary& seed, const resource::Summary& other) {
    CPPL_CHECK(seed.logical_parameters.empty() && other.logical_parameters.empty());
    CPPL_CHECK(other.pre.releases.empty() && other.pre.guarded.empty());
    const auto ghosts = static_cast<std::uint32_t>(seed.ghost_parameters.size());
    const std::uint32_t versions = versions_named(seed);
    const auto term = [ghosts](const kernel::Term& value) {
        return kernel::shift(value, ghosts);
    };
    const auto region = [&seed](resource::RegionVar value) {
        return resource::RegionVar{value.value + seed.regions};
    };
    const auto pointer = [&seed](resource::PointerVar value) {
        return resource::PointerVar{value.value + seed.pointer_parameters};
    };
    resource::Summary made = seed;
    made.ghost_parameters.insert(made.ghost_parameters.end(), other.ghost_parameters.begin(),
                                 other.ghost_parameters.end());
    made.pointer_parameters += other.pointer_parameters;
    made.regions += other.regions;
    for (const resource::Chunk& chunk : other.pre.chunks) {
        made.pre.chunks.push_back(
            resource::Chunk{resource::Footprint{region(chunk.footprint.region), chunk.footprint.generation,
                                                term(chunk.footprint.lo), term(chunk.footprint.hi)},
                            chunk.permission, chunk.state, resource::Version{chunk.version.value + versions}});
    }
    for (const resource::Provenance& fact : other.pre.provenance) {
        made.pre.provenance.push_back(resource::Provenance{pointer(fact.pointer), region(fact.region), fact.generation,
                                                           term(fact.offset), term(fact.object_lo),
                                                           term(fact.object_hi), fact.stride});
    }
    for (const resource::RegionExtent& extent : other.pre.extents) {
        made.pre.extents.push_back(resource::RegionExtent{region(extent.region), term(extent.leaves), extent.storage});
    }
    for (const resource::PointerVar null : other.pre.null) {
        made.pre.null.push_back(pointer(null));
    }
    for (const kernel::Proposition& fact : other.preconditions) {
        made.preconditions.push_back(kernel::shift(fact, ghosts));
    }
    return made;
}

resource::Summary seed_of(const models::SpecializationKey& called) {
    const std::expected<resource::Summary, std::string> made = models::summary(called);
    CPPL_CHECK(made.has_value());
    return *made;
}

std::vector<kernel::Term> parameters(const resource::Summary& seed) {
    std::vector<kernel::Term> made;
    made.reserve(seed.logical_parameters.size());
    for (std::uint32_t index = 0; index < seed.logical_parameters.size(); ++index) {
        made.push_back(var(index));
    }
    return made;
}

std::vector<std::uint32_t> pointers_of(const resource::Summary& seed) {
    std::vector<std::uint32_t> made;
    made.reserve(seed.pointer_parameters);
    for (std::uint32_t index = 0; index < seed.pointer_parameters; ++index) {
        made.push_back(index);
    }
    return made;
}

models::SpecializationKey iterator(Standard standard, Operation operation) {
    return key(standard, Family::Iterator, operation);
}

models::SpecializationKey make_unique(Standard standard) {
    models::SpecializationKey made = key(standard, Family::UniquePtr, Operation::MakeUnique, true);
    made.object = Holding::Known;
    made.arguments = 1;
    return made;
}

} // namespace

// SPEC: STDOBL-050
// SPEC: STDOBL-062
CPPL_TEST(AnIteratorUsedAfterClearIsRefused) {
    // RFC 0031 6.5: std::vector<int> values{42}; auto it = values.begin();
    // values.clear(); return *it;
    for (const Standard standard : kStandards) {
        const models::SpecializationKey list = key(standard, Family::Vector, Operation::ListConstruct, true);
        const resource::Summary seed = seed_of(list);
        CPPL_CHECK_EQ(seed.pre.extents.size(), 1U);
        for (const bool after : {false, true}) {
            Program program(standard, seed);
            // The list holds at least one element: {42}.
            program.function.contract.preconditions.push_back(
                resource::below(resource::integer(0), seed.pre.extents.front().leaves));
            const std::uint32_t elements = program.call(list, {0, 1});
            const std::uint32_t it = program.call(key(standard, Family::Vector, Operation::Begin), {0, elements});
            if (!after) {
                program.call(iterator(standard, Operation::Dereference), {it});
            }
            program.call(key(standard, Family::Vector, Operation::Clear), {0, elements});
            if (after) {
                program.call(iterator(standard, Operation::Dereference), {it});
                CPPL_CHECK(refused(program, "MEM-019"));
                CPPL_CHECK(refused(program, "a place it requires alive is not held alive"));
            } else {
                CPPL_CHECK(checked(program));
            }
        }
    }
}

// SPEC: STDOBL-050
// SPEC: STDOBL-058
CPPL_TEST(APointerUsedAfterItsOwnerResetIsRefused) {
    // RFC 0031 6.2: auto owner = std::make_unique<int>(42); int* p =
    // owner.get(); owner.reset(); return *p;
    for (const Standard standard : kStandards) {
        const resource::Summary seed = seed_of(make_unique(standard));
        for (const bool after : {false, true}) {
            Program program(standard, seed);
            const std::uint32_t owned = program.call(make_unique(standard), {0, 1});
            const std::uint32_t p = program.call(key(standard, Family::UniquePtr, Operation::Get), {0, owned});
            if (!after) {
                program.read(p);
            }
            models::SpecializationKey reset = key(standard, Family::UniquePtr, Operation::Reset);
            reset.object = Holding::Known;
            program.call(reset, {0, owned});
            if (after) {
                program.read(p);
                // No chunk of the object's region is held: the read goes through none.
                CPPL_CHECK(refused(program, "MEM-013: "));
                CPPL_CHECK(refused(program, "not of the region and generation the pointer designates"));
            } else {
                CPPL_CHECK(checked(program));
            }
        }
    }
}

namespace {

// An operation that may replace a vector's storage, or end it, and the
// iterator it invalidates: the object's own, or for a move construction the
// operand's.
struct Invalidation {
    Operation operation;
    bool may_throw;
    bool operand;
    bool constructs;
};

constexpr auto kVectorInvalidations = std::to_array<Invalidation>({
    {Operation::PushBack, true, false, false},
    {Operation::PopBack, false, false, false},
    {Operation::Clear, false, false, false},
    {Operation::Reserve, true, false, false},
    {Operation::Resize, true, false, false},
    {Operation::Insert, true, false, false},
    {Operation::Erase, false, false, false},
    {Operation::CopyAssign, true, true, false},
    {Operation::MoveAssign, false, true, false},
    {Operation::Destroy, false, false, false},
    {Operation::MoveConstruct, false, true, true},
});

} // namespace

// SPEC: STDOBL-047
// SPEC: STDOBL-050
// SPEC: STDOBL-059
// SPEC: STDOBL-062
CPPL_TEST(EachOperationThatMayReplaceAVectorsStorageInvalidatesItsIterators) {
    for (const Standard standard : kStandards) {
        for (const Invalidation& invalidation : kVectorInvalidations) {
            models::SpecializationKey operation =
                key(standard, Family::Vector, invalidation.operation, invalidation.may_throw);
            if (invalidation.operand) {
                operation.operand_leaves = kVectorLeaves;
            }
            const resource::Summary seed = seed_of(operation);
            CPPL_CHECK(!seed.pre.guarded.empty());
            // The vector iterated: its object and the pointer of its pinned
            // elements, which hold at least one.
            const std::uint32_t object = invalidation.constructs ? 1 : 0;
            const std::uint32_t elements = seed.pre.guarded.front().pointer.value;
            const kernel::Term size = seed.pre.guarded.front().provenance.object_hi;
            for (const bool after : {false, true}) {
                Program program(standard, seed);
                program.function.contract.preconditions.push_back(resource::below(resource::integer(0), size));
                const std::uint32_t it =
                    program.call(key(standard, Family::Vector, Operation::Begin), {object, elements});
                if (!after) {
                    program.call(iterator(standard, Operation::Dereference), {it});
                }
                program.call(operation, pointers_of(seed), parameters(seed));
                if (after) {
                    program.call(iterator(standard, Operation::Dereference), {it});
                    CPPL_CHECK(refused(program, "a place it requires alive is not held alive"));
                } else {
                    CPPL_CHECK(checked(program));
                }
            }
        }
    }
}

// SPEC: STDOBL-050
// SPEC: STDOBL-058
CPPL_TEST(EachOperationThatEndsAUniquePtrsObjectInvalidatesItsPointer) {
    for (const Standard standard : kStandards) {
        // Two unique_ptr<int> made from an int each: u (pointers 0 and 1) and
        // v (pointers 2 and 3).
        const resource::Summary seed = beside(seed_of(make_unique(standard)), seed_of(make_unique(standard)));
        for (const Operation ending :
             {Operation::Reset, Operation::NullAssign, Operation::Destroy, Operation::MoveAssign, Operation::ResetTo}) {
            for (const bool after : {false, true}) {
                Program program(standard, seed);
                const std::uint32_t owned = program.call(make_unique(standard), {0, 1});
                const std::uint32_t other = program.call(make_unique(standard), {2, 3});
                const std::uint32_t p = program.call(key(standard, Family::UniquePtr, Operation::Get), {0, owned});
                if (!after) {
                    program.read(p);
                }
                models::SpecializationKey ends = key(standard, Family::UniquePtr, ending);
                ends.object = Holding::Known;
                std::vector<std::uint32_t> pointers{0, owned};
                if (ending == Operation::MoveAssign) {
                    // u = std::move(v).
                    ends.operand_leaves = 1;
                    pointers.push_back(2);
                } else if (ending == Operation::ResetTo) {
                    // u.reset(v.release()).
                    const std::uint32_t released =
                        program.call(key(standard, Family::UniquePtr, Operation::Release), {2, other});
                    ends.operand = Holding::Engaged;
                    pointers.push_back(released);
                }
                program.call(ends, pointers);
                if (after) {
                    program.read(p);
                    // No chunk of the object's region is held: the read goes through none.
                    CPPL_CHECK(refused(program, "MEM-013: "));
                    CPPL_CHECK(refused(program, "not of the region and generation the pointer designates"));
                } else {
                    CPPL_CHECK(checked(program));
                }
            }
        }
    }
}
