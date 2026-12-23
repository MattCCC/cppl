// The rules of the resource calculus, one per operation (SPEC.md MEM-017):
// what each owes and the state it leaves on each edge. Calls, returns and
// unwinds are in check_call.cpp.

#include "check_support.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
#include <initializer_list>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kRules = "MEM-017";

std::string at(std::uint32_t node) {
    return "node " + std::to_string(node);
}

// The edges a node must have: `required` exactly once each, `optional` at
// most once, nothing else.
Checked<void> edges_are(const Node& node, std::uint32_t index, std::initializer_list<EdgeKind> required,
                        std::optional<EdgeKind> optional = std::nullopt) {
    std::vector<EdgeKind> kinds;
    kinds.reserve(node.edges.size());
    for (const auto& edge : node.edges) {
        kinds.push_back(edge.kind);
    }
    for (const auto kind : required) {
        const auto found = std::find(kinds.begin(), kinds.end(), kind);
        if (found == kinds.end()) {
            return refuse(kRules, at(index) + " lacks an edge its operation leaves by");
        }
        kinds.erase(found);
    }
    if (optional) {
        const auto found = std::find(kinds.begin(), kinds.end(), *optional);
        if (found != kinds.end()) {
            kinds.erase(found);
        }
    }
    if (!kinds.empty()) {
        return refuse(kRules, at(index) + " has an edge its operation cannot leave by, or one twice");
    }
    return {};
}

// The operations on stored pointers, derived in check_stored.cpp (MEM-070).
bool stores(const Operation& operation) {
    return std::holds_alternative<Store>(operation) || std::holds_alternative<ReadStored>(operation);
}

bool takes_chunk(const Operation& operation) {
    return std::holds_alternative<Begin>(operation) || std::holds_alternative<Read>(operation) ||
           std::holds_alternative<ReadPointer>(operation) || std::holds_alternative<Write>(operation) ||
           std::holds_alternative<End>(operation) || std::holds_alternative<Release>(operation) ||
           std::holds_alternative<Launder>(operation) || std::holds_alternative<Offset>(operation) ||
           std::holds_alternative<Member>(operation) || stores(operation);
}

bool instantiates(const Operation& operation) {
    return std::holds_alternative<Call>(operation) || std::holds_alternative<Return>(operation) ||
           std::holds_alternative<Unwind>(operation);
}

kernel::Proposition negation(const kernel::Proposition& proposition) {
    return kernel::Proposition::implication(proposition, kernel::Proposition::falsity());
}

// One rule application: the node, its input and what the rule derives.
class Rule {
  public:
    Rule(const kernel::Context& definitions, const FunctionFacts& facts, std::uint32_t index, const NodeProof& proof)
        : definitions_(definitions),
          facts_(facts),
          function_(*facts.function),
          node_(function_.nodes[index]),
          index_(index),
          proof_(proof),
          context_(proof.input.context),
          state_(proof.input.resources) {}

    Checked<NodeDerivation> run() {
        Checked<void> applied = std::visit([&](const auto& operation) { return apply(operation); }, node_.operation);
        if (!applied) {
            return std::unexpected(std::move(applied.error()));
        }
        // The states, in the node's own edge order.
        for (const auto& edge : node_.edges) {
            const auto found = std::find_if(outcomes_.begin(), outcomes_.end(),
                                            [&](const auto& outcome) { return outcome.first == edge.kind; });
            if (found == outcomes_.end()) {
                return refuse(kRules, at(index_) + " has an edge its rule leaves nothing on");
            }
            derivation_.edges.push_back(found->second);
        }
        return std::move(derivation_);
    }

  private:
    const kernel::Context& definitions_;
    const FunctionFacts& facts_;
    const Function& function_;
    const Node& node_;
    std::uint32_t index_;
    const NodeProof& proof_;
    const std::vector<kernel::Proposition>& context_;
    const ResourceState& state_;
    NodeDerivation derivation_;
    std::vector<std::pair<EdgeKind, NodeState>> outcomes_;

    void owe(std::optional<kernel::Proposition> proposition) {
        if (proposition) {
            derivation_.owed.push_back(std::move(*proposition));
        }
    }

    void leave(EdgeKind kind, std::vector<kernel::Proposition> context, ResourceState state) {
        outcomes_.emplace_back(kind, NodeState{std::move(context), std::move(state)});
    }

    std::unexpected<std::string> fail(std::string_view what) const {
        return refuse(kRules, at(index_) + ": " + std::string(what));
    }

    bool pointer(PointerVar pointer) const {
        return pointer.value < function_.pointers;
    }

    // A pointer an operation gives a value to: never a parameter, whose
    // entry value the contract's outcomes speak of.
    bool assignable(PointerVar pointer) const {
        return this->pointer(pointer) && pointer.value >= function_.contract.pointer_parameters;
    }

    bool fresh_version(Version version) const {
        return version.value < function_.versions && !holds_version(state_, version);
    }

    // The variable a value lands in, and the one its old value moves to, of
    // the same type, which nothing mentions yet (MEM-020). A closure speaks of
    // the values of each variable's type alone, so an old value outside the
    // type of the variable that keeps it would escape every closure.
    Checked<void> renames(LogicalVar target, LogicalVar saved, const kernel::Term* value) const {
        const auto count = static_cast<std::uint32_t>(function_.logical.size());
        if (target.value >= count || saved.value >= count || target.value < facts_.parameters ||
            saved.value < facts_.parameters || target == saved) {
            return fail("assigns a parameter or a variable the function does not have, or saves it in itself");
        }
        if (!(function_.logical[saved.value] == function_.logical[target.value])) {
            return refuse("MEM-020", at(index_) + ": saves the old value in a variable of another type");
        }
        const bool used = state_mentions(state_, saved) ||
                          std::any_of(context_.begin(), context_.end(),
                                      [&](const auto& member) { return mentions(member, saved.value); }) ||
                          (value != nullptr && mentions(*value, saved.value));
        if (used) {
            return fail("saves the old value in a variable already mentioned");
        }
        return {};
    }

    Checked<Provenance> designated(PointerVar pointer) const {
        if (!this->pointer(pointer)) {
            return fail("names a pointer variable the function does not have");
        }
        const Provenance* fact = provenance_of(state_, pointer);
        if (fact == nullptr) {
            return refuse("MEM-013", at(index_) + ": pointer variable " + std::to_string(pointer.value) +
                                         " designates nothing the state knows of");
        }
        return *fact;
    }

    Checked<Chunk> taken() const {
        if (!proof_.chunk || *proof_.chunk >= state_.chunks.size()) {
            return fail("names no chunk it holds");
        }
        return state_.chunks[*proof_.chunk];
    }

    // The chunk a pointer's access goes through: of its region, and of its
    // generation where `generation` is set.
    Checked<Chunk> through(const Provenance& fact, bool generation) const {
        auto chunk = taken();
        if (!chunk) {
            return chunk;
        }
        if (chunk->footprint.region != fact.region || (generation && chunk->footprint.generation != fact.generation)) {
            return refuse("MEM-013", at(index_) + ": the chunk named is not of the region and generation the "
                                                  "pointer designates");
        }
        return chunk;
    }

    // The state with the chunk taken() names erased; it is called only once
    // taken() has found that chunk.
    ResourceState without_taken() const {
        ResourceState state = state_;
        if (proof_.chunk && *proof_.chunk < state.chunks.size()) {
            erase_at(state.chunks, *proof_.chunk);
        }
        return state;
    }

    Checked<void> apply(const Assign& operation) {
        if (auto good = renames(operation.target, operation.saved, &operation.value); !good) {
            return good;
        }
        if (auto good = assigns_contents(facts_, state_, operation.target, operation.saved, true); !good) {
            return good;
        }
        if (!in_scope(operation.value, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("assigns a term over a variable the function does not have");
        }
        if (auto good = runtime_term(function_.contract, operation.value, at(index_) + "'s value"); !good) {
            return good;
        }
        const auto type = type_of(definitions_, facts_, operation.value);
        if (!type || !(*type == function_.logical[operation.target.value])) {
            return fail("assigns a term not of its target's type");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        const Renaming renaming = {{operation.target.value, operation.saved.value}};
        auto context = rename_context(context_, renaming);
        context.push_back(
            kernel::Proposition::equality(*type, kernel::Term::variable(kernel::VarIndex{operation.target.value}),
                                          rename(operation.value, renaming)));
        ResourceState state = state_;
        rename_state(state, renaming);
        leave(EdgeKind::Normal, std::move(context), std::move(state));
        return {};
    }

    Checked<void> apply(const Branch& operation) {
        if (!in_scope(operation.condition, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("branches on a proposition over a variable the function does not have");
        }
        if (auto good = runtime_term(function_.contract, operation.condition, at(index_) + "'s condition"); !good) {
            return good;
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::True, EdgeKind::False}); !good) {
            return good;
        }
        auto taken = context_;
        taken.push_back(operation.condition);
        auto other = context_;
        other.push_back(negation(operation.condition));
        leave(EdgeKind::True, std::move(taken), state_);
        leave(EdgeKind::False, std::move(other), state_);
        return {};
    }

    Checked<void> apply(const TestNull& operation) {
        if (!pointer(operation.pointer)) {
            return fail("tests a pointer variable the function does not have");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::NotNull, EdgeKind::Null}); !good) {
            return good;
        }
        ResourceState opened = state_;
        ResourceState null = state_;
        std::erase_if(opened.guarded, [&](const Guarded& guarded) { return guarded.pointer == operation.pointer; });
        std::erase_if(null.guarded, [&](const Guarded& guarded) { return guarded.pointer == operation.pointer; });
        for (const auto& guarded : state_.guarded) {
            if (guarded.pointer != operation.pointer) {
                continue;
            }
            opened.chunks.insert(opened.chunks.end(), guarded.chunks.begin(), guarded.chunks.end());
            opened.releases.insert(opened.releases.end(), guarded.releases.begin(), guarded.releases.end());
            opened.provenance.push_back(guarded.provenance);
            opened.extents.insert(opened.extents.end(), guarded.extents.begin(), guarded.extents.end());
        }
        if (!contains(null.null, operation.pointer)) {
            null.null.push_back(operation.pointer);
        }
        leave(EdgeKind::NotNull, context_, std::move(opened));
        leave(EdgeKind::Null, context_, std::move(null));
        return {};
    }

    Checked<void> acquire_form(const Acquire& operation) const {
        const bool automatic =
            operation.storage == StorageKind::Automatic || operation.storage == StorageKind::Temporary;
        if (automatic) {
            if (operation.form != ReleaseForm::ScopeEnd || operation.may_return_null ||
                !operation.deallocator.empty()) {
                return refuse("MEM-012", at(index_) + ": automatic storage is released by its scope's end alone");
            }
            return {};
        }
        if (operation.storage != StorageKind::Dynamic) {
            return refuse("MEM-012", at(index_) + ": " + describe(operation.storage) +
                                         " storage is not acquired by an operation of the function");
        }
        if (operation.form == ReleaseForm::ScopeEnd || operation.form > ReleaseForm::Custom ||
            (operation.form == ReleaseForm::Custom) == operation.deallocator.empty()) {
            return refuse("MEM-012", at(index_) + ": dynamic storage names no deallocation form it can be "
                                                  "released by");
        }
        if (operation.form == ReleaseForm::Free && !operation.may_return_null) {
            return refuse("MEM-012", at(index_) + ": an allocation released by free may return null");
        }
        return {};
    }

    Checked<void> apply(const Acquire& operation) {
        if (!assignable(operation.result) || operation.region.value >= function_.regions ||
            operation.region.value < function_.contract.regions || operation.stride < 1 ||
            !in_scope(operation.leaves, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("acquires into a parameter, a region of the contract or one the function does not have, "
                        "or with no stride");
        }
        if (auto good = runtime_term(function_.contract, operation.leaves, at(index_) + "'s leaves"); !good) {
            return good;
        }
        if (state_mentions(state_, operation.region)) {
            return refuse("MEM-008", at(index_) + ": the region acquired is already mentioned");
        }
        if (auto good = acquire_form(operation); !good) {
            return good;
        }
        const bool throws =
            operation.storage == StorageKind::Dynamic && !operation.may_return_null &&
            (operation.form == ReleaseForm::DeleteScalar || operation.form == ReleaseForm::DeleteArray ||
             operation.form == ReleaseForm::OperatorDelete);
        if (throws) {
            if (auto good = edges_are(node_, index_, {EdgeKind::Normal, EdgeKind::Exceptional}); !good) {
                return good;
            }
        } else if (operation.storage == StorageKind::Dynamic) {
            if (auto good = edges_are(node_, index_, {EdgeKind::Normal}, EdgeKind::Exceptional); !good) {
                return good;
            }
        } else if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe(owe_at_most(integer(0), operation.leaves));
        const Provenance fact{operation.result, operation.region, Generation{0},   integer(0),
                              integer(0),       operation.leaves, operation.stride};
        const Chunk chunk{Footprint{operation.region, Generation{0}, integer(0), operation.leaves}, Fraction::whole(),
                          ObjectState::Absent, Version{0}};
        const ReleaseToken token{operation.region, operation.form, operation.deallocator};
        const RegionExtent extent{operation.region, operation.leaves, operation.storage};
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        if (operation.may_return_null) {
            state.guarded.push_back(Guarded{operation.result, fact, {chunk}, {token}, {extent}});
        } else {
            state.chunks.push_back(chunk);
            state.releases.push_back(token);
            state.provenance.push_back(fact);
            state.extents.push_back(extent);
        }
        leave(EdgeKind::Normal, context_, std::move(state));
        leave(EdgeKind::Exceptional, context_, state_);
        return {};
    }

    Checked<void> apply(const Begin& operation) {
        auto fact = designated(operation.storage);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, false);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!assignable(operation.result) || operation.leaves < 1 || operation.stride < 1 ||
            (operation.established != ObjectState::Indeterminate &&
             operation.established != ObjectState::Initialized) ||
            !fresh_version(operation.version)) {
            return fail("begins objects into a parameter, in no leaf, with no stride, in no live state or at a "
                        "version already held");
        }
        if (!chunk->permission.is_whole() || chunk->state != ObjectState::Absent) {
            return refuse("MEM-011", at(index_) + ": a lifetime begins only in absent storage held whole");
        }
        // Named contents are stored by an initialization of one leaf (MEM-062).
        if (operation.established == ObjectState::Initialized && operation.leaves != 1 &&
            contents_of(facts_, operation.version)) {
            return refuse("MEM-062", at(index_) + ": named contents are stored in one leaf");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        const kernel::Term end = plus(fact->offset, integer(operation.leaves));
        owe(owe_equal(chunk->footprint.lo, fact->offset));
        owe(owe_equal(chunk->footprint.hi, end));
        ResourceState state = without_taken();
        state.chunks.push_back(Chunk{chunk->footprint, Fraction::whole(), operation.established, operation.version});
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        state.provenance.push_back(Provenance{operation.result, fact->region, chunk->footprint.generation, fact->offset,
                                              fact->offset, end, operation.stride});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    // What every access owes: its leaves inside the chunk and inside the
    // array object the pointer designates.
    void owe_access(const Chunk& chunk, const Provenance& fact, std::uint32_t leaves) {
        const kernel::Term end = plus(fact.offset, integer(leaves));
        owe(owe_at_most(chunk.footprint.lo, fact.offset));
        owe(owe_at_most(end, chunk.footprint.hi));
        owe(owe_at_most(end, fact.object_hi));
    }

    Checked<void> apply(const Read& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (auto good = renames(operation.target, operation.saved, nullptr); !good) {
            return good;
        }
        if (auto good = assigns_contents(facts_, state_, operation.target, operation.saved, false); !good) {
            return good;
        }
        if (operation.leaves < 1 || chunk->state != ObjectState::Initialized || chunk->version != operation.version) {
            return refuse("MEM-011", at(index_) + ": a read needs initialized objects at the version it reads");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe_access(*chunk, *fact, operation.leaves);
        const Renaming renaming = {{operation.target.value, operation.saved.value}};
        ResourceState state = state_;
        rename_state(state, renaming);
        auto context = rename_context(context_, renaming);
        // The value read is the contents of the version read (MEM-062).
        if (auto contents = read_contents(facts_, operation.target, operation.version, operation.leaves)) {
            context.push_back(std::move(*contents));
        }
        leave(EdgeKind::Normal, std::move(context), std::move(state));
        return {};
    }

    Checked<void> apply(const ReadPointer& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!assignable(operation.target)) {
            return fail("reads a pointer into a parameter or a variable the function does not have");
        }
        if (chunk->state != ObjectState::Initialized || chunk->version != operation.version) {
            return refuse("MEM-011", at(index_) + ": a read needs initialized objects at the version it reads");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe_access(*chunk, *fact, 1);
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.target); !good) {
            return good;
        }
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Write& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (operation.leaves < 1 || !fresh_version(operation.version)) {
            return fail("writes no leaf, or at a version already held");
        }
        if (!chunk->permission.is_whole() || chunk->state == ObjectState::Absent) {
            return refuse("MEM-011", at(index_) + ": a write needs live objects held whole");
        }
        // Named contents are stored in one leaf, the whole chunk (MEM-062).
        const bool named = contents_of(facts_, operation.version).has_value();
        if (named && operation.leaves != 1) {
            return refuse("MEM-062", at(index_) + ": named contents are stored in one leaf");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe_access(*chunk, *fact, operation.leaves);
        if (named) {
            owe(owe_equal(chunk->footprint.lo, fact->offset));
            owe(owe_equal(chunk->footprint.hi, plus(fact->offset, integer(operation.leaves))));
        }
        const bool exact =
            chunk->footprint.lo == fact->offset && chunk->footprint.hi == plus(fact->offset, integer(operation.leaves));
        const ObjectState written =
            chunk->state == ObjectState::Initialized || exact ? ObjectState::Initialized : ObjectState::Indeterminate;
        ResourceState state = without_taken();
        state.chunks.push_back(Chunk{chunk->footprint, Fraction::whole(), written, operation.version});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const End& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (operation.leaves < 1 || !fresh_version(operation.version) ||
            chunk->footprint.generation.value == std::numeric_limits<std::uint32_t>::max()) {
            return fail("ends no leaf, or objects at a version already held, or past the last generation");
        }
        if (!chunk->permission.is_whole() || chunk->state == ObjectState::Absent) {
            return refuse("MEM-011", at(index_) + ": a lifetime ends only for live objects held whole");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        const kernel::Term end = plus(fact->offset, integer(operation.leaves));
        owe(owe_equal(chunk->footprint.lo, fact->offset));
        owe(owe_equal(chunk->footprint.hi, end));
        owe(owe_at_most(end, fact->object_hi));
        Footprint ended = chunk->footprint;
        ended.generation.value += 1;
        ResourceState state = without_taken();
        state.chunks.push_back(Chunk{std::move(ended), Fraction::whole(), ObjectState::Absent, operation.version});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Release& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, false);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!chunk->permission.is_whole() || chunk->state != ObjectState::Absent) {
            return refuse("MEM-012", at(index_) + ": storage is released only held whole with every object ended");
        }
        const auto token = std::find_if(state_.releases.begin(), state_.releases.end(),
                                        [&](const ReleaseToken& held) { return held.region == fact->region; });
        if (operation.form == ReleaseForm::Unspecified || token == state_.releases.end() ||
            token->form != operation.form || token->deallocator != operation.deallocator) {
            return refuse("MEM-012", at(index_) + ": released by " + describe(operation.form) +
                                         " without the authority to release it so");
        }
        const auto extent = std::find_if(state_.extents.begin(), state_.extents.end(),
                                         [&](const RegionExtent& known) { return known.region == fact->region; });
        if (extent == state_.extents.end()) {
            return refuse("MEM-012", at(index_) + ": the released region's extent is not known");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe(owe_equal(fact->offset, integer(0)));
        owe(owe_equal(chunk->footprint.lo, integer(0)));
        owe(owe_equal(chunk->footprint.hi, extent->leaves));
        ResourceState state = without_taken();
        state.releases.erase(state.releases.begin() + (token - state_.releases.begin()));
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Launder& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, false);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!assignable(operation.result) || operation.leaves < 1 || operation.stride < 1) {
            return fail("launders into a parameter, or no leaf, or with no stride");
        }
        if (chunk->state == ObjectState::Absent) {
            return refuse("MEM-011", at(index_) + ": a pointer designates only live objects");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        const kernel::Term end = plus(fact->offset, integer(operation.leaves));
        owe(owe_at_most(chunk->footprint.lo, fact->offset));
        owe(owe_at_most(end, chunk->footprint.hi));
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        state.provenance.push_back(Provenance{operation.result, fact->region, chunk->footprint.generation, fact->offset,
                                              fact->offset, end, operation.stride});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Offset& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!assignable(operation.result) ||
            !in_scope(operation.index, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("offsets into a parameter, or by a term over a variable the function does not have");
        }
        if (auto good = runtime_term(function_.contract, operation.index, at(index_) + "'s index"); !good) {
            return good;
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        const kernel::Term moved = plus(fact->offset, times(operation.index, integer(fact->stride)));
        owe(owe_below(chunk->footprint.lo, chunk->footprint.hi));
        owe(owe_at_most(fact->object_lo, moved));
        owe(owe_at_most(moved, fact->object_hi));
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        state.provenance.push_back(Provenance{operation.result, fact->region, fact->generation, moved, fact->object_lo,
                                              fact->object_hi, fact->stride});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Member& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        auto chunk = through(*fact, true);
        if (!chunk) {
            return std::unexpected(std::move(chunk.error()));
        }
        if (!assignable(operation.result) || operation.stride < 1 ||
            std::uint64_t{operation.leaf_offset} + operation.leaves > fact->stride) {
            return fail("forms a member into a parameter, with no stride, or outside the element");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe(owe_below(chunk->footprint.lo, chunk->footprint.hi));
        owe(owe_at_most(plus(fact->offset, integer(fact->stride)), fact->object_hi));
        const kernel::Term base = plus(fact->offset, integer(operation.leaf_offset));
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        state.provenance.push_back(Provenance{operation.result, fact->region, fact->generation, base, base,
                                              plus(base, integer(operation.leaves)), operation.stride});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Copy& operation) {
        if (!assignable(operation.result) || !pointer(operation.source)) {
            return fail("copies into a parameter, or a pointer variable the function does not have");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        ResourceState state = state_;
        if (operation.result != operation.source) {
            if (auto good = overwrite_pointer(state, operation.result); !good) {
                return good;
            }
            for (const auto& fact : state_.provenance) {
                if (fact.pointer == operation.source) {
                    Provenance copied = fact;
                    copied.pointer = operation.result;
                    state.provenance.push_back(std::move(copied));
                }
            }
            if (contains(state_.null, operation.source)) {
                state.null.push_back(operation.result);
            }
        }
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Null& operation) {
        if (!assignable(operation.result)) {
            return fail("nulls a parameter or a pointer variable the function does not have");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        ResourceState state = state_;
        if (auto good = overwrite_pointer(state, operation.result); !good) {
            return good;
        }
        state.null.push_back(operation.result);
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Assume& operation) {
        const Scope scope{static_cast<std::uint32_t>(function_.logical.size()), function_.pointers, function_.regions};
        if (auto fits = state_in_scope(operation.granted, scope, at(index_) + "'s trusted boundary"); !fits) {
            return fits;
        }
        if (operation.boundary.empty()) {
            return refuse("MEM-022", at(index_) + ": a trusted boundary without a name");
        }
        // A stored leaf is made by a store alone (MEM-070).
        if (!operation.granted.stored.empty()) {
            return refuse("MEM-070", at(index_) + ": a trusted boundary grants a stored leaf");
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        ResourceState state = state_;
        append(state, operation.granted);
        derivation_.assumptions.push_back(
            Assumption{Assumption::Kind::TrustedBoundary, operation.boundary, function_.contract.symbol});
        leave(EdgeKind::Normal, context_, std::move(state));
        return {};
    }

    Checked<void> apply(const Terminate& /*operation*/) {
        return edges_are(node_, index_, {});
    }

    // The proposition is owed here and holds after; nothing else changes
    // (MEM-017, MEM-063).
    Checked<void> apply(const Require& operation) {
        if (!in_scope(operation.proposition, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("requires a proposition over a variable the function does not have");
        }
        if (auto good = runtime_term(function_.contract, operation.proposition, at(index_) + "'s proposition"); !good) {
            return good;
        }
        if (auto good = edges_are(node_, index_, {EdgeKind::Normal}); !good) {
            return good;
        }
        owe(operation.proposition);
        auto context = context_;
        context.push_back(operation.proposition);
        leave(EdgeKind::Normal, std::move(context), state_);
        return {};
    }

    // Calls, returns and unwinds are derived whole in check_call.cpp.
    Checked<void> apply(const Call& /*operation*/) {
        return fail("a call reached the wrong rule");
    }
    Checked<void> apply(const Return& /*operation*/) {
        return fail("a return reached the wrong rule");
    }
    Checked<void> apply(const Unwind& /*operation*/) {
        return fail("an unwind reached the wrong rule");
    }
    // Stored pointers are derived whole in check_stored.cpp.
    Checked<void> apply(const Store& /*operation*/) {
        return fail("a store reached the wrong rule");
    }
    Checked<void> apply(const ReadStored& /*operation*/) {
        return fail("a stored read reached the wrong rule");
    }
};

} // namespace

Checked<FunctionFacts> facts_of(const Function& function) {
    if (function.logical.size() > kMaxVariables || function.pointers > kMaxVariables ||
        function.regions > kMaxVariables || function.versions > kMaxVariables ||
        function.callees.size() > kMaxVariables || function.nodes.empty() || function.nodes.size() > kMaxNodes) {
        return refuse("MEM-021",
                      "function " + function.contract.symbol + " has no node, or is past the checker's bounds");
    }
    if (auto good = summary_well_formed(function.contract); !good) {
        return std::unexpected(std::move(good.error()));
    }
    const Summary& contract = function.contract;
    FunctionFacts facts;
    facts.function = &function;
    facts.parameters =
        static_cast<std::uint32_t>(contract.logical_parameters.size() + contract.ghost_parameters.size());
    std::vector<kernel::Type> parameters = contract.logical_parameters;
    parameters.insert(parameters.end(), contract.ghost_parameters.begin(), contract.ghost_parameters.end());
    if (contract.origin != SummaryOrigin::Checked || function.logical.size() < parameters.size() ||
        !std::equal(parameters.begin(), parameters.end(), function.logical.begin()) ||
        function.pointers < contract.pointer_parameters || function.regions < contract.regions) {
        return refuse("MEM-019", "function " + contract.symbol +
                                     "'s contract is not checked here, or its parameters are not the function's "
                                     "first variables");
    }
    for (const auto& node : function.nodes) {
        if (node.edges.size() > 2) {
            return refuse("MEM-017", "function " + contract.symbol + " has a node with more than two edges");
        }
        for (const auto& edge : node.edges) {
            if (edge.target >= function.nodes.size() || edge.kind > EdgeKind::Null) {
                return refuse("MEM-021", "function " + contract.symbol + " has an edge to no node");
            }
        }
    }
    if (auto good = name_contents(function, facts); !good) {
        return std::unexpected(std::move(good.error()));
    }
    facts.locals.assign(function.logical.rbegin(), function.logical.rend());
    facts.automatic.assign(function.regions, false);
    for (const auto& node : function.nodes) {
        if (const auto* acquire = std::get_if<Acquire>(&node.operation)) {
            if (acquire->region.value < function.regions &&
                (acquire->storage == StorageKind::Automatic || acquire->storage == StorageKind::Temporary)) {
                facts.automatic[acquire->region.value] = true;
            }
        } else if (const auto* write = std::get_if<Write>(&node.operation)) {
            facts.established.push_back(write->version);
        } else if (const auto* begin = std::get_if<Begin>(&node.operation)) {
            facts.established.push_back(begin->version);
        } else if (const auto* end = std::get_if<End>(&node.operation)) {
            facts.established.push_back(end->version);
        } else if (const auto* store = std::get_if<Store>(&node.operation)) {
            facts.established.push_back(store->version);
        }
    }
    std::sort(facts.established.begin(), facts.established.end());
    return facts;
}

Checked<kernel::Type> type_of(const kernel::Context& definitions, const FunctionFacts& facts,
                              const kernel::Term& term) {
    auto type = kernel::type_of(definitions, facts.locals, term);
    if (!type) {
        return refuse("MEM-020", "a term the kernel does not type");
    }
    return *type;
}

bool established(const FunctionFacts& facts, Version version) {
    return std::binary_search(facts.established.begin(), facts.established.end(), version);
}

Checked<NodeDerivation> derive(const SummaryIndex& summaries, const kernel::Context& definitions,
                               const FunctionFacts& facts, std::uint32_t index, const NodeProof& proof) {
    const Function& function = *facts.function;
    if (index >= function.nodes.size()) {
        return refuse("MEM-021", "a proof of a node the program does not have");
    }
    const Node& node = function.nodes[index];
    const std::string where = "function " + function.contract.symbol + " " + at(index);
    const Scope scope{static_cast<std::uint32_t>(function.logical.size()), function.pointers, function.regions};
    if (auto fits = state_in_scope(proof.input.resources, scope, where); !fits) {
        return std::unexpected(std::move(fits.error()));
    }
    if (auto fits = context_in_scope(proof.input.context, scope.logical, where); !fits) {
        return std::unexpected(std::move(fits.error()));
    }
    if (proof.chunk.has_value() != takes_chunk(node.operation)) {
        return refuse("MEM-021", where + " names a chunk its rule does not take, or none it does");
    }
    if (proof.instantiation.has_value() && !instantiates(node.operation)) {
        return refuse("MEM-021", where + " instantiates a summary its operation does not use");
    }
    if (std::holds_alternative<Call>(node.operation)) {
        return derive_call(summaries, definitions, facts, node, proof);
    }
    if (std::holds_alternative<Return>(node.operation) || std::holds_alternative<Unwind>(node.operation)) {
        return derive_exit(definitions, facts, node, proof);
    }
    if (stores(node.operation)) {
        auto derived = derive_stored(facts, index, proof);
        if (!derived) {
            return std::unexpected(where + ": " + derived.error());
        }
        return derived;
    }
    Rule rule(definitions, facts, index, proof);
    auto derived = rule.run();
    if (!derived) {
        return std::unexpected(where + ": " + derived.error());
    }
    return derived;
}

} // namespace cppl::resource::detail
