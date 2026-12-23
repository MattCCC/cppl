// Calls, returns and unwinds: the rules that instantiate a summary (SPEC.md
// MEM-019). A call consumes what the callee's summary requires from the
// caller's state, keeps the rest as the frame, and adds what each outcome
// leaves; a return or an unwind leaves exactly the function's own contract.

#include "check_support.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <initializer_list>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kSummaries = "MEM-019";

bool before(const Callee& left, const Callee& right) {
    return std::tie(left.symbol, left.implementation) < std::tie(right.symbol, right.implementation);
}

template <typename T> bool distinct(const std::vector<T>& items) {
    for (std::size_t index = 0; index < items.size(); ++index) {
        for (std::size_t other = index + 1; other < items.size(); ++other) {
            if (items[index] == items[other]) {
                return false;
            }
        }
    }
    return true;
}

// The form and deallocator of each authority an unspecified one stood for,
// by the caller's region.
using Forms = std::vector<std::pair<RegionVar, ReleaseToken>>;

// Removes one atom equal to `item`, or says it is not there.
template <typename T> bool consume(std::vector<T>& held, const T& item) {
    const auto found = std::find(held.begin(), held.end(), item);
    if (found == held.end()) {
        return false;
    }
    held.erase(found);
    return true;
}

// An authority the summary requires: exactly, or, unspecified, the caller's
// one for the region, whatever its form.
bool consume_token(std::vector<ReleaseToken>& held, const ReleaseToken& token, Forms* forms) {
    if (token.form != ReleaseForm::Unspecified) {
        return consume(held, token);
    }
    // An authority a stored leaf owned meets only a requirement that keeps it
    // from being dropped, and only such a requirement is met by it (MEM-071).
    const auto found = std::find_if(held.begin(), held.end(), [&](const ReleaseToken& candidate) {
        return candidate.region == token.region && candidate.owned == token.owned;
    });
    if (found == held.end()) {
        return false;
    }
    if (forms != nullptr) {
        forms->emplace_back(token.region, *found);
    }
    held.erase(found);
    return true;
}

// The caller hands over what the summary's state requires: its chunks and
// authorities consumed, its facts present, each guarded requirement met by
// the same guarded resources, by the pointer being null, or by the resources
// held unguarded (MEM-014).
Checked<void> hand_over(ResourceState& held, const ResourceState& required, Forms& forms) {
    for (const auto& chunk : required.chunks) {
        if (!consume(held.chunks, chunk)) {
            return refuse(kSummaries, "the caller does not hold a chunk the callee requires");
        }
    }
    for (const auto& token : required.releases) {
        if (!consume_token(held.releases, token, &forms)) {
            return refuse(kSummaries, "the caller does not hold an authority the callee requires");
        }
    }
    for (const auto& guarded : required.guarded) {
        if (consume(held.guarded, guarded) || contains(held.null, guarded.pointer)) {
            continue;
        }
        if (!contains(held.provenance, guarded.provenance)) {
            return refuse("MEM-014", "a guarded requirement is met by neither guarded resources, a null pointer "
                                     "nor the pointer's provenance");
        }
        for (const auto& chunk : guarded.chunks) {
            if (!consume(held.chunks, chunk)) {
                return refuse("MEM-014", "the caller does not hold a chunk a guarded requirement names");
            }
        }
        for (const auto& token : guarded.releases) {
            if (!consume_token(held.releases, token, nullptr)) {
                return refuse("MEM-014", "the caller does not hold an authority a guarded requirement names");
            }
        }
        for (const auto& extent : guarded.extents) {
            if (!contains(held.extents, extent)) {
                return refuse("MEM-014", "the caller does not know an extent a guarded requirement names");
            }
        }
    }
    // A stored leaf the callee requires, closed, exactly (MEM-071).
    for (const auto& stored : required.stored) {
        if (!consume(held.stored, stored)) {
            return refuse("MEM-071", "the caller does not hold a stored leaf the callee requires");
        }
    }
    if (!facts_within(required, held)) {
        return refuse(kSummaries, "the caller does not know a fact the callee requires");
    }
    return {};
}

// An outcome's unspecified authorities given back in the caller's forms.
Checked<void> give_back(ResourceState& outcome, const Forms& forms) {
    const auto resolve = [&](ReleaseToken& token) {
        if (token.form != ReleaseForm::Unspecified) {
            return true;
        }
        for (const auto& [region, held] : forms) {
            if (region == token.region) {
                token.form = held.form;
                token.deallocator = held.deallocator;
                return true;
            }
        }
        return false;
    };
    bool good = true;
    for (auto& token : outcome.releases) {
        good = resolve(token) && good;
    }
    for (auto& guarded : outcome.guarded) {
        for (auto& token : guarded.releases) {
            good = resolve(token) && good;
        }
    }
    if (!good) {
        return refuse(kSummaries, "an outcome gives back an authority the call did not hand over");
    }
    return {};
}

std::vector<kernel::Term> identity(std::uint32_t count) {
    std::vector<kernel::Term> terms;
    terms.reserve(count);
    for (std::uint32_t index = 0; index < count; ++index) {
        terms.push_back(kernel::Term::variable(kernel::VarIndex{index}));
    }
    return terms;
}

void add_chunk_versions(const ResourceState& state, std::vector<bool>& named) {
    const auto visit = [&](const Chunk& chunk) {
        if (chunk.version.value < named.size()) {
            named[chunk.version.value] = true;
        }
    };
    for (const auto& chunk : state.chunks) {
        visit(chunk);
    }
    for (const auto& guarded : state.guarded) {
        for (const auto& chunk : guarded.chunks) {
            visit(chunk);
        }
    }
    for (const auto& stored : state.stored) {
        visit(stored.holder);
    }
}

class CallRule {
  public:
    CallRule(const kernel::Context& definitions, const FunctionFacts& facts, const Node& node, const NodeProof& proof,
             const Summary& summary)
        : definitions_(definitions),
          facts_(facts),
          function_(*facts.function),
          node_(node),
          call_(std::get<Call>(node.operation)),
          proof_(proof),
          summary_(summary) {}

    Checked<NodeDerivation> run() {
        if (!proof_.instantiation) {
            return fail("no instantiation");
        }
        const Instantiation& with = *proof_.instantiation;
        if (auto good = shape(with); !good) {
            return std::unexpected(std::move(good.error()));
        }
        const ResourceState& input = proof_.input.resources;
        const auto& context = proof_.input.context;

        Mapping before;
        before.logical = call_.logical;
        before.logical.insert(before.logical.end(), with.logical.begin(), with.logical.end());
        for (std::size_t index = 0; index < with.regions.size(); ++index) {
            before.regions.emplace_back(with.regions[index], with.generations[index].value);
        }
        before.pointers = call_.pointers;
        before.versions = with.versions;

        auto required = instantiate(summary_.pre, before);
        if (!required) {
            return std::unexpected(std::move(required.error()));
        }
        NodeDerivation derivation;
        derivation.owed = instantiate(summary_.preconditions, before);
        if (auto good = live(input, before); !good) {
            return std::unexpected(std::move(good.error()));
        }
        ResourceState frame = input;
        Forms forms;
        if (auto good = hand_over(frame, *required, forms); !good) {
            return std::unexpected(std::move(good.error()));
        }

        // The results land; their old values move to the saved variables.
        Renaming renaming;
        for (std::size_t index = 0; index < call_.logical_results.size(); ++index) {
            renaming.emplace_back(call_.logical_results[index].value, call_.saved[index].value);
        }
        const auto renamed_context = rename_context(context, renaming);
        rename_state(frame, renaming);
        for (const auto pointer : call_.pointer_results) {
            if (auto good = overwrite_pointer(frame, pointer); !good) {
                return std::unexpected(std::move(good.error()));
            }
        }
        Mapping after = before;
        for (auto& term : after.logical) {
            term = rename(term, renaming);
        }
        for (const auto fresh : with.fresh) {
            after.regions.emplace_back(fresh, 0);
        }
        Mapping exceptional = after;
        for (const auto result : call_.logical_results) {
            after.logical.push_back(kernel::Term::variable(kernel::VarIndex{result.value}));
        }
        after.pointers.insert(after.pointers.end(), call_.pointer_results.begin(), call_.pointer_results.end());

        auto normal = outcome(summary_.normal, after, frame, renamed_context, forms);
        if (!normal) {
            return std::unexpected(std::move(normal.error()));
        }
        NodeState thrown{renamed_context, frame};
        if (summary_.exceptional) {
            auto left = outcome(*summary_.exceptional, exceptional, frame, renamed_context, forms);
            if (!left) {
                return std::unexpected(std::move(left.error()));
            }
            thrown = std::move(*left);
        } else {
            thrown.context.push_back(kernel::Proposition::falsity());
        }
        for (const auto& edge : node_.edges) {
            derivation.edges.push_back(edge.kind == EdgeKind::Normal ? *normal : thrown);
        }
        if (summary_.origin != SummaryOrigin::Checked) {
            derivation.assumptions.push_back(Assumption{summary_.origin == SummaryOrigin::Imported
                                                            ? Assumption::Kind::ImportedSummary
                                                            : Assumption::Kind::AssertedSummary,
                                                        summary_.symbol, function_.contract.symbol});
        }
        return derivation;
    }

  private:
    const kernel::Context& definitions_;
    const FunctionFacts& facts_;
    const Function& function_;
    const Node& node_;
    const Call& call_;
    const NodeProof& proof_;
    const Summary& summary_;

    std::unexpected<std::string> fail(std::string_view what) const {
        return refuse(kSummaries, "a call of " + summary_.symbol + ": " + std::string(what));
    }

    Checked<void> typed(const kernel::Term& term, const kernel::Type& type) const {
        if (!in_scope(term, static_cast<std::uint32_t>(function_.logical.size()))) {
            return fail("an argument over a variable the function does not have");
        }
        auto found = type_of(definitions_, facts_, term);
        if (!found || !(*found == type)) {
            return fail("an argument not of its parameter's type");
        }
        return {};
    }

    Checked<void> shape(const Instantiation& with) const {
        const Summary& summary = summary_;
        if (call_.logical.size() != summary.logical_parameters.size() ||
            with.logical.size() != summary.ghost_parameters.size() ||
            call_.pointers.size() != summary.pointer_parameters ||
            call_.logical_results.size() != summary.logical_results.size() ||
            call_.saved.size() != call_.logical_results.size() ||
            call_.pointer_results.size() != summary.pointer_results || with.regions.size() != summary.regions ||
            with.generations.size() != summary.regions || with.fresh.size() != summary.fresh_regions ||
            with.versions.size() < versions_named(summary)) {
            return fail("its arguments, results or instantiation do not match the summary's parameters");
        }
        for (std::size_t index = 0; index < call_.logical.size(); ++index) {
            if (auto good = typed(call_.logical[index], summary.logical_parameters[index]); !good) {
                return good;
            }
            if (auto good = runtime_term(function_.contract, call_.logical[index], "an argument of " + summary.symbol);
                !good) {
                return good;
            }
        }
        for (std::size_t index = 0; index < with.logical.size(); ++index) {
            if (auto good = typed(with.logical[index], summary.ghost_parameters[index]); !good) {
                return good;
            }
        }
        if (auto good = places(with); !good) {
            return good;
        }
        if (auto good = results(with); !good) {
            return good;
        }
        if (summary.exceptional) {
            if (auto good = edges({EdgeKind::Normal, EdgeKind::Exceptional}); !good) {
                return good;
            }
        } else if (auto good = edges({EdgeKind::Normal}); !good) {
            return good;
        }
        return {};
    }

    Checked<void> places(const Instantiation& with) const {
        for (const auto pointer : call_.pointers) {
            if (pointer.value >= function_.pointers) {
                return fail("a pointer argument the function does not have");
            }
        }
        for (const auto region : with.regions) {
            if (region.value >= function_.regions) {
                return fail("a region the function does not have");
            }
        }
        for (const auto region : with.fresh) {
            if (region.value >= function_.regions || region.value < function_.contract.regions ||
                contains(with.regions, region) || state_mentions(proof_.input.resources, region)) {
                return refuse("MEM-008", "a call of " + summary_.symbol +
                                             ": a fresh region that is the contract's, or already mentioned");
            }
        }
        if (!distinct(with.fresh)) {
            return fail("one fresh region twice");
        }
        // A version only an outcome holds is the contents the callee left:
        // fresh in the caller, as a write's is.
        std::vector<bool> required(with.versions.size(), false);
        std::vector<bool> left(with.versions.size(), false);
        add_chunk_versions(summary_.pre, required);
        add_chunk_versions(summary_.normal.state, left);
        if (summary_.exceptional) {
            add_chunk_versions(summary_.exceptional->state, left);
        }
        for (std::size_t index = 0; index < with.versions.size(); ++index) {
            if (left[index] && !required[index] &&
                (with.versions[index].value >= function_.versions ||
                 holds_version(proof_.input.resources, with.versions[index]))) {
                return fail("the contents a callee leaves are given a version already held");
            }
            // A call may change what it is given: its contents are unknown
            // after it, so no version it names has named contents (MEM-062).
            if ((left[index] || required[index]) && contents_of(facts_, with.versions[index])) {
                return refuse("MEM-062", "a call of " + summary_.symbol +
                                             " instantiates a version whose contents a variable names");
            }
        }
        return {};
    }

    Checked<void> results(const Instantiation& with) const {
        const auto count = static_cast<std::uint32_t>(function_.logical.size());
        for (std::size_t index = 0; index < call_.logical_results.size(); ++index) {
            const LogicalVar result = call_.logical_results[index];
            const LogicalVar saved = call_.saved[index];
            if (result.value >= count || saved.value >= count || result.value < facts_.parameters ||
                saved.value < facts_.parameters || contains(call_.logical_results, saved) ||
                !(function_.logical[result.value] == summary_.logical_results[index])) {
                return fail("a result lands in a parameter, a variable the function does not have, or one of "
                            "another type");
            }
            // As Rule::renames asks of an assignment and a read.
            if (!(function_.logical[saved.value] == function_.logical[result.value])) {
                return refuse("MEM-020", "a call of " + summary_.symbol +
                                             ": saves a result's old value in a variable of another type");
            }
            if (auto good = assigns_contents(facts_, proof_.input.resources, result, saved, false); !good) {
                return good;
            }
            const auto used = [&](const kernel::Term& term) {
                return mentions(term, saved.value);
            };
            const bool mentioned = state_mentions(proof_.input.resources, saved) ||
                                   std::any_of(proof_.input.context.begin(), proof_.input.context.end(),
                                               [&](const auto& member) { return mentions(member, saved.value); }) ||
                                   std::any_of(call_.logical.begin(), call_.logical.end(), used) ||
                                   std::any_of(with.logical.begin(), with.logical.end(), used);
            if (mentioned) {
                return fail("saves a result's old value in a variable already mentioned");
            }
        }
        if (!distinct(call_.logical_results) || !distinct(call_.saved) || !distinct(call_.pointer_results)) {
            return fail("one result variable twice");
        }
        for (const auto pointer : call_.pointer_results) {
            if (pointer.value >= function_.pointers || pointer.value < function_.contract.pointer_parameters ||
                contains(call_.pointers, pointer)) {
                return fail("a pointer result lands in a parameter, an argument or a variable the function does "
                            "not have");
            }
        }
        return {};
    }

    Checked<void> edges(std::initializer_list<EdgeKind> required) const {
        std::vector<EdgeKind> kinds;
        kinds.reserve(node_.edges.size());
        for (const auto& edge : node_.edges) {
            kinds.push_back(edge.kind);
        }
        for (const auto kind : required) {
            const auto found = std::find(kinds.begin(), kinds.end(), kind);
            if (found == kinds.end()) {
                return fail("an edge its callee may leave by is missing");
            }
            kinds.erase(found);
        }
        // A call's exceptional edge to a callee that cannot throw is allowed;
        // it carries `false`, and must be shown infeasible.
        std::erase(kinds, EdgeKind::Exceptional);
        if (!kinds.empty() || node_.edges.size() > 2) {
            return fail("an edge a call cannot leave by, or one twice");
        }
        return {};
    }

    Checked<void> live(const ResourceState& input, const Mapping& mapping) const {
        for (const auto& place : summary_.live) {
            ResourceState probe;
            probe.chunks.push_back(Chunk{place, Fraction::whole(), ObjectState::Initialized, Version{0}});
            Mapping places = mapping;
            places.versions.reset();
            auto mapped = instantiate(probe, places);
            if (!mapped) {
                return std::unexpected(std::move(mapped.error()));
            }
            const Footprint& footprint = mapped->chunks.front().footprint;
            const bool held = std::any_of(input.chunks.begin(), input.chunks.end(), [&](const Chunk& chunk) {
                return chunk.footprint == footprint && chunk.state != ObjectState::Absent;
            });
            if (!held) {
                return fail("a place it requires alive is not held alive");
            }
        }
        return {};
    }

    Checked<NodeState> outcome(const Outcome& outcome, const Mapping& mapping, const ResourceState& frame,
                               const std::vector<kernel::Proposition>& context, const Forms& forms) const {
        auto left = instantiate(outcome.state, mapping);
        if (!left) {
            return std::unexpected(std::move(left.error()));
        }
        if (auto good = give_back(*left, forms); !good) {
            return std::unexpected(std::move(good.error()));
        }
        NodeState state{context, frame};
        append(state.resources, *left);
        for (auto& fact : instantiate(outcome.facts, mapping)) {
            state.context.push_back(std::move(fact));
        }
        return state;
    }
};

} // namespace

Checked<SummaryIndex> index_summaries(const Certificate& certificate) {
    SummaryIndex index;
    for (const auto& function : certificate.functions) {
        const Summary& contract = function.program.contract;
        if (contract.origin != SummaryOrigin::Checked) {
            return refuse(kSummaries, "the contract of " + contract.symbol + " is not checked by its certificate");
        }
        index.entries.emplace_back(Callee{contract.symbol, contract.implementation}, &contract);
    }
    for (const auto& summary : certificate.imports) {
        if (summary.origin == SummaryOrigin::Checked) {
            return refuse(kSummaries, "the import " + summary.symbol +
                                          " claims a checked summary without its "
                                          "certificate");
        }
        index.entries.emplace_back(Callee{summary.symbol, summary.implementation}, &summary);
    }
    std::sort(index.entries.begin(), index.entries.end(),
              [](const auto& left, const auto& right) { return before(left.first, right.first); });
    for (std::size_t entry = 1; entry < index.entries.size(); ++entry) {
        if (index.entries[entry - 1].first == index.entries[entry].first) {
            return refuse("MEM-021", "two summaries of " + index.entries[entry].first.symbol + " under one identity");
        }
    }
    return index;
}

Checked<const Summary*> summary_of(const SummaryIndex& index, const Callee& callee) {
    const auto found = std::lower_bound(index.entries.begin(), index.entries.end(), callee,
                                        [](const auto& entry, const Callee& key) { return before(entry.first, key); });
    if (found == index.entries.end() || !(found->first == callee)) {
        return refuse(kSummaries, "no summary of " + callee.symbol + " under its implementation identity");
    }
    return found->second;
}

Checked<NodeDerivation> derive_call(const SummaryIndex& summaries, const kernel::Context& definitions,
                                    const FunctionFacts& facts, const Node& node, const NodeProof& proof) {
    const Call& call = std::get<Call>(node.operation);
    if (call.callee >= facts.function->callees.size()) {
        return refuse(kSummaries, "a call of a callee the function does not list");
    }
    auto summary = summary_of(summaries, facts.function->callees[call.callee]);
    if (!summary) {
        return std::unexpected(std::move(summary.error()));
    }
    CallRule rule(definitions, facts, node, proof, **summary);
    return rule.run();
}

Checked<NodeDerivation> derive_exit(const kernel::Context& definitions, const FunctionFacts& facts, const Node& node,
                                    const NodeProof& proof) {
    const Function& function = *facts.function;
    const Summary& contract = function.contract;
    const bool returns = std::holds_alternative<Return>(node.operation);
    if (!node.edges.empty()) {
        return refuse("MEM-017", "a return or an unwind has an edge");
    }
    NodeDerivation derivation;
    if (!returns && !contract.exceptional) {
        // An exit by an exception the contract says cannot happen: the node
        // must be unreachable.
        if (proof.instantiation) {
            return refuse(kSummaries, "an unreachable unwind instantiates its contract");
        }
        derivation.owed.push_back(kernel::Proposition::falsity());
        return derivation;
    }
    std::vector<RegionVar> fresh;
    if (proof.instantiation) {
        const Instantiation& with = *proof.instantiation;
        if (!with.regions.empty() || !with.generations.empty() || !with.versions.empty() || !with.logical.empty()) {
            return refuse(kSummaries, "a return or unwind instantiates its own contract with other than itself");
        }
        fresh = with.fresh;
    }
    if (fresh.size() != contract.fresh_regions || !distinct(fresh)) {
        return refuse(kSummaries, "a return or unwind names other than its contract's fresh regions");
    }
    for (const auto region : fresh) {
        if (region.value >= function.regions || region.value < contract.regions || facts.automatic[region.value]) {
            return refuse(kSummaries, "a fresh region handed back is the contract's, automatic, or not the "
                                      "function's");
        }
    }
    Mapping mapping;
    mapping.logical = identity(facts.parameters);
    for (std::uint32_t region = 0; region < contract.regions; ++region) {
        mapping.regions.emplace_back(RegionVar{region}, 0);
    }
    for (const auto region : fresh) {
        mapping.regions.emplace_back(region, 0);
    }
    for (std::uint32_t pointer = 0; pointer < contract.pointer_parameters; ++pointer) {
        mapping.pointers.emplace_back(pointer);
    }
    const Outcome* outcome = &contract.normal;
    if (const auto* exit = std::get_if<Return>(&node.operation)) {
        if (exit->logical_results.size() != contract.logical_results.size() ||
            exit->pointer_results.size() != contract.pointer_results) {
            return refuse(kSummaries, "a return's results are not its contract's");
        }
        for (std::size_t index = 0; index < exit->logical_results.size(); ++index) {
            const kernel::Term& term = exit->logical_results[index];
            auto type = in_scope(term, static_cast<std::uint32_t>(function.logical.size()))
                            ? type_of(definitions, facts, term)
                            : Checked<kernel::Type>(refuse(kSummaries, "out of scope"));
            if (!type || !(*type == contract.logical_results[index])) {
                return refuse(kSummaries, "a return's result is not of its contract's type");
            }
            if (auto good = runtime_term(contract, term, "a return's result"); !good) {
                return std::unexpected(std::move(good.error()));
            }
            mapping.logical.push_back(term);
        }
        for (const auto pointer : exit->pointer_results) {
            if (pointer.value >= function.pointers) {
                return refuse(kSummaries, "a return's pointer result is not the function's");
            }
            mapping.pointers.push_back(pointer);
        }
    } else if (contract.exceptional) {
        outcome = &*contract.exceptional;
    }
    auto left = instantiate(outcome->state, mapping);
    if (!left) {
        return std::unexpected(std::move(left.error()));
    }
    derivation.owed = instantiate(outcome->facts, mapping);
    const ResourceState& held = proof.input.resources;
    if (!same_linear(held, *left) || !facts_within(*left, held)) {
        return refuse(kSummaries, std::string(returns ? "a return" : "an unwind") +
                                      " does not leave exactly its contract's outcome");
    }
    for (std::uint32_t region = 0; region < function.regions; ++region) {
        if (facts.automatic[region] && holds_region(held, RegionVar{region})) {
            return refuse("MEM-012", "the function leaves holding automatic storage its scope releases");
        }
    }
    return derivation;
}

} // namespace cppl::resource::detail
