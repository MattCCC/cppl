#pragma once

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
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The checker's own pieces, shared by its translation units and by nothing
// else (SPEC.md MEM-016 to MEM-022). Each is a transcription of a definition
// of formal/rocq/ResourceCheck.v, named after it where the two differ.
namespace cppl::resource::detail {

template <typename T> using Checked = std::expected<T, std::string>;

// A refusal names the rule, by its SPEC.md identifier, and what was not
// established (MEM-022).
[[nodiscard]] std::unexpected<std::string> refuse(std::string_view rule, std::string_view what);

// The deepest term or proposition the checker walks. Rules build terms at
// most a few levels deeper than their inputs, and every input is held to it.
inline constexpr std::uint32_t kMaxDepth = 256;

template <typename T> [[nodiscard]] bool contains(const std::vector<T>& items, const T& item) {
    return std::find(items.begin(), items.end(), item) != items.end();
}

// ---------------------------------------------------------------------------
// Terms and propositions (check_terms.cpp).

// Whether every variable is below `logical` and nothing nests past kMaxDepth.
// A proposition's binders count: under one, the bound is one higher.
[[nodiscard]] bool in_scope(const kernel::Term& term, std::uint32_t logical);
[[nodiscard]] bool in_scope(const kernel::Proposition& proposition, std::uint32_t logical);

[[nodiscard]] bool mentions(const kernel::Term& term, std::uint32_t variable);
[[nodiscard]] bool mentions(const kernel::Proposition& proposition, std::uint32_t variable);

// Free variable `from` becomes free variable `to`, for each pair, at once.
using Renaming = std::vector<std::pair<std::uint32_t, std::uint32_t>>;

[[nodiscard]] kernel::Term rename(const kernel::Term& term, const Renaming& renaming);
[[nodiscard]] kernel::Proposition rename(const kernel::Proposition& proposition, const Renaming& renaming);

// Free variable i becomes `sigma[i]`, at once; every free variable must be
// below `sigma.size()`, which `in_scope` establishes first.
[[nodiscard]] kernel::Term substitute(const kernel::Term& term, std::span<const kernel::Term> sigma);
[[nodiscard]] kernel::Proposition substitute(const kernel::Proposition& proposition,
                                             std::span<const kernel::Term> sigma);

// ---------------------------------------------------------------------------
// States (check_state.cpp).

// The variables of each sort a state may name.
struct Scope {
    std::uint32_t logical = 0;
    std::uint32_t pointers = 0;
    std::uint32_t regions = 0;
};

[[nodiscard]] Checked<void> state_in_scope(const ResourceState& state, const Scope& scope, std::string_view where);
[[nodiscard]] Checked<void> context_in_scope(std::span<const kernel::Proposition> context, std::uint32_t logical,
                                             std::string_view where);

[[nodiscard]] bool state_mentions(const ResourceState& state, LogicalVar variable);
[[nodiscard]] bool state_mentions(const ResourceState& state, RegionVar region);
// Whether a chunk, authority or guarded resource -- what is linear -- names it.
[[nodiscard]] bool holds_region(const ResourceState& state, RegionVar region);
[[nodiscard]] bool holds_version(const ResourceState& state, Version version);

void rename_state(ResourceState& state, const Renaming& renaming);
[[nodiscard]] std::vector<kernel::Proposition> rename_context(std::span<const kernel::Proposition> context,
                                                              const Renaming& renaming);

// The first provenance fact of `pointer`, if the state has one.
[[nodiscard]] const Provenance* provenance_of(const ResourceState& state, PointerVar pointer);

// `pointer` gets a new value: every fact about the old one goes. Refused
// where a guarded resource of it is held, which would be moved to another
// value (MEM-014); the certificate drops it first.
[[nodiscard]] Checked<void> overwrite_pointer(ResourceState& state, PointerVar pointer);

// Whether the linear atoms are the same multisets (MEM-018).
[[nodiscard]] bool same_linear(const ResourceState& left, const ResourceState& right);
// Whether every persistent fact of `facts` is one of `state`'s.
[[nodiscard]] bool facts_within(const ResourceState& facts, const ResourceState& state);

void append(ResourceState& state, const ResourceState& added);

template <typename T> void erase_at(std::vector<T>& items, std::size_t index) {
    items.erase(items.begin() + static_cast<std::ptrdiff_t>(index));
}

// ---------------------------------------------------------------------------
// Summaries (check_summary.cpp).

// How a summary's variables are the caller's (MEM-019).
struct Mapping {
    std::vector<kernel::Term> logical;                        // summary variable i is the caller's term
    std::vector<std::pair<RegionVar, std::uint32_t>> regions; // the caller's region, and generation offset
    std::vector<PointerVar> pointers;
    std::optional<std::vector<Version>> versions; // the function's own where absent
};

// `state` with the mapping applied; refused where a generation or version
// cannot be represented.
[[nodiscard]] Checked<ResourceState> instantiate(const ResourceState& state, const Mapping& mapping);
[[nodiscard]] std::vector<kernel::Proposition> instantiate(std::span<const kernel::Proposition> facts,
                                                           const Mapping& mapping);

[[nodiscard]] Checked<void> summary_well_formed(const Summary& summary);

// The greatest version a summary names, plus one: what an instantiation's
// versions must cover.
[[nodiscard]] std::uint64_t versions_named(const Summary& summary);

// ---------------------------------------------------------------------------
// One function's facts, computed once (check_rules.cpp).

struct FunctionFacts {
    const Function* function = nullptr;
    // The function's variable table as `kernel::type_of` takes it: innermost
    // binder last, so variable 0 is the last entry.
    std::vector<kernel::Type> locals;
    // The logical parameters of either kind, which no operation may assign.
    std::uint32_t parameters = 0;
    // The regions an `Acquire` of automatic or temporary storage names.
    std::vector<bool> automatic;
    // The versions a `Write`, `Begin`, `End` or `Store` establishes, sorted.
    std::vector<Version> established;
    // The variable naming each version's contents, by version, and whether
    // each logical variable names one (MEM-062).
    std::vector<std::optional<LogicalVar>> contents;
    std::vector<bool> naming;
};

[[nodiscard]] Checked<FunctionFacts> facts_of(const Function& function);

// The contents of a version (check_contents.cpp, MEM-062). `name_contents`
// fills the two tables of `facts` from the function's and refuses a function
// whose contract or trusted boundary states contents a variable names.
[[nodiscard]] Checked<void> name_contents(const Function& function, FunctionFacts& facts);
[[nodiscard]] std::optional<LogicalVar> contents_of(const FunctionFacts& facts, Version version);
[[nodiscard]] bool names_contents(const FunctionFacts& facts, LogicalVar variable);
// Refused where `saved`, or a target other than an `Assign`'s, names a
// version's contents, or an `Assign`'s does while `state` holds that version.
[[nodiscard]] Checked<void> assigns_contents(const FunctionFacts& facts, const ResourceState& state, LogicalVar target,
                                             LogicalVar saved, bool assign);
// What a read of `leaves` leaves at `version` into `target` establishes:
// `target` is the contents, where a variable of its type names them.
[[nodiscard]] std::optional<kernel::Proposition> read_contents(const FunctionFacts& facts, LogicalVar target,
                                                               Version version, std::uint32_t leaves);

[[nodiscard]] Checked<kernel::Type> type_of(const kernel::Context& definitions, const FunctionFacts& facts,
                                            const kernel::Term& term);

[[nodiscard]] bool established(const FunctionFacts& facts, Version version);

// What a `Revise` of `chunk` to `version`, whose contents a variable names,
// owes (check_joins.cpp, MEM-062): that variable equal to the one naming the
// chunk's own contents. Refused where none names them, where the version is
// established or where `state` holds it.
[[nodiscard]] Checked<kernel::Proposition> revised_contents(const FunctionFacts& facts, const ResourceState& state,
                                                            const Chunk& chunk, Version version);

// Every summary of a certificate by identity: each function's contract,
// which must be `Checked`, and each import, which must not be. Refused where
// two share an identity (check_call.cpp).
struct SummaryIndex {
    std::vector<std::pair<Callee, const Summary*>> entries; // sorted by identity
};

[[nodiscard]] Checked<SummaryIndex> index_summaries(const Certificate& certificate);

// The summary a callee's identity names, or a refusal where none does.
[[nodiscard]] Checked<const Summary*> summary_of(const SummaryIndex& index, const Callee& callee);

// A node's rule (check_rules.cpp; calls, returns and unwinds in
// check_call.cpp).
[[nodiscard]] Checked<NodeDerivation> derive(const SummaryIndex& summaries, const kernel::Context& definitions,
                                             const FunctionFacts& facts, std::uint32_t index, const NodeProof& proof);

[[nodiscard]] Checked<NodeDerivation> derive_call(const SummaryIndex& summaries, const kernel::Context& definitions,
                                                  const FunctionFacts& facts, const Node& node, const NodeProof& proof);
[[nodiscard]] Checked<NodeDerivation> derive_exit(const kernel::Context& definitions, const FunctionFacts& facts,
                                                  const Node& node, const NodeProof& proof);

// Stored pointers and what they own (check_stored.cpp, MEM-070, MEM-071):
// the rules of `Store` and `ReadStored`, and the steps that close, weaken and
// give up a stored leaf, each refused where it does not apply.
[[nodiscard]] Checked<NodeDerivation> derive_stored(const FunctionFacts& facts, std::uint32_t index,
                                                    const NodeProof& proof);
[[nodiscard]] Checked<void> close_stored(ResourceState& state, const Close& step,
                                         std::vector<kernel::Proposition>& owed);
[[nodiscard]] Checked<void> weaken_stored(ResourceState& state, const Weaken& step);
[[nodiscard]] Checked<void> unhold_stored(const FunctionFacts& facts, ResourceState& state, const Unhold& step);
// Whether guarded resources hold an authority a stored leaf owned, which no
// step drops (MEM-071).
[[nodiscard]] bool holds_owned(const Guarded& guarded);
// The shape of what a closed stored leaf owns: whole elements, live, of a
// dynamic release form, a custom one naming its deallocator. A state's
// closed leaves and a `Close` step's ownership are held to it alike.
[[nodiscard]] bool ownership_well_formed(const Ownership& owns);

// Ghost steps and arrival (check_steps.cpp).
[[nodiscard]] Checked<EdgeDerivation> apply_steps(const FunctionFacts& facts, const NodeState& from,
                                                  std::span<const GhostStep> steps);

// A term the execution evaluates, refused where it mentions a ghost parameter
// of `contract` (check_erasure.cpp, MEM-020).
[[nodiscard]] Checked<void> runtime_term(const Summary& contract, const kernel::Term& term, std::string_view what);
[[nodiscard]] Checked<void> runtime_term(const Summary& contract, const kernel::Proposition& condition,
                                         std::string_view what);

} // namespace cppl::resource::detail
