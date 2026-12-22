#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource {

// A resource certificate: the evidence that every operation of a modeled
// program is memory-defined and leaves a valid state on every edge (SPEC.md
// MEM-016 to MEM-022; RFC 0031 5, MSP-035, MSP-048).
//
// It is the producer's proposal and nothing more. The checker takes the
// program, chooses each node's rule by the node's operation, derives the
// obligations the rule owes, replays every step the certificate states, and
// requires the certificate to cover every node and edge of the program, no
// fewer and no more. A logical fact a rule owes is met by the context, or by
// an obligation of the proof evidence of the same compilation, which the
// kernel checks under its own rules (MEM-020; TRUST.md 32.3).

// ---------------------------------------------------------------------------
// The judgment (MEM-016).
//
// At node n the judgment is  Gamma_n ; R_n |- op_n : { e -> (Gamma_e ; R_e) }
// for each edge e of n. `NodeState` is the left-hand side; each `EdgeProof`
// takes the state the rule leaves on its edge to the state the edge's target
// starts from.

struct NodeState {
    // Gamma: propositions over the function's logical variables that hold
    // whenever control is here. Entry's is the contract's preconditions; every
    // other's is justified edge by edge from its predecessors (MEM-020).
    std::vector<kernel::Proposition> context;
    // R.
    ResourceState resources;

    friend bool operator==(const NodeState&, const NodeState&) = default;
};

// How one proposition a rule owes is met (MEM-020).
struct FromContext {
    std::uint32_t index = 0; // the context member, which must be that proposition exactly

    friend bool operator==(const FromContext&, const FromContext&) = default;
};

// An obligation of the proof evidence document the certificate binds, by its
// position. Its checked proposition (`artifact::checked_proposition`) must be
// the closure the checker builds: every logical variable of the function
// quantified, the context's members assumed in order, the owed proposition
// concluded (MEM-020). The kernel's verdict on it is the evidence's.
struct FromEvidence {
    std::uint32_t obligation = 0;

    friend bool operator==(const FromEvidence&, const FromEvidence&) = default;
};

using Discharge = std::variant<FromContext, FromEvidence>;

// ---------------------------------------------------------------------------
// Ghost steps (MEM-018). Each refers to atoms by their position in the state
// as it stands before the step: a consumed atom is removed where it stood,
// and what a step produces is appended, in the order given here. None creates
// authority; none has a runtime effect.

// [lo, hi) becomes [lo, at) then [at, hi), each with the whole chunk's
// permission, state and version. Owes lo <= at and at <= hi.
struct SplitRange {
    std::uint32_t chunk = 0;
    kernel::Term at;
};

// [lo, m) and [m, hi) of one region and generation, with one permission and
// one state, become [lo, hi). The two `m` must be one term. Their versions
// must agree; otherwise the joined contents get `version`, fresh.
struct JoinRange {
    std::uint32_t first = 0;
    std::uint32_t second = 0;
    Version version;
};

// A chunk becomes two, each with half its permission.
struct SplitPermission {
    std::uint32_t chunk = 0;
};

// Two chunks of one footprint, state and version become one with the sum of
// their permissions, which must not exceed the whole.
struct JoinPermission {
    std::uint32_t first = 0;
    std::uint32_t second = 0;
};

// An `Initialized` chunk becomes `Indeterminate`: the right to read is given
// up, nothing else. An `Indeterminate` chunk becomes `Initialized` where its
// range is empty, which the step owes as `hi <= lo`: no leaf, no object to
// read (MEM-061).
struct Forget {
    std::uint32_t chunk = 0;
};

// An atom is given up for good. A dropped chunk or release authority is a
// leak, never an error; it can never be recovered (MSP-011, MSP-046).
struct DropChunk {
    std::uint32_t chunk = 0;
};

struct DropRelease {
    std::uint32_t token = 0;
};

struct DropGuarded {
    std::uint32_t guarded = 0;
};

// A chunk's contents get another version name: where paths that wrote
// different versions meet, each renames its version to one join version, as
// a phi does. Nothing else of the chunk changes. `version` must be below
// `Function::versions` and the version of no `Write`, `Begin` or `End` of the
// function, so a read never picks up as its own a version a write made
// elsewhere. Facts tied to the old version are the context's to drop. Where
// a variable names `version`'s contents (MEM-061, MEM-062), the chunk's own
// version must be named by a variable of its type, no other chunk may hold
// `version`, and the step owes that the two variables are equal.
struct Revise {
    std::uint32_t chunk = 0;
    Version version;
};

// A stored leaf open with pointer variable `p` is closed (MEM-071): where `p`
// is null, as a null pointer that owns `owns` vacuously; where `p` designates
// the first leaf of a whole region, as `owns` states its shape, the region's
// chunk `chunk` of all its leaves, held whole and live in at least `owns`'s
// state, and its authority `token` by `owns`'s form are consumed, the region
// is then held by nothing else, and every fact of it is forgotten, so a
// pointer formed into it designates nothing the state knows of.
struct Close {
    std::uint32_t stored = 0;
    std::optional<std::uint32_t> chunk;
    std::optional<std::uint32_t> token;
    Ownership owns;
};

// A closed stored pointer known null or known not null is held as maybe null.
struct Weaken {
    std::uint32_t stored = 0;
};

// A stored leaf that owns nothing -- open, or closed with a null pointer --
// gives back its holder chunk; one that may own something is never given up,
// nor one whose holder's version names contents (MEM-062).
struct Unhold {
    std::uint32_t stored = 0;
};

using GhostStep = std::variant<SplitRange, JoinRange, SplitPermission, JoinPermission, Forget, DropChunk, DropRelease,
                               DropGuarded, Revise, Close, Weaken, Unhold>;

// formal/rocq/Resource.v states one constructor of `ghost` per alternative, and
// tests/architecture/formal_model.sh holds the two counts equal.
static_assert(std::variant_size_v<GhostStep> == 12);

// ---------------------------------------------------------------------------
// Proofs of nodes and edges.

// A call's instantiation of its callee's summary (MEM-019): summary region i
// is the caller's `regions[i]`, its generation 0 the caller's
// `generations[i]`, and its fresh region j the caller's `fresh[j]`, which
// must be mentioned nowhere in the caller's state. Summary version v is the
// caller's `versions[v]`; one that only an outcome holds must be held by no
// chunk of the caller's state. The summary's ghost parameter i is the
// caller's term `logical[i]`, of its type.
//
// A `Return` or `Unwind` instantiates its own function's contract: its
// regions, generations, versions and ghost parameters are the function's own,
// so those four are empty, and `fresh` names the regions it hands back.
struct Instantiation {
    std::vector<RegionVar> regions;
    std::vector<Generation> generations;
    std::vector<RegionVar> fresh;
    std::vector<Version> versions;
    std::vector<kernel::Term> logical;

    friend bool operator==(const Instantiation&, const Instantiation&) = default;
};

struct NodeProof {
    NodeState input;
    // The propositions the node's rule owes, in the order the rule owes them
    // (MEM-017), each met once.
    std::vector<Discharge> discharges;
    // The chunk the rule takes, by its position in `input.resources.chunks`:
    // present for `Begin`, `Read`, `ReadPointer`, `Write`, `End`, `Release`,
    // `Launder`, `Offset`, `Member` and `Store`, and for no other operation
    // but `ReadStored`, for which it is the stored atom whose holder it
    // reads, by its position in `input.resources.stored` (MEM-071).
    std::optional<std::uint32_t> chunk;
    // For a `Call`, a `Return` and an `Unwind`, and for no other operation.
    std::optional<Instantiation> instantiation;
};

// The proof of one edge of the program, from the state its node's rule leaves
// on it to the state its target starts from.
struct EdgeProof {
    std::uint32_t node = 0;
    std::uint32_t edge = 0; // its position in the node's edges
    // An edge control cannot take: its context, with the edge's own fact,
    // proves false. Then nothing else is checked of it.
    bool infeasible = false;
    std::vector<GhostStep> steps;
    // In order: the propositions the steps owe; then each member of the
    // target's context not in the edge's own (MEM-020); or, for an
    // infeasible edge, the single proposition `false`.
    std::vector<Discharge> discharges;
};

// One function: its program and the proof of every node and every edge. The
// edge proofs are in program order, node by node and each node's edges in
// order, one for each.
struct FunctionCertificate {
    Function program;
    std::vector<NodeProof> nodes;
    std::vector<EdgeProof> edges;
};

// ---------------------------------------------------------------------------
// The document (MEM-021).

// What a certificate was made for. A checker refuses a certificate whose
// calculus, kernel or core is not its own; the configuration and the evidence
// digest bind it to one compilation's semantics and one evidence document
// (MSP-048: implementation identity and semantic configuration).
struct Binding {
    std::string calculus; // kResourceCalculusVersion
    std::string kernel;   // kernel::kKernelVersion of the evidence's kernel
    std::string core;     // kernel::kFormalCoreVersion
    // The semantic configuration the program was modeled under: the C++
    // standard, the target, the selected profile, in the compiler's words.
    std::string configuration;
    // SHA-256, in lowercase hex, of the proof evidence document's text whose
    // obligations `FromEvidence` names.
    std::string evidence;

    friend bool operator==(const Binding&, const Binding&) = default;
};

struct Certificate {
    Binding binding;
    // Summaries of callees whose certificates are not in this document, each
    // `Imported` or `Asserted`. A callee whose certificate is here is checked
    // against its own contract and has no entry.
    std::vector<Summary> imports;
    std::vector<FunctionCertificate> functions;
};

// Bounds on what a checker accepts. Exceeding one refuses the certificate
// (MEM-021): exhaustion is never acceptance (MSP-048).
inline constexpr std::size_t kMaxFunctions = std::size_t{1} << 14U;
inline constexpr std::size_t kMaxNodes = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxAtoms = std::size_t{1} << 12U;
inline constexpr std::size_t kMaxSteps = std::size_t{1} << 12U;
inline constexpr std::size_t kMaxVariables = std::size_t{1} << 14U;

// ---------------------------------------------------------------------------
// Verdicts (MEM-022; MSP-038).

enum class Assurance : std::uint8_t {
    // Every node and edge of every function is checked, every proposition
    // owed is proven by the kernel from nothing, and nothing rests on a
    // trusted boundary, an asserted summary or an imported one.
    Checked,
    // Checked, but resting on what is named: imported summaries awaiting
    // link validation, asserted models, trusted boundaries, or evidence the
    // kernel accepted relative to trusted premises.
    Conditional,
    // Something is missing, malformed, stale, contradictory or unsupported.
    Rejected,
};

struct Assumption {
    enum class Kind : std::uint8_t { ImportedSummary, AssertedSummary, TrustedBoundary, RelativeEvidence };
    Kind kind = Kind::ImportedSummary;
    std::string name;     // the summary's symbol, the boundary's or the premise's name
    std::string function; // the function of the certificate that relies on it

    friend bool operator==(const Assumption&, const Assumption&) = default;
};

// What a rejection says of an access's cause, for diagnostics alone: no
// verdict depends on it (MSP-003). Where a node's rule refused a read, a
// write, an offset, a member, a launder, an end or a release through a
// pointer whose objects an `End` ended, or whose storage a `Release` gave
// back, and exactly one node with that operation on that region and
// generation reaches the refused one, that node.
struct Lapse {
    enum class Event : std::uint8_t { End, Release };
    std::uint32_t function = 0; // the function's position in the certificate
    std::uint32_t node = 0;     // the access refused
    Event event = Event::End;
    std::uint32_t by = 0; // the node whose `End` or `Release` it was

    friend bool operator==(const Lapse&, const Lapse&) = default;
};

struct Verdict {
    Verdict() = default;
    Verdict(Assurance decided, std::vector<Assumption> resting, std::string reason)
        : assurance(decided),
          assumptions(std::move(resting)),
          refusal(std::move(reason)) {}

    Assurance assurance = Assurance::Rejected;
    std::vector<Assumption> assumptions;
    // For a rejection: the rule (a SPEC.md identifier), the function and node
    // or edge, and what was not established.
    std::string refusal;
    // For a rejection of an access, where it is determinable: the event that
    // ended what the access needed. Diagnostic only.
    std::optional<Lapse> lapse;
};

} // namespace cppl::resource
