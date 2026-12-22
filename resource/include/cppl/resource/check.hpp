#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace cppl::resource {

// The independent resource certificate checker (SPEC.md MEM-016 to MEM-022;
// RFC 0031 MSP-048, MSP-055).
//
// It decides a certificate from the certificate, the proof evidence it binds
// and a reviewed catalog of library models, and nothing else: it links the
// logical kernel and this library, never the compiler that produced the
// certificate. Each node is checked by the rule its operation selects; each
// edge by the steps the certificate states; coverage of every node and edge by
// the program's own shape. A proposition a rule owes is met by the context, or
// by an obligation of the evidence whose goal is its closure (`closure`) and
// which the kernel accepted. Anything missing, malformed, stale, contradictory
// or past a bound is refused, naming the rule and the place (MEM-021).
//
// The rules are `derive_node` and `derive_edge`, which a producer calls too,
// so a certificate is built against the rules it is checked by. A producer
// gains nothing from them that the checker trusts: `check` derives every
// obligation again and decides every discharge itself.

// One obligation of the proof evidence document, as `cppl-recheck` found it.
struct EvidenceEntry {
    enum class Status : std::uint8_t {
        Proven,         // the kernel accepted its proof, resting on no premise
        ProvenRelative, // the kernel accepted it relative to the premises named
        Unproven,       // an explicit assumption, or refused: never a discharge
    };

    kernel::Proposition goal;
    Status status = Status::Unproven;
    std::vector<std::string> premises; // the trusted premises' names
};

struct Evidence {
    // SHA-256 of the evidence document's text, in lowercase hex: what the
    // certificate's binding must name.
    std::string digest;
    // The definitions the evidence's kernel admitted, which the terms of the
    // certificate may call. A term calling one is typed against them.
    const kernel::Context* context = nullptr;
    std::vector<EvidenceEntry> obligations;
};

// Bounds on one check beyond the certificate's own (certificate.hpp): the
// total of atoms compared, terms walked and closure binders built. Exhaustion
// refuses the certificate (MEM-021).
inline constexpr std::uint64_t kMaxWork = std::uint64_t{1} << 32U;

[[nodiscard]] Verdict check(const Certificate& certificate, const Evidence& evidence,
                            std::span<const Summary> catalog = {});

// ---------------------------------------------------------------------------
// The rules, for the checker and for producers.

// `forall x_{n-1}. ... forall x_0. c_0 -> (c_1 -> ... -> owed)`: the
// proposition an evidence obligation must state to meet `owed` under
// `context`, over every logical variable of `function`, typed by its table.
// Variable n-1 is bound outermost, so variable i is `Var{i}` in the body.
[[nodiscard]] kernel::Proposition closure(const Function& function, std::span<const kernel::Proposition> context,
                                          const kernel::Proposition& owed);

// What a node's rule owes, in order, and the state it leaves on each of the
// node's edges, in the node's edge order. `assumptions` names what the node
// rests on: an imported or asserted summary, or a trusted boundary.
struct NodeDerivation {
    std::vector<kernel::Proposition> owed;
    std::vector<NodeState> edges;
    std::vector<Assumption> assumptions;
};

// Node `node` of function `function` of `certificate`, with `proof`'s input,
// chunk and instantiation; its discharges are not looked at. Terms are typed
// against `definitions`, the evidence's. A refusal names the rule and what
// was not established.
[[nodiscard]] std::expected<NodeDerivation, std::string> derive_node(const Certificate& certificate,
                                                                     const kernel::Context& definitions,
                                                                     std::size_t function, std::uint32_t node,
                                                                     const NodeProof& proof);

// What `steps` owe, in order, from `from`, and the state they leave, with
// `from`'s context.
struct EdgeDerivation {
    std::vector<kernel::Proposition> owed;
    NodeState state;
};

[[nodiscard]] std::expected<EdgeDerivation, std::string> derive_edge(const Function& function, const NodeState& from,
                                                                     std::span<const GhostStep> steps);

// What arriving at `target` with `arrived` owes: each member of `target`'s
// context `arrived`'s does not hold, in `target`'s order; or a refusal where
// their linear atoms differ or `target` holds a fact `arrived` does not.
[[nodiscard]] std::expected<std::vector<kernel::Proposition>, std::string> arrive(const NodeState& arrived,
                                                                                  const NodeState& target);

// Diagnostics alone (`Lapse`): where node `node` of `function`, from `input`,
// accesses through a pointer whose region and generation `input` holds no
// live chunk of, the one node among `proofs` -- the node proofs known so far,
// by position, one for each node at most -- whose `End` ended that
// generation, or whose `Release` released the region, and which can reach
// `node`. `check` reports it with a rejection, and a producer may with its
// refusal; nothing is accepted or refused by it. The `function` of the result
// is 0, for the caller to set.
[[nodiscard]] std::optional<Lapse> lapse(const Function& function, std::span<const NodeProof> proofs,
                                         std::uint32_t node, const NodeState& input);

} // namespace cppl::resource
