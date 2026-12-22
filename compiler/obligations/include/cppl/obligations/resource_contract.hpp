#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace cppl::obligations {

// The resource contract of a function in the memory safety profile, and its
// lowering into the summary the resource calculus checks calls against
// (SPEC.md 32.8, MEM-024 to MEM-033; MEM-019; RFC 0031 MSP-045, MSP-046,
// MSP-056).
//
// This is a producer. Nothing here is evidence: the summary is what a contract
// states, and only the resource certificate checker decides whether a body
// meets it and whether a call meets it (MEM-021, MSP-048). Lowering never adds
// a resource a clause does not state, and a call's instantiation is computed
// from what the caller already holds, never from what the callee needs
// (MSP-009).

// A pointer a resource clause names: one of the function's pointer parameters,
// by its position among them, or the pointer it returns (`result`).
struct ResourcePointer {
    bool result = false;
    std::uint32_t parameter = 0;

    friend bool operator==(const ResourcePointer&, const ResourcePointer&) = default;
};

enum class ResourceClauseKind : std::uint8_t {
    Readable,
    Writable,
    Owns,
    Alive,
    Aliases,
    Disjoint,
    Borrows,
};

// One resource clause or observation, a top-level conjunct of a contract
// clause (MEM-028).
struct ResourceClause {
    ResourceClauseKind kind = ResourceClauseKind::Readable;
    // One pointer, or two for `aliases`, `disjoint` and `borrows` (whose first
    // is `result`).
    std::vector<ResourcePointer> pointers;
    // Element counts, of `@Z` over the function's logical parameters: one for
    // a sized `readable` or `writable`, two for `disjoint`, none otherwise.
    std::vector<kernel::Term> extents;
    // `p == nullptr || C(p)` or `p != nullptr ==> C(p)` (MEM-031).
    bool guarded = false;
    source::SourceLocation location;
};

struct ResourceContract {
    std::string symbol;         // the function's semantic identity (Clang USR)
    std::string implementation; // its implementation identity
    // The function's logical parameters, the C++ arguments a call binds:
    // logical variables 0 to n-1.
    std::vector<kernel::Type> logical_parameters;
    // The leaves of one element of each pointer parameter's pointee type, in
    // the layout order of the selected implementation (MEM-009).
    std::vector<std::uint32_t> pointer_strides;
    // The leaves of one element of the returned pointer's pointee, where the
    // function returns a pointer.
    std::optional<std::uint32_t> result_stride;
    // The type of the value it returns, where that value is logical.
    std::optional<kernel::Type> logical_result;
    std::vector<ResourceClause> preconditions;
    std::vector<ResourceClause> postconditions;
    // The contract's ordinary logical conjuncts, already lowered, over the
    // logical parameters, variables 0 to n-1, and, in a guarantee, the logical
    // result, variable n. The summary numbers the result after its ghost
    // parameters, and lowering restates the guarantees so (MEM-019).
    std::vector<kernel::Proposition> predicates;
    std::vector<kernel::Proposition> guarantees;
    // What an exceptional exit leaves, which `ensures` never states (MEM-032):
    // carried as it is, and absent where the function's own certificate must
    // establish that it cannot exit by an exception (MEM-019).
    std::optional<resource::Outcome> exceptional;
};

// Why a contract or a call cannot be lowered: the rule it fails, what was not
// established, where.
struct ResourceRefusal {
    std::string rule;
    std::string message;
    source::SourceLocation location;
};

// The summary a contract states (MEM-030, MEM-032).
//
// Every pointer parameter a clause names has its provenance among the
// precondition's persistent facts: its region, generation 0 (the one the
// caller holds), and its offset and array bounds as ghost parameters the
// call binds. A precondition's `aliases` and `disjoint` put their two pointers
// in one region, a postcondition's `borrows` puts the returned pointer in its
// source's, and a returned pointer nothing ties to a parameter designates a
// region the call creates. Whatever the calculus has no form for is refused
// by name, never approximated.
[[nodiscard]] std::expected<resource::Summary, ResourceRefusal> lower_resource_contract(
    const ResourceContract& contract);

// The instantiation of a callee's summary at a call, computed from what the
// caller holds (MEM-019, MEM-032): each summary region and generation is the
// one the caller's provenance of the argument names, each ghost parameter the
// caller's own term, each version of a required chunk the version of the
// caller's chunk of exactly that footprint. Where the caller holds no such
// fact or chunk the call is refused, naming what is missing: a requirement is
// never met by itself (MSP-009).
//
// `arguments` are the caller's pointer variables, one per summary pointer
// parameter; `logical` the call's logical arguments. Region variables from
// `next_region` and versions from `next_version` on are mentioned nowhere in
// the caller's state: the call's fresh regions and the versions only an
// outcome holds are numbered from them, and so is a region only a guarded
// requirement names, where the argument is null and binds nothing.
struct CallSite {
    std::vector<resource::PointerVar> arguments;
    std::vector<kernel::Term> logical;
    std::uint32_t next_region = 0;
    std::uint32_t next_version = 0;
    source::SourceLocation location;
};

[[nodiscard]] std::expected<resource::Instantiation, ResourceRefusal> instantiate_call(
    const resource::Summary& callee, const resource::ResourceState& caller, const CallSite& call);

// The term `term` of a summary with its variables replaced: variable i by
// `values[i]`. A variable past `values` is refused.
[[nodiscard]] std::optional<kernel::Term> substitute(const kernel::Term& term, std::span<const kernel::Term> values);

// The term `term` of a summary as the checker instantiates it at a call:
// variable i replaced by `values[i]`, one past `values` left as it is, and
// nothing folded (MEM-019). A caller's chunk the call hands over is spelled so.
[[nodiscard]] kernel::Term instantiate_term(const kernel::Term& term, std::span<const kernel::Term> values);

} // namespace cppl::obligations
