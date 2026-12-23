#pragma once

#include "cppl/artifact/interface.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/ids.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace cppl::obligations {

// A contract another translation unit proved, as this unit knows it: which
// verification interface recorded it, the identity of that record, and what
// the other unit's proof rests on (SPEC.md TUBOUND-003, TUBOUND-006). The proposition
// is never taken from here: it is the one this unit stated from its own
// declaration, which is used only because the record states the same one.
struct ImportedContract {
    std::string origin; // the interface file
    source::Digest entry;
    std::vector<artifact::Premise> premises;
    std::vector<artifact::Model> models;
    std::vector<artifact::UnsafeBlock> unsafe;
    std::vector<artifact::Dependency> depends;
    std::vector<artifact::RuntimeCheck> runtime = {};
};

// A validation expression of a verified body, `validate<R>(e)` (SPEC.md
// RUNTIMECHECK-011): an explicit runtime test of a value against R's predicate.
// What the path supposes from its outcome is RUNTIME-CHECKED at this site, and
// every claim about the body rests on it (RUNTIMECHECK-014).
struct ValidationSite {
    std::string refinement; // the refinement tested, as declared
    std::string predicate;  // what its predicate states, for the report
    source::SourceLocation location;
    std::size_t offset = 0; // physical probe offset, independent of #line
};

// One precondition of the callee, instantiated at a call: the obligation that
// proves it where the call is made, and the same goal stated over earlier
// call results rather than the calls themselves.
struct CallPrecondition {
    std::size_t obligation = 0;
    kernel::Proposition reasoning_goal;
};

struct CallVerification {
    vir::FunctionId callee;
    std::string callee_name;
    std::vector<kernel::Term> arguments;
    kernel::Term value;
    kernel::Type result;
    // Scope: caller parameters, earlier call results, this call's result.
    kernel::Proposition postcondition;
    std::vector<CallPrecondition> preconditions; // in the callee's source order
    std::size_t conditions = 0;
};

// A local the body gives a conditional, `unsigned low = a < b ? a : b;`, where
// a condition decides it: the selection the local denotes there, and what the
// function returns with the local left open, under one more binder than its
// parameters. The local may be read anywhere in that value, or nowhere.
struct DecidedLocal {
    kernel::Term selection;
    kernel::Term returned;
};

struct PathCondition {
    kernel::Proposition actual;
    kernel::Proposition abstract;
    std::size_t calls = 0;
    // Set on the first path beneath the condition, which takes it and every
    // later one true. A branch of the return tree decides no local.
    std::optional<DecidedLocal> local = std::nullopt;
};

struct ReturnPath {
    std::vector<PathCondition> conditions;
    std::vector<CallVerification> calls;
    kernel::Term returned_value;
    std::size_t obligation = 0;
    kernel::Proposition reasoning_goal;
};

// One obligation of a partial-correctness contract, with the contracts whose
// postconditions it supposes. Those must be established before it is used.
struct VerificationCondition {
    std::size_t obligation = 0;
    std::vector<std::size_t> callees; // indices into Program::contracts
};

// A trusted library summary: what one modeled standard-library operation is
// assumed to do, stated over the abstract value its model keeps (SPEC.md
// STDMODEL-013, RFC 0020 §6). It is supposed at a call exactly as a verified
// callee's postcondition is, after its preconditions are owed, and is never
// verified: nothing about libc++ or libstdc++ is checked. Every claim resting
// on a function that uses one names the model in its trust closure
// (TRUST.md 28.1).
struct LibrarySummary {
    std::string symbol; // the identity the bridge gave the call
    std::string name;   // as the call is written, for diagnostics
    source::LibraryCall library;
    std::vector<kernel::Type> parameters;
    kernel::Type result;
    // Each over the parameters, in the callee's order.
    std::vector<kernel::Proposition> preconditions;
    // Over the parameters -- post-state values in the positions the call
    // writes -- then the result. Absent when the operation states nothing.
    std::optional<kernel::Proposition> postcondition;
};

// An application of a characterized function in a contract clause (SPEC.md
// SPECEXPR-006), which the clause states by a binder of its own.
struct Application {
    std::size_t callee = 0; // index into Program::contracts
    kernel::Type result;
    // Over the clause's binders and then every application's binder, the
    // first application's outermost.
    std::vector<kernel::Term> arguments;
};

// The characterized applications a contract clause makes. A clause that makes
// some is stated `forall r1 .. rk. H1 -> ... -> Hp -> S`: a binder for each
// application, then `premises` facts of them -- what each function's contract
// states of its value where its preconditions hold, and that applications at
// equal arguments are equal -- before what the clause states of them. With
// none, the clause is stated as written.
struct Applications {
    std::vector<Application> applied;
    std::size_t premises = 0;
};

struct MemoryDependency {
    std::string name;
    source::Digest identity;
    source::SourceLocation location;
    std::string request;
    bool direct = true;
};

struct ContractVerification {
    std::string name;
    // The function's resolved identity, Clang's USR, which separates overloads,
    // qualifiers and template specializations (SPEC.md TUBOUND-004).
    std::string symbol;
    // The statement as the kernel describes it, for diagnostics only.
    std::string description;
    // Set when the contract is another unit's, established here by a validated
    // verification interface rather than by any obligation of this unit. Such a
    // contract is partial in construction, has no conditions, and is never a
    // claim of this unit (SPEC.md TUBOUND-003, TUBOUND-006).
    std::optional<ImportedContract> imported;
    std::vector<kernel::Type> parameters;
    // Each is supposed in turn, P1 -> ... -> Pn -> Q, which is their
    // conjunction without a conjunction connective.
    std::vector<kernel::Proposition> preconditions;
    // Where each of `preconditions` was written, by position, for diagnostics
    // only: each `expects` clause is owed by a caller as its own obligation
    // (SPEC.md CONTRACT-024). Invalid where none was, as for a membership.
    std::vector<source::SourceLocation> precondition_locations;
    // Scope: function parameters followed by its specification-only result,
    // the parameters denoting the values the call leaves them with. When
    // `entry_values`, the parameters' entry values come first, outermost, and
    // `old(...)` reads them (SPEC.md 11.4); otherwise nothing reads one.
    // What a caller supposes after the call: the stated postcondition, the
    // refined result's membership, and the declared validity of each refined
    // place the function receives by reference.
    kernel::Proposition postcondition;
    // Same scope. What each normal return is charged: the stated postcondition
    // and the refined result's membership. The validity of a place received by
    // reference is not charged again at a return: every version the place takes
    // is charged where it is established, and the lowering charges a return
    // with the refinement of any version that was not (SPEC.md REFINE-060 to
    // REFINE-062, CLASS-010).
    kernel::Proposition owed_at_return;
    // The characterized applications each precondition makes, by its position
    // among `preconditions`, and those `postcondition` and `owed_at_return`
    // make, which are the stated postcondition's (SPEC.md SPECEXPR-006).
    std::vector<Applications> precondition_applications;
    Applications postcondition_applications;
    kernel::Type result;
    kernel::Term returned_value;
    kernel::Term named_value;
    kernel::Proposition theorem;
    std::vector<ReturnPath> paths;
    std::size_t obligation = 0;

    // The conditions a partial body (see `partial`) is proven by.
    std::vector<VerificationCondition> conditions;

    // Where the body passes through an unsafe block, in source order. The
    // contract is proven with each block's effects modeled as unknown writes,
    // so it holds only if the block's own code is sound: it rests on it, and so
    // does every contract that calls this one (SPEC.md 26, TRUST.md
    // TCB-REPORT-005). A body with an unsafe block is always partial.
    std::vector<source::SourceLocation> unsafe_regions;
    std::vector<MemoryDependency> memory_uses = {};

    // Loops a path of the body enters that state no measure, each once. Where
    // one stands, the body's termination is not established.
    std::vector<source::SourceLocation> unmeasured_loops;

    // The other contracts it calls that are not total, as indices into
    // `Program::contracts`, each once in the order its calls are met. With
    // `unmeasured_loops` and `unsafe_regions` this is why a contract is not
    // total: `settle_totality` sets it from the fixed point that decides
    // `total`, so what a diagnostic names is what the report counts (SPEC.md
    // CORRECT-003, CORRECT-005).
    std::vector<std::size_t> partial_callees;

    // The recursion group the function belongs to, this contract included, as
    // indices into `Program::contracts`: functions that call each other,
    // directly or through one another. Empty when the function does not
    // recurse. A condition may suppose a member's contract before it is
    // established, as the induction hypothesis the group's measure descents
    // justify, so the members are established together or not at all (SPEC.md
    // TERMINATION-007).
    std::vector<std::size_t> recursion;

    // The standard-library models the function's contract and body rest on,
    // each once (RFC 0020 §10). What they state is trusted, so the claim is
    // reported as resting on them, and so is every claim calling this one.
    std::vector<source::RepresentationKind> library_models;

    // Every validation expression this body evaluates, each once, in the order
    // its paths were walked (SPEC.md RUNTIMECHECK-011). A refinement crossing
    // proven from path facts is established statically and is not listed: only
    // an explicit validation is a runtime validation site (RUNTIMECHECK-010).
    std::vector<ValidationSite> validations;

    vir::FunctionId function;

    // The fields below are byte-aligned, and stand together so the record
    // carries little padding.

    // Whether `postcondition` and `owed_at_return` are stated over the entry
    // values as well: set where the postcondition writes `old(...)` and the
    // function receives storage by reference, so that an entry value may differ
    // from the value the call leaves. Instantiate either only through
    // `contracts::postcondition_at` or `contracts::owed_at_return`, which supply
    // the entry values exactly when this is set.
    bool entry_values = false;

    // Whether the function's contract or body states anything of a floating
    // value, so that the claim holds only in the default floating-point
    // environment, which no unit establishes (SPEC.md FLOAT-004).
    bool floating = false;

    // A body that is not one total core term: it contains a loop, or calls a
    // function whose contract is itself partial. Its contract states partial
    // correctness and holds when every condition in `conditions` is proven and
    // every contract they suppose is established (SPEC.md 23, 24). Such a
    // function is never admitted as a core definition, so no theorem about its
    // value exists, and the fields that describe one (`returned_value`,
    // `theorem`) are unused.
    bool partial = false;

    // Whether the contract is a total-correctness claim (SPEC.md CORRECT-003):
    // every loop its paths enter has a measure whose descent is an obligation,
    // it passes through no unsafe block, and every contract it calls is total,
    // its recursion group's own included, whose calls descend a measure. When
    // false, it states partial correctness: what holds if the function returns.
    bool total = false;

    // A pure virtual function with no body in this unit (SPEC.md CLASS-016).
    // Its contract is a statement, never a claim: a call through it is
    // verified from it because each override the call may run is checked
    // against it, and the call relies on each of those contracts. Its
    // conditions are only those checking it against the functions it
    // overrides in turn, and with none it is established as stated.
    bool abstract = false;

    // Whether a path of the body returns normally. Cleared only for a partial
    // body none of whose paths does -- each throws or is proven not to occur --
    // so its postcondition is owed on no path (SPEC.md CLASS-002, 33) and the
    // contract holds vacuously, which the trust report says. A path that
    // returns counts even where what it supposes cannot hold: that it cannot
    // be reached is not proven.
    bool returns = true;

    source::Digest identity; // content identity of the conditions, for callers

    // The canonical identity of what the contract states, the same in every
    // unit that states it: parameter and result types, passing modes,
    // preconditions, postcondition, memory capabilities, measures and every
    // pure definition they reach, transitively, by content rather than by name
    // or by the number this unit gave a definition. Two declarations of one
    // function in one unit are compared by it (SPEC.md TU-003): within a unit a
    // measure is what recursive calls descend by. Absent when it could not be
    // computed; such a contract is neither recorded in an interface nor matched
    // against one.
    std::optional<source::Digest> statement;

    // The same identity with each measure replaced by the one fact a caller in
    // another unit relies on, that the declaration asks the function to
    // terminate: recursion never crosses units (SPEC.md TUBOUND-008), so which
    // measure proved termination is the proof's own affair there. This is what
    // an interface records and a consumer compares (SPEC.md TUBOUND-004).
    std::optional<source::Digest> interface_statement;
};

// The explanation of a call's obligation to establish the callee's `index`-th
// precondition: the clause it owes, where that was written (SPEC.md
// CONTRACT-024). Nothing where none was.
inline std::vector<std::string> precondition_written(const ContractVerification& callee, std::size_t index) {
    if (index >= callee.precondition_locations.size() || !callee.precondition_locations[index].is_valid()) {
        return {};
    }
    return {"the precondition owed here is the clause written at " +
            source::describe(callee.precondition_locations[index])};
}

} // namespace cppl::obligations
