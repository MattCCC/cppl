#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace cppl::resource {

// The canonical modeled program of one function: the operations a resource
// certificate is checked against (SPEC.md MEM-016, MEM-017; RFC 0031 MSP-048).
//
// The checker does not take a producer's list of obligations. It takes this
// program, derives each operation's obligations from the rule the operation's
// kind selects, and requires the certificate to cover every node and every
// edge. That the program is the source's -- that every potentially evaluated
// operation, implicit calls, destructors and exceptional cleanup included, is a
// node, and every way control can leave a node is an edge -- is source-to-model
// correspondence, trusted and classified (TRUST.md 15; RFC 0031 MSP-052).
//
// The program is a control-flow graph. Node 0 is the entry. Each node holds
// one operation and the edges control may leave it by. Every operation that
// can throw has an `Exceptional` edge; a node whose operation can throw and
// has none is refused (MEM-019, MSP-020). Lane C1's exceptional-branch node
// is a node of this graph with one `Normal` and one `Exceptional` edge: the
// exceptional continuation's cleanup -- each live local's destructor as a
// `Call`, its `End`, its storage's `Release` -- are nodes on that path, and
// the path leaves the function by `Unwind`.

// ---------------------------------------------------------------------------
// Edges.

enum class EdgeKind : std::uint8_t {
    Normal,      // the operation completed
    Exceptional, // the operation exited by an exception
    True,        // a `Branch` whose condition holds
    False,       // a `Branch` whose condition does not
    NotNull,     // a `TestNull` whose pointer is not null
    Null,        // a `TestNull` whose pointer is null
};

struct Edge {
    EdgeKind kind = EdgeKind::Normal;
    std::uint32_t target = 0; // a node index

    friend bool operator==(const Edge&, const Edge&) = default;
};

// ---------------------------------------------------------------------------
// Summaries (MEM-019; MSP-022, MSP-023, MSP-046).
//
// What a call needs and leaves, stated over the callee's own parameters: its
// logical parameters are variables 0 to n-1 of its terms, its pointer
// parameters are pointer variables 0 to m-1, and its regions are region
// variables 0 to k-1. A call instantiates every one of them, and the
// certificate states the instantiation, which the checker applies and checks.
//
// Generations in a summary are counted from the generation its caller
// supplies for each region, so `Generation{0}` is "the generation the caller
// holds" and `Generation{1}` "one lifetime later".
struct Outcome {
    ResourceState state;
    std::vector<kernel::Proposition> facts; // over the parameters and, for the normal outcome, the result

    friend bool operator==(const Outcome&, const Outcome&) = default;
};

enum class SummaryOrigin : std::uint8_t {
    // A function of this certificate document: its own certificate is checked
    // against this summary in the same run.
    Checked,
    // A summary of another unit, checked there and bound to its
    // implementation by the library evidence binding of RFC 0032 CLI-030. The
    // verdict is modular until link validation discharges it (MSP-043).
    Imported,
    // A manually stated model, such as a library model not established
    // against its implementation. A trusted assumption: the verdict that
    // relies on it is conditional and names it (MSP-053 b).
    Asserted,
};

struct Summary {
    std::string symbol;         // the callee's semantic identity (Clang USR)
    std::string implementation; // its implementation identity: the digest its interface binds
    SummaryOrigin origin = SummaryOrigin::Checked;
    // The logical parameters a call's `logical` arguments bind, in order:
    // variables 0 to n-1.
    std::vector<kernel::Type> logical_parameters;
    // Logical parameters no C++ argument carries, which the summary's states
    // need: a pointer parameter's offset and array bounds, a count. They are
    // variables n and up, and a call's instantiation binds them to terms of
    // the caller's (certificate.hpp, `Instantiation::logical`).
    std::vector<kernel::Type> ghost_parameters;
    std::uint32_t pointer_parameters = 0;
    std::uint32_t regions = 0;
    // The types of the logical results of a normal return, in order: result
    // i is logical variable `p + i` of `normal`, where p counts both kinds of
    // logical parameter. The return value is one; a ghost result the model
    // needs is another.
    std::vector<kernel::Type> logical_results;
    // The pointer results of a normal return: result i is pointer variable
    // `pointer_parameters + i` of `normal`, such as a returned iterator and a
    // container's new element pointer.
    std::uint32_t pointer_results = 0;
    // Regions variables `regions` and up in `normal` or `exceptional` that
    // the call creates: a callee's allocation handed back.
    std::uint32_t fresh_regions = 0;

    ResourceState pre;
    std::vector<kernel::Proposition> preconditions; // over the parameters
    // Places whose objects must be alive at the call, without being handed
    // over: `alive(p)` (RFC 0031 MSP-045). Each must be exactly the footprint
    // of a chunk the caller holds whose objects are not absent. Nothing is
    // consumed, and the callee is granted nothing by it.
    std::vector<Footprint> live;
    Outcome normal;
    // Absent where the callee cannot exit by an exception, which its own
    // certificate must establish: `noexcept` alone is not evidence of it
    // (MSP-055). Present where it can, and then a call to it must have an
    // `Exceptional` edge. A call's `Exceptional` edge to a callee without one
    // carries the fact `false`, and must be shown infeasible.
    std::optional<Outcome> exceptional;

    friend bool operator==(const Summary&, const Summary&) = default;
};

// ---------------------------------------------------------------------------
// Operations (MEM-017). Each names the rule that checks it; the rule is chosen
// by the operation's kind, never by the certificate.

// `target := value`. Every mention of `target` in the state and the context
// is renamed to `saved`, a variable mentioned nowhere, which keeps the old
// value; then `target == value[saved/target]` is a fact.
struct Assign {
    LogicalVar target;
    kernel::Term value;
    LogicalVar saved;

    friend bool operator==(const Assign&, const Assign&) = default;
};

// A two-way branch on a proposition over logical variables: edges `True` and
// `False`, the condition, or its negation, a fact on each.
struct Branch {
    kernel::Proposition condition;

    friend bool operator==(const Branch&, const Branch&) = default;
};

// A test of a pointer against the null pointer: edges `NotNull` and `Null`.
// It opens the `Guarded` resources of `pointer` on the `NotNull` edge only
// (MEM-014).
struct TestNull {
    PointerVar pointer;

    friend bool operator==(const TestNull&, const TestNull&) = default;
};

// Storage acquisition (MSP-017, MSP-019): a fresh region of `leaves` leaves,
// all `Absent`, whole permission at generation 0, its extent, its release
// authority by `form`, and `result` designating its first leaf. A throwing
// allocation has an `Exceptional` edge, on which nothing is acquired; a
// non-throwing one returns a pointer that may be null, and holds all of it
// under a `Guarded` of `result`.
struct Acquire {
    PointerVar result;
    RegionVar region; // fresh: mentioned nowhere in the state
    StorageKind storage = StorageKind::Automatic;
    ReleaseForm form = ReleaseForm::ScopeEnd;
    std::string deallocator; // for ReleaseForm::Custom
    kernel::Term leaves;     // of @Z
    std::uint32_t stride = 1;
    bool may_return_null = false;

    friend bool operator==(const Acquire&, const Acquire&) = default;
};

// Begin the lifetime of objects in `leaves` leaves of `Absent` storage at
// `storage`, held whole: they become `Indeterminate` (default
// initialization of scalars) or `Initialized` (the initialization writes
// every leaf). `result` designates the new objects, at the storage's current
// generation, as an array of `leaves / stride` elements (MSP-017).
struct Begin {
    PointerVar result;
    PointerVar storage;
    std::uint32_t leaves = 1;
    std::uint32_t stride = 1;
    ObjectState established = ObjectState::Initialized;
    Version version;

    friend bool operator==(const Begin&, const Begin&) = default;
};

// Read `leaves` leaves at `pointer`: a chunk at its region and generation
// covering them, of any permission, `Initialized`, at `version` (MSP-007,
// VERIFIED-038). The value read is `target`, renamed as `Assign` renames.
// A read of a pointer from memory is `ReadPointer`.
struct Read {
    LogicalVar target;
    LogicalVar saved;
    PointerVar pointer;
    std::uint32_t leaves = 1;
    Version version;

    friend bool operator==(const Read&, const Read&) = default;
};

// A pointer read from memory. Its value's provenance is not tracked through
// storage, so `target` has none and cannot be dereferenced until a rule gives
// it one; the read itself is checked as `Read` is.
struct ReadPointer {
    PointerVar target;
    PointerVar pointer;
    Version version;

    friend bool operator==(const ReadPointer&, const ReadPointer&) = default;
};

// Write `leaves` leaves at `pointer`: a chunk at its region and generation
// covering them, whole permission, objects alive. A chunk of exactly those
// leaves becomes `Initialized`; a larger `Initialized` one stays so. Its
// contents get the fresh `version` (VERIFIED-038, TCB-MEM-002).
struct Write {
    PointerVar pointer;
    std::uint32_t leaves = 1;
    Version version;

    friend bool operator==(const Write&, const Write&) = default;
};

// End the lifetime of the objects in `leaves` leaves at `pointer`: a chunk of
// exactly those leaves, whole permission, objects alive. It becomes `Absent`
// at the next generation, so every pointer formed before designates nothing
// there (MSP-018). A destructor's own effects are a `Call` before it.
struct End {
    PointerVar pointer;
    std::uint32_t leaves = 1;
    Version version;

    friend bool operator==(const End&, const End&) = default;
};

// Release a region's storage (MSP-011, MSP-019): its release authority by
// `form`, `pointer` at offset 0, and one chunk of all its leaves, whole
// permission, every object ended. All of them are consumed; nothing of the
// region remains in the state, and no rule can make it again.
struct Release {
    PointerVar pointer;
    ReleaseForm form = ReleaseForm::ScopeEnd;
    std::string deallocator; // for ReleaseForm::Custom

    friend bool operator==(const Release&, const Release&) = default;
};

// `std::launder(pointer)`, and the C++ rules under which a pointer designates a
// replacing object without one ([basic.life]): `result` designates the live
// objects of `leaves` leaves at `pointer`'s offset, at the generation of the
// chunk that holds them, which must be alive (MSP-018).
struct Launder {
    PointerVar result;
    PointerVar pointer;
    std::uint32_t leaves = 1;
    std::uint32_t stride = 1;

    friend bool operator==(const Launder&, const Launder&) = default;
};

// `result = pointer + index`, in elements of `pointer`'s stride: within the
// array object, one-past included, and at a generation some held chunk still
// has (MSP-007, MSP-015).
struct Offset {
    PointerVar result;
    PointerVar pointer;
    kernel::Term index; // of @Z

    friend bool operator==(const Offset&, const Offset&) = default;
};

// `result = &pointer->member`, or a subobject of an element: `leaf_offset`
// leaves into the object `pointer` designates, an object of `leaves` leaves
// whose elements are `stride` leaves apart (one for a scalar member).
struct Member {
    PointerVar result;
    PointerVar pointer;
    std::uint32_t leaf_offset = 0;
    std::uint32_t leaves = 1;
    std::uint32_t stride = 1;

    friend bool operator==(const Member&, const Member&) = default;
};

// `result = source`: the same provenance, or the same nullness.
struct Copy {
    PointerVar result;
    PointerVar source;

    friend bool operator==(const Copy&, const Copy&) = default;
};

// `result = nullptr`.
struct Null {
    PointerVar result;

    friend bool operator==(const Null&, const Null&) = default;
};

// A call of `callee`, an index into `Function::callees`. `logical` and
// `pointers` are the actual arguments, in parameter order; the results are
// `logical_results` and `pointer_results`, one for each of the summary's.
// Each logical result renames its earlier mentions to its `saved` variable as
// `Assign` does, on every edge. Its instantiation, and what it leaves for the
// caller's frame, are the certificate's to state and the checker's to check
// (MEM-019).
struct Call {
    std::uint32_t callee = 0;
    std::vector<kernel::Term> logical;
    std::vector<PointerVar> pointers;
    std::vector<LogicalVar> logical_results;
    std::vector<LogicalVar> saved; // one for each logical result
    std::vector<PointerVar> pointer_results;

    friend bool operator==(const Call&, const Call&) = default;
};

// Resources admitted by an explicit trusted boundary: a `trusted law` that
// states a capability (VERIFIED-044, TCB-CAP-008), or an unsafe block's
// residual assumption (MSP-026, MSP-054). Never evidence: a verdict that
// rests on one is conditional and names it, and the strict policy refuses it
// (MEM-022). Before an `Assume` that follows unchecked execution, the
// producer must have dropped every resource that execution could reach.
struct Assume {
    ResourceState granted;
    std::string boundary; // the law's or the block's name, for the report

    friend bool operator==(const Assume&, const Assume&) = default;
};

// The function returns normally; what it holds must be its summary's normal
// outcome, with `logical_results` and `pointer_results` as the results. No
// chunk, authority or guarded resource of storage this function acquired as
// `Automatic` or `Temporary` may remain: the abstract machine releases it.
struct Return {
    std::vector<kernel::Term> logical_results;
    std::vector<PointerVar> pointer_results;

    friend bool operator==(const Return&, const Return&) = default;
};

// The function exits by an exception; what it holds must be its summary's
// exceptional outcome. Where the summary has none, the node owes `false`: it
// must be unreachable.
struct Unwind {
    friend bool operator==(const Unwind&, const Unwind&) = default;
};

// Execution ends without leaving the function: `std::terminate`, `abort`, an
// escaping exception from a `noexcept` function. It owes nothing.
struct Terminate {
    friend bool operator==(const Terminate&, const Terminate&) = default;
};

// A proposition over logical variables that must hold where control reaches
// the node (MEM-017): the rule owes it, met by the context or by evidence
// (MEM-020), and the context of the one `Normal` edge holds it after. Nothing
// of the state changes and nothing runs. An execution in which it is false
// there is outside the executions the program describes, so only a proof of
// it lets the node pass: the lowering states with it what C++ requires of an
// operation for its behavior to be defined (MEM-063).
struct Require {
    kernel::Proposition proposition;

    friend bool operator==(const Require&, const Require&) = default;
};

// Store the value of pointer variable `source` in leaf `leaf` of the element
// `pointer` designates (MEM-070): a chunk of exactly that leaf, held whole with
// its object live, becomes the holder of a `Stored` atom open with `source`,
// initialized at the fresh `version`. Nothing else of the state changes, and
// `source` keeps its value and its facts.
struct Store {
    PointerVar pointer;
    std::uint32_t leaf = 0;
    PointerVar source;
    Version version;

    friend bool operator==(const Store&, const Store&) = default;
};

// Read the pointer stored in leaf `leaf` of the element `pointer` designates
// into `target` (MEM-071), through the `Stored` atom whose holder is that leaf,
// which the node proof names by its position among the state's stored atoms.
// Open with a pointer variable, `target` gets that variable's facts. Closed and
// null, `target` is null. Closed and owning, the read opens what it owns as the
// fresh `region`, its leaves at the fresh `version`, and the atom is open with
// `target` after it: where the stored value is not null, `target` designates
// the region's first leaf and holds it, its authority and its extent; where it
// may be null, they are guarded by `target` (MEM-014).
struct ReadStored {
    PointerVar target;
    PointerVar pointer;
    std::uint32_t leaf = 0;
    RegionVar region;
    Version version;

    friend bool operator==(const ReadStored&, const ReadStored&) = default;
};

using Operation = std::variant<Assign, Branch, TestNull, Acquire, Begin, Read, ReadPointer, Write, End, Release,
                               Launder, Offset, Member, Copy, Null, Call, Assume, Return, Unwind, Terminate, Require,
                               Store, ReadStored>;

// formal/rocq/Resource.v states one constructor of `operation` per alternative,
// and tests/architecture/formal_model.sh holds the two counts equal.
static_assert(std::variant_size_v<Operation> == 23);

struct Node {
    Operation operation;
    std::vector<Edge> edges;

    friend bool operator==(const Node&, const Node&) = default;
};

// A callee a function calls, by identity. The summary the call is checked
// against is the certificate's, under the same identity (MEM-019).
struct Callee {
    std::string symbol;
    std::string implementation;

    friend bool operator==(const Callee&, const Callee&) = default;
};

// A version whose contents a logical variable names (MEM-062): an
// initialized chunk at `version` holds the value of `value` at every leaf it
// covers. A `Write` or an initializing `Begin` at `version` stores that value,
// of one leaf exactly, so the lowering assigns it the value written first; a
// `Read` at `version` yields it. `value` is no parameter and is assigned only
// by `Assign`, and only while no chunk holds `version`. A join version is one
// of these only as a `Revise` to it names it, owing that `value` is what the
// revised chunk's own named version holds (MEM-061). No version a call
// instantiates and none a contract or a trusted boundary states is one of
// these: their contents stay unknown.
struct Contents {
    Version version;
    LogicalVar value;

    friend bool operator==(const Contents&, const Contents&) = default;
};

// One function's canonical modeled program.
//
// Its own summary is its contract: the entry state is `contract.pre` and the
// entry context `contract.preconditions`, with the summary's parameters the
// function's first variables of each sort, and every `Return` and `Unwind`
// must leave its outcomes.
struct Function {
    Summary contract;
    // The type of every logical variable, parameters first. Every term is of
    // these; a variable outside the table is refused.
    std::vector<kernel::Type> logical;
    std::uint32_t pointers = 0; // pointer variables, parameters first
    std::uint32_t regions = 0;  // region variables, the contract's first
    std::uint32_t versions = 0; // versions are below this
    std::vector<Callee> callees;
    std::vector<Node> nodes;
    // The versions whose contents a variable names, each once (MEM-062).
    std::vector<Contents> contents;

    friend bool operator==(const Function&, const Function&) = default;
};

} // namespace cppl::resource
