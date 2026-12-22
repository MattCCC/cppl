#pragma once

#include "cppl/kernel/term.hpp"

// A defaulted `operator<=>` returns a `<compare>` category type, a use the
// include-cleaner does not see.
#include <compare> // IWYU pragma: keep
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::resource {

// The resource state of the memory safety profile (SPEC.md 32.7, MEM-008 to
// MEM-015; RFC 0031 4.2 to 4.4, MSP-006 to MSP-016).
//
// This is not a second storage model. It is the state the storage model of
// SPEC.md 12.10 already names -- places, regions, capabilities and versions
// (ARCHITECTURE.md 18, 24) -- written out so that a checker other than the one
// that produced it can check it (MSP-048):
//
//   - a *region* (VERIFIED-035) is one allocation: the storage of one complete
//     object or array, of any storage duration. Its identity is a variable of
//     the certificate, never an address, so storage at a reused address is
//     another region and inherits nothing (MSP-006, STORAGE-003).
//   - a *place* (VERIFIED-035, STORAGE-002) of that region is a run of its
//     *leaves*: the region's scalar subobjects, in layout order, one complete
//     element after another (MEM-009). A member, an element and a range of
//     elements are each a leaf interval, so the splitting and recombination of
//     subobjects and of ranges are one rule (MSP-015). Two places are disjoint
//     exactly where their intervals are, which the C++ object model, not their
//     names, decides: a union and a run of adjacent bit-fields are each one
//     leaf, and a base or `[[no_unique_address]]` member contributes its own
//     leaves, none if it has no scalar subobject (VERIFIED-039, MEM-007).
//   - a *capability* (VERIFIED-036) is a chunk: a leaf interval held with a
//     permission and an object state. `readable` is a chunk of any permission
//     whose objects are initialized; `writable` is one of full permission whose
//     objects are alive (MEM-010, MEM-011). Its origin is the rule that made
//     it, which the certificate records (VERIFIED-037).
//   - a *version* (12.8, TCB-MEM-002) is the logical version of a chunk's
//     contents, numbered as the obligations layer numbers it, so the checker
//     can hold every read to the version current on its path (TCB-MEM-003).
//
// Everything here is proof-only. Nothing has a runtime representation, and
// erasure removes all of it (MSP-033).

// ---------------------------------------------------------------------------
// Identities. Each is local to one function's certificate and typed, so a
// region can never be confused with a pointer or a version (AGENTS.md 36).

// A region: the storage of one allocation, of any storage duration (MEM-009).
struct RegionVar {
    std::uint32_t value = 0;

    friend auto operator<=>(const RegionVar&, const RegionVar&) = default;
};

// A pointer-valued variable of the modeled program. What it designates is a
// fact of the state (`Provenance`), never something read from its value.
struct PointerVar {
    std::uint32_t value = 0;

    friend auto operator<=>(const PointerVar&, const PointerVar&) = default;
};

// An integer-valued variable of the modeled program. Variable `i` is
// `kernel::Term::variable(VarIndex{i})` in every term and proposition the
// certificate states, of the type the function's table gives it (MEM-020).
struct LogicalVar {
    std::uint32_t value = 0;

    friend auto operator<=>(const LogicalVar&, const LogicalVar&) = default;
};

// The lifetime generation of the objects in a run of a region's storage,
// counted from the region's introduction (or, in a summary, from the
// generation the caller supplies). Ending an object's lifetime advances it,
// so a pointer formed before the end never designates what is built there
// after (MSP-006, MSP-018, MEM-011).
struct Generation {
    std::uint32_t value = 0;

    friend auto operator<=>(const Generation&, const Generation&) = default;
};

// The logical version of a chunk's contents (SPEC.md 12.8; TCB-MEM-002).
struct Version {
    std::uint32_t value = 0;

    friend auto operator<=>(const Version&, const Version&) = default;
};

// ---------------------------------------------------------------------------
// Permissions (MEM-010; MSP-012, MSP-015).
//
// A permission is a dyadic fraction `numerator / 2^exponent` in (0, 1]. The
// whole, 1, is exclusive access: read and write, and the right to end the
// objects' lifetimes. Anything less is shared read. Splitting halves a
// permission and recombination adds two back, so the permissions over one leaf
// across the whole program never exceed 1: a writer excludes every reader, and
// no reader can be turned into a writer while another share is outstanding.
//
// A fraction has one spelling: its numerator is odd unless the exponent is
// zero, so equality is equality of the two fields.
inline constexpr std::uint8_t kMaxFractionExponent = 62;

struct Fraction {
    std::uint64_t numerator = 1;
    std::uint8_t exponent = 0;

    [[nodiscard]] static constexpr Fraction whole() noexcept {
        return Fraction{};
    }

    [[nodiscard]] constexpr bool is_whole() const noexcept {
        return numerator == 1 && exponent == 0;
    }

    friend bool operator==(const Fraction&, const Fraction&) = default;
};

// Whether `fraction` is a permission in its one spelling: 0 < n <= 2^e,
// e <= kMaxFractionExponent, and n odd unless e is 0.
[[nodiscard]] bool is_canonical(Fraction fraction) noexcept;

// Half of `fraction`, or nothing where the exponent would exceed its bound: a
// split the checker cannot represent is refused, never rounded (MEM-021).
[[nodiscard]] std::optional<Fraction> half(Fraction fraction) noexcept;

// The sum of two permissions, or nothing where it exceeds 1 or either is not
// canonical. A sum over 1 is two claims to more than the whole of a leaf.
[[nodiscard]] std::optional<Fraction> sum(Fraction left, Fraction right) noexcept;

// ---------------------------------------------------------------------------
// Object state (MEM-011; MSP-007, MSP-017, STORAGE-003, STORAGE-004).
//
// Storage acquisition, lifetime start, initialization and lifetime end are
// separate events, so a chunk says which of them has happened to the objects
// in its interval. Ownership of storage implies none of the others (MSP-008).
enum class ObjectState : std::uint8_t {
    // Storage with no live object: just acquired, or after a lifetime ended.
    // Nothing may be read or written through it; an object may be begun in it.
    Absent,
    // Live objects whose values are indeterminate: default-initialized
    // scalars, or what an unknown write left. They may be written and ended,
    // never read.
    Indeterminate,
    // Live, initialized objects: they may be read, written and ended.
    Initialized,
};

// ---------------------------------------------------------------------------
// Storage and release (MEM-012; MSP-011, MSP-017, MSP-019).

// How a region's storage was obtained. It decides nothing by itself; it is
// reported, and it fixes which release forms can match (MEM-012).
enum class StorageKind : std::uint8_t {
    Automatic,   // a local or a parameter object of this function
    Temporary,   // a materialized temporary
    Static,      // namespace-scope or static local storage
    ThreadLocal, // thread-local storage
    Dynamic,     // an allocation function
    Caller,      // storage the function did not obtain: it reaches it through
                 // a parameter, and holds only what its entry state grants
};

// The one operation that may give a region's storage back. Release authority
// names it, and a release by any other form is refused, so `delete` of an
// array, `free` of `new`'d storage and `delete` of a local are each refused
// where they are attempted (MSP-019).
enum class ReleaseForm : std::uint8_t {
    ScopeEnd,       // the end of an automatic object's or a temporary's scope
    DeleteScalar,   // `delete p` of `new T`
    DeleteArray,    // `delete[] p` of `new T[n]`
    OperatorDelete, // `::operator delete(p)` of `::operator new(n)`
    Free,           // `std::free(p)` of `std::malloc` or `std::calloc`
    Custom,         // a named deallocation function, such as a deleter's
    // The authority to release by whichever form the storage was obtained
    // with, not known here: `owns(p)` in a summary, which does not fix the
    // form (RFC 0031 6.8). No release matches it, so whoever holds it can
    // only pass it on or drop it. A call matches a summary's token of this
    // form against the caller's token for the region, whatever its form, and
    // an outcome's token of this form gives the caller's form back (MEM-019).
    Unspecified,
};

// ---------------------------------------------------------------------------
// The atoms of a resource state.

// The interval [lo, hi) of a region's leaves at one generation. The bounds are
// terms of the mathematical integers `@Z` over the function's logical
// variables, so no bound wraps; that 0 <= lo <= hi <= the region's leaf count
// is part of validity (MEM-015), and every rule that moves a bound proves it
// (MEM-018).
struct Footprint {
    RegionVar region;
    Generation generation;
    kernel::Term lo;
    kernel::Term hi;

    friend bool operator==(const Footprint&, const Footprint&) = default;
};

// A chunk: permission over a footprint, with the state of its objects and the
// version of their contents. Chunks are linear: no rule copies one, and
// splitting one divides it (MEM-010, MEM-018).
struct Chunk {
    Footprint footprint;
    Fraction permission;
    ObjectState state = ObjectState::Absent;
    Version version;

    friend bool operator==(const Chunk&, const Chunk&) = default;
};

// The authority to release a region's storage, by its one form. Linear, held
// at most once per region, and not tied to a generation: storage outlives the
// objects built in it. It confers no access (MEM-012; MSP-008, MSP-011).
struct ReleaseToken {
    RegionVar region;
    ReleaseForm form = ReleaseForm::ScopeEnd;
    // The deallocation function's semantic identity (Clang USR) for
    // `ReleaseForm::Custom`, and empty for every other form.
    std::string deallocator;
    // An authority a stored pointer owned, opened by a read of it (MEM-071):
    // it is released, closed back into a stored pointer, handed over or given
    // back, and never dropped, so what an object owns is never leaked.
    bool owned = false;

    friend bool operator==(const ReleaseToken&, const ReleaseToken&) = default;
};

// What a pointer variable's value designates: an offset in a region's leaves,
// at the generation it was formed at, inside the array object
// [object_lo, object_hi] whose elements are `stride` leaves apart (a single
// object is an array of one). Pointer arithmetic is bounded by that object,
// one-past included, and moves by whole elements (MEM-013; MSP-007, STORAGE-005).
//
// A provenance fact is persistent: it describes the value, which no write to
// storage changes. It grants nothing: access is decided by the chunks held at
// its region and generation, so a fact about a pointer whose objects have
// ended is harmless and useless (TCB-CAP-004).
//
// Alias and borrow dependencies are provenance (MEM-013): two pointers alias
// where their facts name one region, generation and offset, and a pointer
// borrows from a source where its fact names the source's region and
// generation, so every event that ends that generation ends what the borrow
// may reach (MSP-014, MSP-021).
struct Provenance {
    PointerVar pointer;
    RegionVar region;
    Generation generation;
    kernel::Term offset;
    kernel::Term object_lo;
    kernel::Term object_hi;
    std::uint32_t stride = 1;

    friend bool operator==(const Provenance&, const Provenance&) = default;
};

// A region's leaf count, of `@Z`, and how its storage was obtained. Persistent:
// it outlives the region, and describes it, not access to it.
struct RegionExtent {
    RegionVar region;
    kernel::Term leaves;
    StorageKind storage = StorageKind::Automatic;

    friend bool operator==(const RegionExtent&, const RegionExtent&) = default;
};

// Resources held only where a pointer is not null (MEM-014): the capability
// a precondition states as `p == nullptr || C(p)` or `p != nullptr ==> C(p)`
// (VERIFIED-046, MSP-056), and what a non-throwing allocation returns. Only a
// test of `pointer` against the null pointer opens it, and only on the route
// where the pointer is not null; on the other route, and wherever the pointer
// is untested, it grants nothing. It cannot be split, copied or moved to
// another pointer.
struct Guarded {
    PointerVar pointer;
    // The pointer's provenance where it is not null. Its `pointer` is
    // `pointer`.
    Provenance provenance;
    std::vector<Chunk> chunks;
    std::vector<ReleaseToken> releases;
    std::vector<RegionExtent> extents;

    friend bool operator==(const Guarded&, const Guarded&) = default;
};

// How the pointer a stored leaf holds stands to the null pointer (MEM-070).
enum class Nullness : std::uint8_t { NotNull, Null, MaybeNull };

// What a stored pointer owns where it is not null (MEM-070): it designates the
// first leaf of a whole region of `leaves` leaves, elements `stride` apart,
// whose objects are live in at least `state`, and holds that region's leaves
// at permission 1 and its release authority by `form`. No variable names the
// region while the pointer is stored: it is whatever the stored value
// designates, and the read that opens it names it afresh (MEM-071).
struct Ownership {
    std::uint32_t leaves = 1;
    std::uint32_t stride = 1;
    ObjectState state = ObjectState::Initialized;
    ReleaseForm form = ReleaseForm::DeleteScalar;
    std::string deallocator;

    friend bool operator==(const Ownership&, const Ownership&) = default;
};

// A leaf that stores a pointer value (MEM-070, MEM-071): the chunk of that one
// leaf, held whole and initialized, which only the rules of this atom reach,
// so the value stays the one stored while the atom is held; and either the
// pointer variable whose value it is (`opened`), or, closed, how that value
// stands to null and what it owns where it is not null (`owns`, present
// exactly when closed). Linear, and dropped by no step: what it owns is
// released, handed over or given back, never lost.
struct Stored {
    Chunk holder;
    std::optional<PointerVar> opened;
    Nullness nullness = Nullness::Null;
    std::optional<Ownership> owns;

    friend bool operator==(const Stored&, const Stored&) = default;
};

// The resource state R at a program point (MEM-015).
//
// `chunks`, `releases`, `guarded` and `stored` are linear: a rule consumes
// and produces them exactly, and two states are equal when they hold the same
// atoms as multisets. `provenance`, `extents` and `null` are persistent facts
// about values and regions, which a successor may forget and no rule may
// invent.
struct ResourceState {
    std::vector<Chunk> chunks;
    std::vector<ReleaseToken> releases;
    std::vector<Guarded> guarded;
    std::vector<Provenance> provenance;
    std::vector<RegionExtent> extents;
    // Pointer variables whose value is the null pointer.
    std::vector<PointerVar> null;
    // Leaves that store a pointer (MEM-070).
    std::vector<Stored> stored = {};

    friend bool operator==(const ResourceState&, const ResourceState&) = default;
};

// Whether two states hold the same atoms, each list compared as a multiset.
// This is the equality a certificate's states are checked by (MEM-018).
[[nodiscard]] bool same_atoms(const ResourceState& left, const ResourceState& right);

[[nodiscard]] std::string describe(ObjectState state);
[[nodiscard]] std::string describe(StorageKind storage);
[[nodiscard]] std::string describe(ReleaseForm form);
[[nodiscard]] std::string describe(Fraction fraction);
[[nodiscard]] std::string describe(Nullness nullness);

} // namespace cppl::resource
