#pragma once

#include "cppl/resource/models/configuration.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace cppl::resource::models {

// The standard-library models of the memory safety profile (SPEC.md STDOBL-044
// to STDOBL-053; RFC 0031 section 4.6, MSP-028, MSP-053).
//
// A model is a statement of what the C++ standard specifies an operation does
// to memory: what it requires, which lifetimes it begins or ends, what storage
// it acquires, keeps, replaces or passes on, which iterators, pointers and
// references into that storage it leaves valid, and what holds if it exits by
// an exception. It is stated from the standard, for the standards it names,
// and bound to the library releases `configuration.hpp` names. Nothing here
// is established against a library's implementation, so every summary built
// from a statement is an asserted one (MSP-053 b, `SummaryOrigin::Asserted`):
// a trusted assumption a verdict resting on it names, never a checked fact.
//
// This table is the one place the models say what an operation does; TRUST.md
// lists it. An operation or a specialization it has no statement for is
// refused by name, never given the statement of a similar one.

// The facilities stated, each by its identity in namespace `std` after alias
// expansion and substitution, inline namespaces transparent (STDOBL-045).
enum class Family : std::uint8_t {
    UniquePtr, // `unique_ptr<T, default_delete<T>>` of one object, and `make_unique<T>`
    Vector,    // `vector<T, allocator<T>>`
    String,    // `basic_string<char, char_traits<char>, allocator<char>>`
    Span,      // `span<T, dynamic_extent>`, declared from C++20
    Array,     // `array<T, N>`
    Iterator,  // `iterator` and `const_iterator` of a vector, string, span or array
};

// What the template arguments of a use are, as Clang resolves them. The
// models are stated for scalar elements and the standard's default policies
// only (STDOBL-046); every other specialization is refused, naming what it is.
struct Specialization {
    Family family = Family::Vector;
    // The element type (the pointee of a unique_ptr) is a scalar type other
    // than `bool` for a vector: an arithmetic, enumeration or pointer type, one
    // leaf (SPEC.md MEM-009), with no constructor, destructor or assignment of
    // its own to call back.
    bool scalar_element = false;
    bool boolean_vector = false;  // `vector<bool>`, which holds no `bool` objects
    bool default_policy = true;   // `allocator<T>`, `default_delete<T>`, `char_traits<char>`
    bool array_object = false;    // `unique_ptr<T[]>`
    bool dynamic_extent = true;   // a span's extent is `dynamic_extent`
    bool character_string = true; // a string's character type is `char`

    friend bool operator==(const Specialization&, const Specialization&) = default;
};

enum class Operation : std::uint8_t {
    // Construction, assignment and destruction.
    DefaultConstruct, // `T x;`, `T x{}`: empty, or a null unique_ptr
    CountConstruct,   // `vector(n)`, `string(n, c)`: n value-initialized (or given) elements
    ListConstruct,    // `vector{e...}`, `string("...")`, `array{e...}`
    CopyConstruct,
    MoveConstruct,
    CopyAssign,
    MoveAssign,
    NullAssign, // `u = nullptr`
    Destroy,
    MakeUnique,    // `make_unique<T>(args...)`
    FromContainer, // `span(c)`: a view of a vector's, string's or array's elements
    FromPointer,   // `span(p, n)`
    // Observation.
    Size,
    Empty,
    Data,
    Begin,
    End,
    Subscript, // `c[i]`, `it[n]`
    At,
    Front,
    Back,
    Get,
    Dereference, // `*u`, `*it`
    Arrow,       // `u->`, `it->`
    Test,        // `explicit operator bool`
    First,       // `s.first(n)`
    Last,        // `s.last(n)`
    Subspan,     // `s.subspan(offset, n)`
    // Mutation.
    PushBack,
    PopBack,
    Clear,
    Reserve,
    Resize,
    Insert, // `insert(pos, x)`
    Erase,  // `erase(pos)`, `erase(first, last)`
    Swap,
    Append,  // `s.append(t)`, `s += t`, `s += c`
    Fill,    // `a.fill(x)`
    Reset,   // `u.reset()`, `u.reset(nullptr)`
    ResetTo, // `u.reset(p)`
    Release,
    // Iterator movement and comparison.
    Increment, // `++it`, `it++`
    Decrement, // `--it`, `it--`
    Advance,   // `it + n`, `it - n`, `it += n`, `it -= n`
    Distance,  // `it - other`
    Compare,   // `==`, `!=`, `<`, `<=`, `>`, `>=`, `<=>`
};

// What an operation does to the storage an object owns or views: a
// container's elements, or a unique_ptr's owned object (STDOBL-047).
enum class Effect : std::uint8_t {
    // No lifetime ends and the storage is kept: every iterator, pointer and
    // reference into it stays valid.
    Keeps,
    // The storage may be reallocated or replaced, or every element's lifetime
    // ends: every iterator, pointer and reference into it is invalid,
    // past-the-end included.
    Replaces,
    // The last element's lifetime ends: iterators, pointers and references to
    // it, and past-the-end, are invalid; every other stays valid.
    EndsLast,
    // The lifetimes of the elements from the position on end: iterators,
    // pointers and references to them, and past-the-end, are invalid; every
    // one before the position stays valid.
    EndsFrom,
    // The storage passes to the other object of the operation, unchanged:
    // every iterator, pointer and reference into it stays valid and now
    // designates an element of, or the object owned by, that other object.
    // Past-the-end is invalid.
    Transfers,
    // Every element's or the owned object's lifetime ends and its storage is
    // released.
    Destroys,
    // Ownership of the owned object passes to the caller, by the pointer the
    // operation returns: nothing ends.
    Relinquishes,
    // New storage, with new objects in it, owned by the object.
    Acquires,
    // The object views storage another object owns, and owns nothing.
    Views,
};

// What an operation requires beyond the access it makes, as the standard
// states it: violating it is undefined behavior, so it is owed before the
// operation where the operation is made (STDOBL-048).
enum class Precondition : std::uint8_t {
    None,
    IndexInBounds,    // `i < size()`
    NotEmpty,         // `!empty()`
    Engaged,          // `get() != nullptr`
    Dereferenceable,  // the iterator is in [begin, end) of a live range
    InRange,          // the iterator it yields is in [begin, end] of the same range
    SameRange,        // both iterators are of one live range
    Position,         // `pos` is a valid iterator of the container: [begin, end] for insert, [begin, end) for erase
    PrefixInBounds,   // `n <= size()`
    SubrangeInBounds, // `offset <= size() && n <= size() - offset`
    ValidRange,       // [p, p + n) is a valid range of live objects
    OwnedOrNull,      // `p` is null or owns one object `new T` created that nothing else owns
};

// What holds where an operation exits by an exception. Whether it can is
// read from its declaration, as Clang resolves it, never from this table
// (STDOBL-049): a declaration that is not non-throwing has an exceptional
// outcome, which is this one.
enum class OnException : std::uint8_t {
    // The standard specifies that it has no effect: the state before is
    // the state after, every iterator, pointer and reference still valid.
    Unchanged,
    // The standard specifies only that the object is valid: its storage is
    // taken as replaced, as `Effect::Replaces` takes it.
    Replaced,
    // The standard specifies that it throws nothing. A declaration that still
    // lets an exception out is taken as `Replaced`, conservatively.
    NotThrowing,
};

struct Statement {
    Family family = Family::Vector;
    Operation operation = Operation::Size;
    // The operation as the standard names it: `std::vector::clear`.
    std::string_view name;
    // The first standard the operation is declared in, and the last one this
    // statement holds for, where a later standard specifies otherwise.
    Standard since = Standard::Cxx17;
    std::optional<Standard> until;
    // What it does to the storage of the object operated on, and of the other
    // object it is given (copied from, moved from, swapped with, appended).
    Effect object = Effect::Keeps;
    Effect operand = Effect::Keeps;
    Precondition precondition = Precondition::None;
    OnException on_exception = OnException::NotThrowing;
    // The SPEC.md rule the statement is made under.
    std::string_view rule;
    // The standard's wording it restates, by its stable name.
    std::string_view source;
};

// Every statement, in a fixed order: what TRUST.md lists and the tests read.
[[nodiscard]] std::span<const Statement> statements();

// The statement for `operation` on `specialization` under `configuration`.
// Refused, naming what is not stated: a specialization outside STDOBL-046, an
// operation the family has no statement for, and an operation the selected
// standard does not declare (`std::span` in C++17).
[[nodiscard]] std::expected<Statement, std::string> find_statement(const Configuration& configuration,
                                                                   const Specialization& specialization,
                                                                   Operation operation);

// A model's implementation identity (SPEC.md MEM-019; `Summary::implementation`):
// the statement, the catalog's version and the configuration, so that a
// summary asserted under one configuration is never taken for another's.
[[nodiscard]] std::string implementation_identity(const Statement& statement, const Configuration& configuration);

// The version of this table. A change to what any statement says changes it,
// and with it every implementation identity.
inline constexpr std::string_view kCatalogVersion = "cppl-library-models-0.1.0";

[[nodiscard]] std::string describe(Family family);
[[nodiscard]] std::string describe(Operation operation);
[[nodiscard]] std::string describe(Effect effect);
[[nodiscard]] std::string describe(Precondition precondition);

} // namespace cppl::resource::models
