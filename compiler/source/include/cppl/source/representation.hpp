#pragma once

#include "cppl/source/location.hpp"

#include <cstdint>
#include <string>
#include <string_view>

namespace cppl::source {
// Classification of canonical Clang declarations, never source type spellings.
enum class RepresentationKind : std::uint8_t {
    None,
    ScopedEnum,
    Pointer,
    Record,
    Array,
    Pair,
    Tuple,
    StdArray,
    Variant,
    Optional,
    Expected,
    // The standard sequences verified code may use through their modeled
    // operations (SPEC.md STDMODEL-010, RFC 0020). Each is an abstract value
    // whose one observation is its length; its elements are storage, never
    // part of that value.
    Vector,
    String,
    Span,
    // Not a representation: the model of `std::clamp` over one integer type,
    // whose value a library summary states (SPEC.md STDOBL-043). It names
    // what a claim resting on that summary rests on.
    Clamp,
    // The models of `std::min`, `std::max` and `std::midpoint` over one integer
    // type, likewise functions whose value a library summary states.
    Min,
    Max,
    Midpoint,
    // The models of what `std::isnan`, `std::isinf` and `std::isfinite` say of
    // one floating value, and of `std::abs` and `std::fabs` of one number.
    IsNan,
    IsInf,
    IsFinite,
    Magnitude
};

// Whether a representation is one of the modeled standard sequences whose
// abstract value is its length (RFC 0020 §2). `std::array` is not: it keeps
// its product model, one component per element.
constexpr bool is_sequence(RepresentationKind kind) {
    return kind == RepresentationKind::Vector || kind == RepresentationKind::String || kind == RepresentationKind::Span;
}

// Whether a representation is one of the case-analysis types whose abstract
// value is a state observation and one payload per state (SPEC.md Annex
// J.3-J.5): projection 0 is the state, each later projection a payload.
constexpr bool is_sum(RepresentationKind kind) {
    return kind == RepresentationKind::Optional || kind == RepresentationKind::Variant ||
           kind == RepresentationKind::Expected;
}

// Whether a representation is one of the library's products of components of
// any types, `std::pair` or `std::tuple` (SPEC.md Annex J.6).
constexpr bool is_product(RepresentationKind kind) {
    return kind == RepresentationKind::Pair || kind == RepresentationKind::Tuple;
}

// Whether the components of a representation are members, reached by name or
// position, rather than the elements of an array.
constexpr bool has_fields(RepresentationKind kind) {
    return kind == RepresentationKind::Record || is_product(kind);
}

// Whether a model is of a library function of scalar values alone, which reads
// and writes no storage: what it returns is all its summary states.
constexpr bool is_value_function(RepresentationKind kind) {
    return kind == RepresentationKind::Clamp || kind == RepresentationKind::Min || kind == RepresentationKind::Max ||
           kind == RepresentationKind::Midpoint || kind == RepresentationKind::IsNan ||
           kind == RepresentationKind::IsInf || kind == RepresentationKind::IsFinite ||
           kind == RepresentationKind::Magnitude;
}

// An operation of a modeled standard sequence that changes or constructs its
// abstract value, stated by a trusted library summary rather than verified
// (SPEC.md STDMODEL-013, RFC 0020 §6). Observations -- the length, emptiness
// and element access -- are terms and places, not calls, and have no entry.
enum class LibraryOperation : std::uint8_t {
    Construct,  // a sequence of a stated length: default, list, count, literal
    Copy,       // a copy of another sequence
    Move,       // a sequence taking another's storage, which is then unknown
    ViewOf,     // a span of a sequence's whole storage
    DataOf,     // a sequence's data pointer, handed to a callee's capability
    PushBack,   // one more element
    PopBack,    // one fewer, of a non-empty sequence
    Clear,      // none
    Reserve,    // the same length, the storage possibly replaced
    Append,     // another string's characters after its own
    Assign,     // a copy of another sequence's value in place of its own
    MoveAssign, // another sequence's storage in place of its own
    // The case-analysis types (SPEC.md STDMODEL-003 to STDMODEL-005), each at
    // the payload projection `LibraryCall::projection` names.
    Get,     // the payload of one state, owing that state
    Emplace, // a value holding one payload, in that payload's state
    Reset,   // an optional holding nothing
    // `std::clamp(v, lo, hi)` over one integer type, owing `!(hi < lo)`.
    Clamp,
    Min,      // the least of several values of one integer type
    Max,      // the greatest of them
    Midpoint, // half the sum of two, rounded towards the first
    // Of a std::optional, a std::variant or a std::expected, each reading it
    // without changing it, but for a write of the payload it holds.
    ValueOr,    // a payload where it is held, or else the value given
    HoldsValue, // whether a payload is held and equals the value given
    SameValue,  // whether two hold the same payload and it is equal, or hold none
    Store,      // the value holding another payload in the state it is in
    // Of one floating value: whether it is a NaN, an infinity, or finite.
    IsNan,
    IsInf,
    IsFinite,
    Magnitude, // a number without its sign, owing that the type holds it
};

constexpr std::string_view describe(LibraryOperation operation) {
    switch (operation) {
        case LibraryOperation::Construct:
            return "construct";
        case LibraryOperation::Copy:
            return "copy";
        case LibraryOperation::Move:
            return "move";
        case LibraryOperation::ViewOf:
            return "span";
        case LibraryOperation::DataOf:
            return "data";
        case LibraryOperation::PushBack:
            return "push_back";
        case LibraryOperation::PopBack:
            return "pop_back";
        case LibraryOperation::Clear:
            return "clear";
        case LibraryOperation::Reserve:
            return "reserve";
        case LibraryOperation::Append:
            return "append";
        case LibraryOperation::Assign:
            return "operator=";
        case LibraryOperation::MoveAssign:
            return "operator=(&&)";
        case LibraryOperation::Get:
            return "get";
        case LibraryOperation::Emplace:
            return "emplace";
        case LibraryOperation::Reset:
            return "reset";
        case LibraryOperation::Clamp:
            return "clamp";
        case LibraryOperation::Min:
            return "min";
        case LibraryOperation::Max:
            return "max";
        case LibraryOperation::Midpoint:
            return "midpoint";
        case LibraryOperation::ValueOr:
            return "value_or";
        case LibraryOperation::HoldsValue:
            return "holds";
        case LibraryOperation::SameValue:
            return "equal";
        case LibraryOperation::Store:
            return "store";
        case LibraryOperation::IsNan:
            return "isnan";
        case LibraryOperation::IsInf:
            return "isinf";
        case LibraryOperation::IsFinite:
            return "isfinite";
        case LibraryOperation::Magnitude:
            return "abs";
    }
    return "operation";
}

// The standard type a model describes, as the trust report names it.
constexpr std::string_view describe_model(RepresentationKind kind) {
    switch (kind) {
        case RepresentationKind::Pair:
            return "std::pair";
        case RepresentationKind::Tuple:
            return "std::tuple";
        case RepresentationKind::StdArray:
            return "std::array";
        case RepresentationKind::Vector:
            return "std::vector";
        case RepresentationKind::String:
            return "std::basic_string<char>";
        case RepresentationKind::Span:
            return "std::span";
        case RepresentationKind::Optional:
            return "std::optional";
        case RepresentationKind::Variant:
            return "std::variant";
        case RepresentationKind::Expected:
            return "std::expected";
        case RepresentationKind::Clamp:
            return "std::clamp";
        case RepresentationKind::Min:
            return "std::min";
        case RepresentationKind::Max:
            return "std::max";
        case RepresentationKind::Midpoint:
            return "std::midpoint";
        case RepresentationKind::IsNan:
            return "std::isnan";
        case RepresentationKind::IsInf:
            return "std::isinf";
        case RepresentationKind::IsFinite:
            return "std::isfinite";
        case RepresentationKind::Magnitude:
            return "std::abs";
        case RepresentationKind::None:
        case RepresentationKind::ScopedEnum:
        case RepresentationKind::Pointer:
        case RepresentationKind::Record:
        case RepresentationKind::Array:
            break;
    }
    return "";
}

// A call to a trusted library summary: which model it operates on and what
// it does (RFC 0020 §6). The container kind is part of what is assumed, so the
// trust report can name the model a claim rests on.
struct LibraryCall {
    RepresentationKind container = RepresentationKind::None;
    LibraryOperation operation = LibraryOperation::Construct;
    // For an operation of a case-analysis type, the payload projection it
    // reads or establishes; 0 otherwise.
    std::uint32_t projection = 0;

    friend bool operator==(const LibraryCall&, const LibraryCall&) = default;
};

struct Component {
    std::string name;
    SourceLocation declaration;
    bool accessible = true;
    friend bool operator==(const Component&, const Component&) = default;
};
} // namespace cppl::source
