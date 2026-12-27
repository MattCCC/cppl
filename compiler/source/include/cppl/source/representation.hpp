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
    Magnitude,
    CmpEqual,
    CmpNotEqual,
    CmpLess,
    CmpLessEqual,
    CmpGreater,
    CmpGreaterEqual,
    InRange,
    IsLess,
    IsLessEqual,
    IsGreater,
    IsGreaterEqual,
    IsLessGreater,
    IsUnordered,
    Count,
    Equal,
    IsSorted,
    LexicographicalCompare,
    UniquePtr,
    SharedPtr,
    WeakPtr,
    // The specification of the public interface assumes the selected
    // implementation conforms. This assumption travels with each claim.
    Libcxx16,
    Libcxx17,
    Libcxx18,
    Libcxx19,
    Libcxx20,
    Libcxx21,
    Libcxx22,
    HasSingleBit,
    BitWidth,
    BitFloor,
    Popcount,
    CountlZero,
    CountlOne,
    CountrZero,
    CountrOne,
    RangesCount,
    RangesEqual,
    RangesIsSorted,
    RangesLexicographicalCompare,
    RangesContains,
    RangesStartsWith,
    RangesEndsWith,
    PrefixEqual,
    RotateLeft,
    RotateRight,
    ByteSwap,
    BitCeil,
    Gcd,
    Exchange,
    Swap,
    StringView,
};

constexpr bool is_sequence_view(RepresentationKind kind) {
    return kind == RepresentationKind::Span || kind == RepresentationKind::StringView;
}

// Whether a representation is one of the modeled standard sequences whose
// abstract value is its length (RFC 0020 §2). `std::array` is not: it keeps
// its product model, one component per element.
constexpr bool is_sequence(RepresentationKind kind) {
    return kind == RepresentationKind::Vector || kind == RepresentationKind::String || is_sequence_view(kind);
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

// Each algorithm expands once per element into an ordinary core term.
inline constexpr std::uint32_t kMaxAlgorithmExtent = 64;

// An iterator and a range overload have separate trust identities, but
// their statements over two complete arrays are identical.
constexpr RepresentationKind array_operation(RepresentationKind kind) {
    using K = RepresentationKind;
    switch (kind) {
        case K::RangesCount:
            return K::Count;
        case K::RangesEqual:
            return K::Equal;
        case K::RangesIsSorted:
            return K::IsSorted;
        case K::RangesLexicographicalCompare:
            return K::LexicographicalCompare;
        default:
            return kind;
    }
}

constexpr bool is_array_algorithm(RepresentationKind kind) {
    using K = RepresentationKind;
    const auto op = array_operation(kind);
    return op == K::Count || op == K::Equal || op == K::IsSorted || op == K::LexicographicalCompare ||
           op == K::RangesContains || op == K::RangesStartsWith || op == K::RangesEndsWith || op == K::PrefixEqual;
}

constexpr bool is_bit_query(RepresentationKind kind) {
    using K = RepresentationKind;
    return kind == K::HasSingleBit || kind == K::BitWidth || kind == K::BitFloor || kind == K::Popcount ||
           kind == K::CountlZero || kind == K::CountlOne || kind == K::CountrZero || kind == K::CountrOne ||
           kind == K::RotateLeft || kind == K::RotateRight || kind == K::ByteSwap || kind == K::BitCeil;
}

constexpr bool is_computed_function(RepresentationKind kind) {
    using K = RepresentationKind;
    return is_array_algorithm(kind) || is_bit_query(kind) || kind == K::Gcd || kind == K::CmpEqual ||
           kind == K::CmpNotEqual || kind == K::CmpLess || kind == K::CmpLessEqual || kind == K::CmpGreater ||
           kind == K::CmpGreaterEqual || kind == K::InRange || kind == K::IsLess || kind == K::IsLessEqual ||
           kind == K::IsGreater || kind == K::IsGreaterEqual || kind == K::IsLessGreater || kind == K::IsUnordered;
}

// All inputs are values. There is no write through any argument.
constexpr bool is_value_function(RepresentationKind kind) {
    return kind == RepresentationKind::Clamp || kind == RepresentationKind::Min || kind == RepresentationKind::Max ||
           kind == RepresentationKind::Midpoint || kind == RepresentationKind::IsNan ||
           kind == RepresentationKind::IsInf || kind == RepresentationKind::IsFinite ||
           kind == RepresentationKind::Magnitude || is_computed_function(kind);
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
    ComputeValue,
    Transfer,
    PrefixView,
    SuffixView,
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
        case LibraryOperation::ComputeValue:
            return "compute";
        case LibraryOperation::Transfer:
            return "transfer";
        case LibraryOperation::PrefixView:
            return "prefix_view";
        case LibraryOperation::SuffixView:
            return "suffix_view";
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
        case RepresentationKind::StringView:
            return "std::basic_string_view<char>";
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
        case RepresentationKind::CmpEqual:
            return "std::cmp_equal";
        case RepresentationKind::CmpNotEqual:
            return "std::cmp_not_equal";
        case RepresentationKind::CmpLess:
            return "std::cmp_less";
        case RepresentationKind::CmpLessEqual:
            return "std::cmp_less_equal";
        case RepresentationKind::CmpGreater:
            return "std::cmp_greater";
        case RepresentationKind::CmpGreaterEqual:
            return "std::cmp_greater_equal";
        case RepresentationKind::InRange:
            return "std::in_range";
        case RepresentationKind::IsLess:
            return "std::isless";
        case RepresentationKind::IsLessEqual:
            return "std::islessequal";
        case RepresentationKind::IsGreater:
            return "std::isgreater";
        case RepresentationKind::IsGreaterEqual:
            return "std::isgreaterequal";
        case RepresentationKind::IsLessGreater:
            return "std::islessgreater";
        case RepresentationKind::IsUnordered:
            return "std::isunordered";
        case RepresentationKind::Count:
            return "std::count";
        case RepresentationKind::Equal:
            return "std::equal";
        case RepresentationKind::IsSorted:
            return "std::is_sorted";
        case RepresentationKind::LexicographicalCompare:
            return "std::lexicographical_compare";
        case RepresentationKind::UniquePtr:
            return "std::unique_ptr";
        case RepresentationKind::SharedPtr:
            return "std::shared_ptr";
        case RepresentationKind::WeakPtr:
            return "std::weak_ptr";
        case RepresentationKind::Libcxx16:
            return "libc++ 16 (ABI 1)";
        case RepresentationKind::Libcxx17:
            return "libc++ 17 (ABI 1)";
        case RepresentationKind::Libcxx18:
            return "libc++ 18 (ABI 1)";
        case RepresentationKind::Libcxx19:
            return "libc++ 19 (ABI 1)";
        case RepresentationKind::Libcxx20:
            return "libc++ 20 (ABI 1)";
        case RepresentationKind::Libcxx21:
            return "libc++ 21 (ABI 1)";
        case RepresentationKind::Libcxx22:
            return "libc++ 22 (ABI 1)";
        case RepresentationKind::HasSingleBit:
            return "std::has_single_bit";
        case RepresentationKind::BitWidth:
            return "std::bit_width";
        case RepresentationKind::BitFloor:
            return "std::bit_floor";
        case RepresentationKind::RotateLeft:
            return "std::rotl";
        case RepresentationKind::RotateRight:
            return "std::rotr";
        case RepresentationKind::ByteSwap:
            return "std::byteswap";
        case RepresentationKind::BitCeil:
            return "std::bit_ceil";
        case RepresentationKind::Gcd:
            return "std::gcd";
        case RepresentationKind::Exchange:
            return "std::exchange";
        case RepresentationKind::Swap:
            return "std::swap";
        case RepresentationKind::Popcount:
            return "std::popcount";
        case RepresentationKind::CountlZero:
            return "std::countl_zero";
        case RepresentationKind::CountlOne:
            return "std::countl_one";
        case RepresentationKind::CountrZero:
            return "std::countr_zero";
        case RepresentationKind::CountrOne:
            return "std::countr_one";
        case RepresentationKind::RangesCount:
            return "std::ranges::count";
        case RepresentationKind::RangesEqual:
            return "std::ranges::equal";
        case RepresentationKind::RangesIsSorted:
            return "std::ranges::is_sorted";
        case RepresentationKind::RangesLexicographicalCompare:
            return "std::ranges::lexicographical_compare";
        case RepresentationKind::RangesContains:
            return "std::ranges::contains";
        case RepresentationKind::RangesStartsWith:
            return "std::ranges::starts_with";
        case RepresentationKind::RangesEndsWith:
            return "std::ranges::ends_with";
        case RepresentationKind::PrefixEqual:
            return "std::equal (three iterators)";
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
