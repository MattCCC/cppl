#include "cppl/resource/models/catalog.hpp"

#include "cppl/resource/models/configuration.hpp"

#include <array>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::resource::models {

namespace {

using enum Effect;
using F = Family;
using O = Operation;
using P = Precondition;
using X = OnException;
using S = Standard;

constexpr std::string_view kUnique = "STDOBL-050";
constexpr std::string_view kVector = "STDOBL-051";
constexpr std::string_view kString = "STDOBL-052";
constexpr std::string_view kSpan = "STDOBL-053";
constexpr std::string_view kArray = "STDOBL-054";
constexpr std::string_view kIterator = "STDOBL-055";

constexpr Statement statement(F family, O operation, std::string_view name, Effect object, P precondition,
                              X on_exception, std::string_view rule, std::string_view source) {
    Statement made;
    made.family = family;
    made.operation = operation;
    made.name = name;
    made.object = object;
    made.precondition = precondition;
    made.on_exception = on_exception;
    made.rule = rule;
    made.source = source;
    return made;
}

constexpr Statement with_operand(Statement made, Effect operand) {
    made.operand = operand;
    return made;
}

constexpr Statement from(Statement made, S since) {
    made.since = since;
    return made;
}

// The table. Each row restates the standard's wording `source` names for a
// scalar element and the default policy; TRUST.md lists it row by row.
//
// Two choices are deliberately more conservative than the standard, and so
// refuse programs the standard defines without admitting any it does not:
//
//   - capacity is not modeled, so every operation that reallocates when the
//     size would pass the capacity is taken to reallocate (`Replaces`), and
//     moving a vector is taken to replace the source's storage, which C++17
//     and C++20 do not specify otherwise;
//   - `s[i]` of a string is owed `i < size()`, where the standard also lets
//     `s[size()]` read the terminating null character.
constexpr auto kStatements = std::to_array<Statement>({
    // std::unique_ptr<T> of one object, with std::default_delete<T>.
    statement(F::UniquePtr, O::DefaultConstruct, "std::unique_ptr::unique_ptr()", Keeps, P::None, X::NotThrowing,
              kUnique, "[unique.ptr.single.ctor]"),
    statement(F::UniquePtr, O::MakeUnique, "std::make_unique", Acquires, P::None, X::Unchanged, kUnique,
              "[unique.ptr.create]"),
    with_operand(statement(F::UniquePtr, O::MoveConstruct, "std::unique_ptr::unique_ptr(unique_ptr&&)", Acquires,
                           P::None, X::NotThrowing, kUnique, "[unique.ptr.single.ctor]"),
                 Transfers),
    with_operand(statement(F::UniquePtr, O::MoveAssign, "std::unique_ptr::operator=(unique_ptr&&)", Destroys, P::None,
                           X::NotThrowing, kUnique, "[unique.ptr.single.asgn]"),
                 Transfers),
    statement(F::UniquePtr, O::NullAssign, "std::unique_ptr::operator=(nullptr_t)", Destroys, P::None, X::NotThrowing,
              kUnique, "[unique.ptr.single.asgn]"),
    statement(F::UniquePtr, O::Destroy, "std::unique_ptr::~unique_ptr", Destroys, P::None, X::NotThrowing, kUnique,
              "[unique.ptr.single.dtor]"),
    statement(F::UniquePtr, O::Get, "std::unique_ptr::get", Keeps, P::None, X::NotThrowing, kUnique,
              "[unique.ptr.single.observers]"),
    statement(F::UniquePtr, O::Dereference, "std::unique_ptr::operator*", Keeps, P::Engaged, X::NotThrowing, kUnique,
              "[unique.ptr.single.observers]"),
    statement(F::UniquePtr, O::Arrow, "std::unique_ptr::operator->", Keeps, P::Engaged, X::NotThrowing, kUnique,
              "[unique.ptr.single.observers]"),
    statement(F::UniquePtr, O::Test, "std::unique_ptr::operator bool", Keeps, P::None, X::NotThrowing, kUnique,
              "[unique.ptr.single.observers]"),
    statement(F::UniquePtr, O::Reset, "std::unique_ptr::reset()", Destroys, P::None, X::NotThrowing, kUnique,
              "[unique.ptr.single.modifiers]"),
    with_operand(statement(F::UniquePtr, O::ResetTo, "std::unique_ptr::reset(pointer)", Destroys, P::OwnedOrNull,
                           X::NotThrowing, kUnique, "[unique.ptr.single.modifiers]"),
                 Transfers),
    statement(F::UniquePtr, O::Release, "std::unique_ptr::release", Relinquishes, P::None, X::NotThrowing, kUnique,
              "[unique.ptr.single.modifiers]"),
    with_operand(statement(F::UniquePtr, O::Swap, "std::unique_ptr::swap", Transfers, P::None, X::NotThrowing, kUnique,
                           "[unique.ptr.single.modifiers]"),
                 Transfers),

    // std::vector<T> with std::allocator<T>.
    statement(F::Vector, O::DefaultConstruct, "std::vector::vector()", Keeps, P::None, X::NotThrowing, kVector,
              "[vector.cons]"),
    statement(F::Vector, O::CountConstruct, "std::vector::vector(size_type)", Acquires, P::None, X::Unchanged, kVector,
              "[vector.cons]"),
    statement(F::Vector, O::ListConstruct, "std::vector::vector(initializer_list)", Acquires, P::None, X::Unchanged,
              kVector, "[vector.cons]"),
    with_operand(statement(F::Vector, O::CopyConstruct, "std::vector::vector(const vector&)", Acquires, P::None,
                           X::Unchanged, kVector, "[container.reqmts]"),
                 Keeps),
    with_operand(statement(F::Vector, O::MoveConstruct, "std::vector::vector(vector&&)", Acquires, P::None,
                           X::NotThrowing, kVector, "[container.reqmts]"),
                 Replaces),
    with_operand(statement(F::Vector, O::CopyAssign, "std::vector::operator=(const vector&)", Replaces, P::None,
                           X::Replaced, kVector, "[container.reqmts]"),
                 Keeps),
    with_operand(statement(F::Vector, O::MoveAssign, "std::vector::operator=(vector&&)", Replaces, P::None,
                           X::NotThrowing, kVector, "[container.reqmts]"),
                 Replaces),
    statement(F::Vector, O::Destroy, "std::vector::~vector", Destroys, P::None, X::NotThrowing, kVector,
              "[container.reqmts]"),
    statement(F::Vector, O::Size, "std::vector::size", Keeps, P::None, X::NotThrowing, kVector, "[container.reqmts]"),
    statement(F::Vector, O::Empty, "std::vector::empty", Keeps, P::None, X::NotThrowing, kVector, "[container.reqmts]"),
    statement(F::Vector, O::Data, "std::vector::data", Keeps, P::None, X::NotThrowing, kVector, "[vector.data]"),
    statement(F::Vector, O::Begin, "std::vector::begin", Keeps, P::None, X::NotThrowing, kVector, "[container.reqmts]"),
    statement(F::Vector, O::End, "std::vector::end", Keeps, P::None, X::NotThrowing, kVector, "[container.reqmts]"),
    statement(F::Vector, O::Subscript, "std::vector::operator[]", Keeps, P::IndexInBounds, X::NotThrowing, kVector,
              "[sequence.reqmts]"),
    statement(F::Vector, O::At, "std::vector::at", Keeps, P::None, X::Unchanged, kVector, "[sequence.reqmts]"),
    statement(F::Vector, O::Front, "std::vector::front", Keeps, P::NotEmpty, X::NotThrowing, kVector,
              "[sequence.reqmts]"),
    statement(F::Vector, O::Back, "std::vector::back", Keeps, P::NotEmpty, X::NotThrowing, kVector,
              "[sequence.reqmts]"),
    statement(F::Vector, O::PushBack, "std::vector::push_back", Replaces, P::None, X::Unchanged, kVector,
              "[vector.modifiers]"),
    statement(F::Vector, O::PopBack, "std::vector::pop_back", EndsLast, P::NotEmpty, X::NotThrowing, kVector,
              "[vector.modifiers]"),
    statement(F::Vector, O::Clear, "std::vector::clear", Replaces, P::None, X::NotThrowing, kVector,
              "[sequence.reqmts]"),
    statement(F::Vector, O::Reserve, "std::vector::reserve", Replaces, P::None, X::Unchanged, kVector,
              "[vector.capacity]"),
    statement(F::Vector, O::Resize, "std::vector::resize", Replaces, P::None, X::Unchanged, kVector,
              "[vector.capacity]"),
    statement(F::Vector, O::Insert, "std::vector::insert", Replaces, P::Position, X::Unchanged, kVector,
              "[vector.modifiers]"),
    statement(F::Vector, O::Erase, "std::vector::erase", EndsFrom, P::Position, X::NotThrowing, kVector,
              "[vector.modifiers]"),
    with_operand(statement(F::Vector, O::Swap, "std::vector::swap", Transfers, P::None, X::NotThrowing, kVector,
                           "[container.reqmts]"),
                 Transfers),

    // std::string: every non-const member but the accessors may invalidate
    // ([string.require]), so its moves and swaps replace, unlike a vector's.
    statement(F::String, O::DefaultConstruct, "std::string::basic_string()", Keeps, P::None, X::NotThrowing, kString,
              "[string.cons]"),
    statement(F::String, O::CountConstruct, "std::string::basic_string(size_type, char)", Acquires, P::None,
              X::Unchanged, kString, "[string.cons]"),
    statement(F::String, O::ListConstruct, "std::string::basic_string(const char*)", Acquires, P::None, X::Unchanged,
              kString, "[string.cons]"),
    with_operand(statement(F::String, O::CopyConstruct, "std::string::basic_string(const basic_string&)", Acquires,
                           P::None, X::Unchanged, kString, "[string.cons]"),
                 Keeps),
    with_operand(statement(F::String, O::MoveConstruct, "std::string::basic_string(basic_string&&)", Acquires, P::None,
                           X::NotThrowing, kString, "[string.require]"),
                 Replaces),
    with_operand(statement(F::String, O::CopyAssign, "std::string::operator=(const basic_string&)", Replaces, P::None,
                           X::Unchanged, kString, "[string.require]"),
                 Keeps),
    with_operand(statement(F::String, O::MoveAssign, "std::string::operator=(basic_string&&)", Replaces, P::None,
                           X::NotThrowing, kString, "[string.require]"),
                 Replaces),
    statement(F::String, O::Destroy, "std::string::~basic_string", Destroys, P::None, X::NotThrowing, kString,
              "[string.cons]"),
    statement(F::String, O::Size, "std::string::size", Keeps, P::None, X::NotThrowing, kString, "[string.capacity]"),
    statement(F::String, O::Empty, "std::string::empty", Keeps, P::None, X::NotThrowing, kString, "[string.capacity]"),
    statement(F::String, O::Data, "std::string::data", Keeps, P::None, X::NotThrowing, kString, "[string.accessors]"),
    statement(F::String, O::Begin, "std::string::begin", Keeps, P::None, X::NotThrowing, kString, "[string.iterators]"),
    statement(F::String, O::End, "std::string::end", Keeps, P::None, X::NotThrowing, kString, "[string.iterators]"),
    statement(F::String, O::Subscript, "std::string::operator[]", Keeps, P::IndexInBounds, X::NotThrowing, kString,
              "[string.access]"),
    statement(F::String, O::At, "std::string::at", Keeps, P::None, X::Unchanged, kString, "[string.access]"),
    statement(F::String, O::Front, "std::string::front", Keeps, P::NotEmpty, X::NotThrowing, kString,
              "[string.access]"),
    statement(F::String, O::Back, "std::string::back", Keeps, P::NotEmpty, X::NotThrowing, kString, "[string.access]"),
    statement(F::String, O::PushBack, "std::string::push_back", Replaces, P::None, X::Unchanged, kString,
              "[string.modifiers]"),
    statement(F::String, O::PopBack, "std::string::pop_back", Replaces, P::NotEmpty, X::NotThrowing, kString,
              "[string.modifiers]"),
    statement(F::String, O::Clear, "std::string::clear", Replaces, P::None, X::NotThrowing, kString,
              "[string.capacity]"),
    statement(F::String, O::Reserve, "std::string::reserve", Replaces, P::None, X::Unchanged, kString,
              "[string.capacity]"),
    statement(F::String, O::Resize, "std::string::resize", Replaces, P::None, X::Unchanged, kString,
              "[string.capacity]"),
    statement(F::String, O::Insert, "std::string::insert", Replaces, P::Position, X::Unchanged, kString,
              "[string.insert]"),
    statement(F::String, O::Erase, "std::string::erase", Replaces, P::Position, X::NotThrowing, kString,
              "[string.erase]"),
    with_operand(statement(F::String, O::Swap, "std::string::swap", Replaces, P::None, X::NotThrowing, kString,
                           "[string.require]"),
                 Replaces),
    with_operand(statement(F::String, O::Append, "std::string::append", Replaces, P::None, X::Unchanged, kString,
                           "[string.append]"),
                 Keeps),

    // std::span<T>, of dynamic extent, from C++20. Copying one copies the view.
    from(statement(F::Span, O::DefaultConstruct, "std::span::span()", Keeps, P::None, X::NotThrowing, kSpan,
                   "[span.cons]"),
         S::Cxx20),
    from(with_operand(statement(F::Span, O::FromContainer, "std::span::span(R&&)", Views, P::None, X::NotThrowing,
                                kSpan, "[span.cons]"),
                      Keeps),
         S::Cxx20),
    from(statement(F::Span, O::FromPointer, "std::span::span(It, size_type)", Views, P::ValidRange, X::NotThrowing,
                   kSpan, "[span.cons]"),
         S::Cxx20),
    from(with_operand(statement(F::Span, O::CopyConstruct, "std::span::span(const span&)", Views, P::None,
                                X::NotThrowing, kSpan, "[span.cons]"),
                      Keeps),
         S::Cxx20),
    from(with_operand(statement(F::Span, O::CopyAssign, "std::span::operator=(const span&)", Views, P::None,
                                X::NotThrowing, kSpan, "[span.cons]"),
                      Keeps),
         S::Cxx20),
    from(statement(F::Span, O::Size, "std::span::size", Keeps, P::None, X::NotThrowing, kSpan, "[span.obs]"), S::Cxx20),
    from(statement(F::Span, O::Empty, "std::span::empty", Keeps, P::None, X::NotThrowing, kSpan, "[span.obs]"),
         S::Cxx20),
    from(statement(F::Span, O::Data, "std::span::data", Keeps, P::None, X::NotThrowing, kSpan, "[span.elem]"),
         S::Cxx20),
    from(statement(F::Span, O::Begin, "std::span::begin", Keeps, P::None, X::NotThrowing, kSpan, "[span.iterators]"),
         S::Cxx20),
    from(statement(F::Span, O::End, "std::span::end", Keeps, P::None, X::NotThrowing, kSpan, "[span.iterators]"),
         S::Cxx20),
    from(statement(F::Span, O::Subscript, "std::span::operator[]", Keeps, P::IndexInBounds, X::NotThrowing, kSpan,
                   "[span.elem]"),
         S::Cxx20),
    from(statement(F::Span, O::Front, "std::span::front", Keeps, P::NotEmpty, X::NotThrowing, kSpan, "[span.elem]"),
         S::Cxx20),
    from(statement(F::Span, O::Back, "std::span::back", Keeps, P::NotEmpty, X::NotThrowing, kSpan, "[span.elem]"),
         S::Cxx20),
    from(
        statement(F::Span, O::First, "std::span::first", Views, P::PrefixInBounds, X::NotThrowing, kSpan, "[span.sub]"),
        S::Cxx20),
    from(statement(F::Span, O::Last, "std::span::last", Views, P::PrefixInBounds, X::NotThrowing, kSpan, "[span.sub]"),
         S::Cxx20),
    from(statement(F::Span, O::Subspan, "std::span::subspan", Views, P::SubrangeInBounds, X::NotThrowing, kSpan,
                   "[span.sub]"),
         S::Cxx20),

    // std::array<T, N>. Its swap exchanges elements and keeps every iterator
    // with its own array ([array.overview]).
    statement(F::Array, O::Size, "std::array::size", Keeps, P::None, X::NotThrowing, kArray, "[array.overview]"),
    statement(F::Array, O::Empty, "std::array::empty", Keeps, P::None, X::NotThrowing, kArray, "[array.overview]"),
    statement(F::Array, O::Data, "std::array::data", Keeps, P::None, X::NotThrowing, kArray, "[array.members]"),
    statement(F::Array, O::Begin, "std::array::begin", Keeps, P::None, X::NotThrowing, kArray, "[array.overview]"),
    statement(F::Array, O::End, "std::array::end", Keeps, P::None, X::NotThrowing, kArray, "[array.overview]"),
    statement(F::Array, O::Subscript, "std::array::operator[]", Keeps, P::IndexInBounds, X::NotThrowing, kArray,
              "[sequence.reqmts]"),
    statement(F::Array, O::At, "std::array::at", Keeps, P::None, X::Unchanged, kArray, "[sequence.reqmts]"),
    statement(F::Array, O::Front, "std::array::front", Keeps, P::NotEmpty, X::NotThrowing, kArray, "[sequence.reqmts]"),
    statement(F::Array, O::Back, "std::array::back", Keeps, P::NotEmpty, X::NotThrowing, kArray, "[sequence.reqmts]"),
    statement(F::Array, O::Fill, "std::array::fill", Keeps, P::None, X::NotThrowing, kArray, "[array.members]"),
    with_operand(
        statement(F::Array, O::Swap, "std::array::swap", Keeps, P::None, X::NotThrowing, kArray, "[array.members]"),
        Keeps),

    // The iterators of a vector, string, span or array: contiguous iterators
    // into the elements of their range ([iterator.requirements],
    // [container.reqmts]).
    statement(F::Iterator, O::CopyConstruct, "iterator copy", Keeps, P::None, X::NotThrowing, kIterator,
              "[iterator.iterators]"),
    statement(F::Iterator, O::CopyAssign, "iterator assignment", Keeps, P::None, X::NotThrowing, kIterator,
              "[iterator.iterators]"),
    statement(F::Iterator, O::Dereference, "iterator operator*", Keeps, P::Dereferenceable, X::NotThrowing, kIterator,
              "[input.iterators]"),
    statement(F::Iterator, O::Arrow, "iterator operator->", Keeps, P::Dereferenceable, X::NotThrowing, kIterator,
              "[input.iterators]"),
    statement(F::Iterator, O::Subscript, "iterator operator[]", Keeps, P::Dereferenceable, X::NotThrowing, kIterator,
              "[random.access.iterators]"),
    statement(F::Iterator, O::Increment, "iterator operator++", Keeps, P::Dereferenceable, X::NotThrowing, kIterator,
              "[input.iterators]"),
    statement(F::Iterator, O::Decrement, "iterator operator--", Keeps, P::InRange, X::NotThrowing, kIterator,
              "[bidirectional.iterators]"),
    statement(F::Iterator, O::Advance, "iterator operator+ and operator-", Keeps, P::InRange, X::NotThrowing, kIterator,
              "[random.access.iterators]"),
    statement(F::Iterator, O::Distance, "iterator difference", Keeps, P::SameRange, X::NotThrowing, kIterator,
              "[random.access.iterators]"),
    statement(F::Iterator, O::Compare, "iterator comparison", Keeps, P::SameRange, X::NotThrowing, kIterator,
              "[forward.iterators]"),
});

constexpr int rank(Standard standard) {
    switch (standard) {
        case Standard::Cxx17:
            return 17;
        case Standard::Cxx20:
            return 20;
        case Standard::Cxx23:
            return 23;
        case Standard::Cxx26:
            return 26;
    }
    return 0;
}

bool holds_in(const Statement& candidate, Standard standard) {
    return rank(candidate.since) <= rank(standard) &&
           (!candidate.until.has_value() || rank(standard) <= rank(*candidate.until));
}

// Why `specialization` is outside the stated domain (STDOBL-046), or nothing
// where it is inside it.
std::optional<std::string> outside_domain(const Configuration& configuration, const Specialization& specialization) {
    switch (specialization.family) {
        case F::UniquePtr:
            if (specialization.array_object) {
                return "std::unique_ptr of an array (unique_ptr<T[]>) is not modeled (SPEC.md STDOBL-046)";
            }
            if (!specialization.default_policy) {
                return "std::unique_ptr with a deleter other than std::default_delete is not modeled "
                       "(SPEC.md STDOBL-046)";
            }
            break;
        case F::Vector:
            if (specialization.boolean_vector) {
                return "std::vector<bool>, whose elements are not bool objects, is not modeled (SPEC.md STDOBL-046)";
            }
            if (!specialization.default_policy) {
                return "std::vector with an allocator other than std::allocator is not modeled (SPEC.md STDOBL-046)";
            }
            break;
        case F::String:
            if (!specialization.character_string || !specialization.default_policy) {
                return "std::basic_string other than std::string (char, std::char_traits<char>, std::allocator<char>) "
                       "is not modeled (SPEC.md STDOBL-046)";
            }
            break;
        case F::Span:
            if (rank(configuration.standard) < rank(Standard::Cxx20)) {
                return "std::span is declared from C++20, and the unit is compiled as " +
                       describe(configuration.standard) + " (SPEC.md STDOBL-045)";
            }
            if (!specialization.dynamic_extent) {
                return "std::span of a static extent is not modeled (SPEC.md STDOBL-046)";
            }
            break;
        case F::Array:
        case F::Iterator:
            break;
    }
    if (!specialization.scalar_element) {
        return describe(specialization.family) +
               " of an element type that is not a scalar is not modeled: its elements' constructors, destructors "
               "and assignments are calls no model states (SPEC.md STDOBL-046)";
    }
    return std::nullopt;
}

} // namespace

std::span<const Statement> statements() {
    return kStatements;
}

std::expected<Statement, std::string> find_statement(const Configuration& configuration,
                                                     const Specialization& specialization, Operation operation) {
    if (std::optional<std::string> refused = outside_domain(configuration, specialization)) {
        return std::unexpected(std::move(*refused));
    }
    bool declared_later = false;
    for (const Statement& candidate : kStatements) {
        if (candidate.family != specialization.family || candidate.operation != operation) {
            continue;
        }
        if (holds_in(candidate, configuration.standard)) {
            return candidate;
        }
        declared_later = declared_later || rank(candidate.since) > rank(configuration.standard);
    }
    if (declared_later) {
        return std::unexpected("'" + describe(operation) + "' of " + describe(specialization.family) +
                               " is not declared in " + describe(configuration.standard) + " (SPEC.md STDOBL-045)");
    }
    return std::unexpected("'" + describe(operation) + "' of " + describe(specialization.family) +
                           " is not modeled (SPEC.md STDOBL-045)");
}

std::string implementation_identity(const Statement& statement, const Configuration& configuration) {
    return "cppl-model:" + std::string(statement.name) + "@" + std::string(kCatalogVersion) + "/" +
           describe(configuration.standard) + "/" + describe(configuration.family) + "-" +
           std::to_string(configuration.release);
}

std::string describe(Family family) {
    switch (family) {
        case F::UniquePtr:
            return "std::unique_ptr";
        case F::Vector:
            return "std::vector";
        case F::String:
            return "std::string";
        case F::Span:
            return "std::span";
        case F::Array:
            return "std::array";
        case F::Iterator:
            return "a contiguous iterator";
    }
    return "an unknown family";
}

std::string describe(Operation operation) {
    switch (operation) {
        case O::DefaultConstruct:
            return "default construction";
        case O::CountConstruct:
            return "construction of a count of elements";
        case O::ListConstruct:
            return "construction from a list of elements";
        case O::CopyConstruct:
            return "copy construction";
        case O::MoveConstruct:
            return "move construction";
        case O::CopyAssign:
            return "copy assignment";
        case O::MoveAssign:
            return "move assignment";
        case O::NullAssign:
            return "assignment of nullptr";
        case O::Destroy:
            return "destruction";
        case O::MakeUnique:
            return "make_unique";
        case O::FromContainer:
            return "construction from a container";
        case O::FromPointer:
            return "construction from a pointer and a count";
        case O::Size:
            return "size";
        case O::Empty:
            return "empty";
        case O::Data:
            return "data";
        case O::Begin:
            return "begin";
        case O::End:
            return "end";
        case O::Subscript:
            return "operator[]";
        case O::At:
            return "at";
        case O::Front:
            return "front";
        case O::Back:
            return "back";
        case O::Get:
            return "get";
        case O::Dereference:
            return "operator*";
        case O::Arrow:
            return "operator->";
        case O::Test:
            return "operator bool";
        case O::First:
            return "first";
        case O::Last:
            return "last";
        case O::Subspan:
            return "subspan";
        case O::PushBack:
            return "push_back";
        case O::PopBack:
            return "pop_back";
        case O::Clear:
            return "clear";
        case O::Reserve:
            return "reserve";
        case O::Resize:
            return "resize";
        case O::Insert:
            return "insert";
        case O::Erase:
            return "erase";
        case O::Swap:
            return "swap";
        case O::Append:
            return "append";
        case O::Fill:
            return "fill";
        case O::Reset:
            return "reset";
        case O::ResetTo:
            return "reset to a pointer";
        case O::Release:
            return "release";
        case O::Increment:
            return "increment";
        case O::Decrement:
            return "decrement";
        case O::Advance:
            return "advance";
        case O::Distance:
            return "difference";
        case O::Compare:
            return "comparison";
    }
    return "an unknown operation";
}

std::string describe(Effect effect) {
    switch (effect) {
        case Keeps:
            return "keeps its storage";
        case Replaces:
            return "may replace its storage";
        case EndsLast:
            return "ends its last element";
        case EndsFrom:
            return "ends its elements from the position on";
        case Transfers:
            return "passes its storage to the other object";
        case Destroys:
            return "destroys what it owns";
        case Relinquishes:
            return "relinquishes what it owns";
        case Acquires:
            return "acquires new storage";
        case Views:
            return "views storage it does not own";
    }
    return "an unknown effect";
}

std::string describe(Precondition precondition) {
    switch (precondition) {
        case P::None:
            return "nothing";
        case P::IndexInBounds:
            return "an index below the size";
        case P::NotEmpty:
            return "a nonempty range";
        case P::Engaged:
            return "a pointer that is not null";
        case P::Dereferenceable:
            return "a dereferenceable iterator";
        case P::InRange:
            return "a result within the range";
        case P::SameRange:
            return "iterators of one range";
        case P::Position:
            return "a valid position of the container";
        case P::PrefixInBounds:
            return "a count no greater than the size";
        case P::SubrangeInBounds:
            return "a subrange within the span";
        case P::ValidRange:
            return "a valid range";
        case P::OwnedOrNull:
            return "a null pointer or one owning its object";
    }
    return "an unknown precondition";
}

} // namespace cppl::resource::models
