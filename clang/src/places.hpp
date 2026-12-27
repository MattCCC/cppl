#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "refinement_scope.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <memory>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// The places a verified body tracks, and how an access names one: the storage
// model the Clang bridge's body lowering (lowering.hpp) shares with its lowering
// of whole struct values (aggregate_values.cpp). The functions declared at the
// end are the bridge's own, defined in bridge.cpp, so every unit reads a type,
// a place and an access exactly as the body lowering does.
namespace cppl::clangbridge::detail {

constexpr unsigned kMaxExpressionDepth = 128;
// An aggregate's members may themselves be aggregates, so one declaration can
// establish many places. Both the nesting and the total are bounded: products
// multiply, and a deeply nested array of arrays would otherwise ask for more
// versions than a proof can carry (SPEC.md 12.10).
constexpr std::size_t kMaxPlaceDepth = 8;
constexpr std::size_t kMaxTrackedLeaves = 256;

// Whether a reference type is read through to its referent.
//
// A reference is not a value: reading one is an access to another object that
// other code may write. Treating `T&` as `T` everywhere would let a contract be
// proven about a parameter whose value can change under it (AGENTS.md 11), so
// the referent is read only where the caller has established that the subject's
// logical value is the one being reasoned about.
enum class ReferenceModel : std::uint8_t {
    Opaque,
    Referent,
};

// Whether a record whose destructor the program provides is a modeled type:
// not where an object of it is destroyed at a point no statement names, and
// at the top of a local, or of a parameter passed by value, whose verified
// destructor the body runs where its lifetime ends (SPEC.md CLASS-005,
// CLASS-015, CLASS-020).
// A proof binder only observes an existing value. It creates no object
// and cannot schedule any destructor.
enum class DestructorModel : std::uint8_t { Refused, Scoped, ProofBinder };

struct Signature;

// The bridge's own functions, defined in bridge.cpp and cursors.cpp, which every
// unit lowering a body calls so it reads types, places and
// accesses exactly as the body lowering does. They stand apart from the types
// here, so a call in the body lowering to its own function of the same name
// never finds one of these by argument-dependent lookup.
namespace bridge {
// Whether two lowered terms are the same term, as an index into a place is
// compared.
bool same_term(const Expr& lhs, const Expr& rhs);
bool same_terms(const std::vector<Expr>& lhs, const std::vector<Expr>& rhs);
} // namespace bridge

// One tracked place: storage a verified body can read and write under logical
// versioning (SPEC.md 12.10, RFC 0014 §1).
//
// A place's identity is the declaration Clang resolved plus the path of
// projections taken into it, so `s` and `s.x` and `s.x.y` are three places of
// one object and `s.x` and `s.y` are never the same place. Shadowing needs no
// rule of its own, because an inner declaration is a different declaration.
//
// An aggregate local is tracked as one place per modeled member rather than as
// a single value, because a structural value has components instead of the one
// modeled value a version can denote.
struct Local {
    CXCursor declaration = clang_getNullCursor();
    std::uint32_t version = 0;
    Type type;
    std::optional<std::size_t> referent = std::nullopt;
    bool external = false; // may alias another reference parameter
    // A local smart pointer records which allocation it observes, if any.
    // An allocation is rooted at its factory expression and remains distinct
    // from the handle that first owned it, even after a swap or move.
    struct Owner {
        CXCursor handle = clang_getNullCursor();
        source::RepresentationKind family = source::RepresentationKind::None;
        std::optional<std::size_t> allocation;
    };
    std::optional<Owner> owner = std::nullopt;
    // Not a place: `index_value < extent`, owed of a place formed earlier by an
    // access whose capability states another extent (SPEC.md VERIFIED-038).
    bool bound_only = false;

    // A closure's copy of a variable its lambda captured by copy, or of a
    // scalar init-capture: a member of the closure, or a member of that one,
    // holding what the variable held where the closure was created (C++
    // [expr.prim.lambda.capture]), at that version. Entering a mutable call
    // clears this isolation flag and ordinary aliasing rules apply. Its
    // declaration is the expression that initializes the copy, which no name of
    // the program finds, except while the lambda's body runs, where the
    // variable's name means the copy and the two exchange declarations
    // (closure_lowering.cpp, SPEC.md EXPR-029).
    bool captured = false;

    // Not storage: the values `index_value` the indices of the object reference
    // `declaration` had where it was bound, in step order.
    bool fixes_indices = false;

    // A member of a local the constructor that initialized it left
    // indeterminate, which is what a read of it is told (SPEC.md CONTRACT-011).
    bool left_by_constructor = false;
    // A place of a local whose destructor has run on this path, where its
    // lifetime ended: no destructor runs on it again (SPEC.md CLASS-005).
    bool destroyed = false;
    // Complete-object lifetime token, independent of receiver leaves. Like
    // an initialization flag, it is invisible to ordinary name and alias
    // resolution. Established only on successful complete initialization.
    bool lifetime_anchor = false;

    // The entry `initialization` names: not storage, so no name finds it and
    // no write but one to its local reaches it.
    bool tracks_initialization = false;

    std::vector<PlaceStep> path = {};
    std::string spelling; // how this place is written, for diagnostics

    // The pointee of a pointer, rather than storage a declaration names. The
    // entry holding the pointer is what identifies it, together with the
    // version of that pointer this dereference read: `*p` before and after a
    // write to `p` are different places (RFC 0014 §1). `declaration` is the
    // pointer's declaration so lookups that key on it keep working.
    std::optional<std::size_t> pointer = std::nullopt;
    std::uint32_t pointer_version = 0;

    // Whether this entry is a symbolic element place: an element whose index is
    // a term, so which element it selects is not decided here.
    //
    // This is its own flag rather than a property read off the extent. "Is this
    // place symbolic" and "does an extent term exist for it" are different
    // questions, and once the extent is a term the second can fail
    // independently; a sentinel would make a failed extent indistinguishable
    // from an ordinary element.
    bool symbolic = false;

    // Storage this body reads and never writes: a whole object a parameter
    // designates by reference. Its version follows what may have been written
    // to it -- through another reference, a member of the implicit object, a
    // call or an unsafe block -- so a read after such a write is of a value
    // nothing states rather than of the one it arrived with (SPEC.md 12.9,
    // CLASS-010). A write to it is refused, since its post-state would then
    // be a value this body cannot state member by member.
    bool read_only = false;

    // For a local declared without an initializer: false until a write on
    // this path assigns it, and `initialization`, the entry holding whether
    // it has been assigned as a value the path tracks. Where `assigned` is
    // false a read owes that value, so a read on a path that never assigns
    // is refused by proof rather than by syntax (SPEC.md DEFINEDBEHAVIOR-010).
    // A loop that may assign the local carries that entry as it carries the
    // local, and its invariants state what is known of it by reading the local.
    bool assigned = true;

    // For a symbolic element place, the extent each index of `index_value` owes
    // `index < extent` against, in the same order: a proposition about values,
    // so it is proved by the kernel rather than tracked (RFC 0014 §10, §17 step
    // 7). Empty where an earlier place of this path owed the same bounds.
    //
    // A term, not a count: `readable(p, n)` bounds a region by a value that is
    // never a literal, and no enumeration of elements can recover it (SPEC.md
    // 12.10, STORAGE-005).
    std::vector<Expr> extent = {};

    // The value of each index that is a term, in the order the path takes their
    // steps, lowered where the place was formed so it denotes the versions
    // current there. A pointee selected by a subscript on the pointer has that
    // subscript's value first, a constant one included.
    std::vector<Expr> index_value = {};

    // A binder of an arm of a case split on this path, rather than storage: a
    // name for the value the arm's case exposes. It has no version, is never
    // written, and a read of it is that value (SPEC.md CASE-017).
    std::optional<CaseBinder> binder = std::nullopt;

    std::optional<std::size_t> initialization = std::nullopt;

    // The version of this place at which the refinement of each object
    // enclosing it that states one over the whole was last owed
    // (refined_objects.cpp). A version since then is one a write left, and the
    // object owes its refinement again of the value it then holds; nothing
    // until a route settles it, so a place none settled is owed.
    std::optional<std::uint32_t> refinement_owed = std::nullopt;

    // The version a write through an element selected at a term left this leaf
    // of the same array at, where it was owed before: the element this leaf lies
    // in is then the one written, which owes its refinement where it was
    // written, or unchanged. So the objects at least `steps` steps into the
    // path owe nothing more, and what encloses the array does.
    struct ElementOwed {
        std::uint32_t version = 0;
        std::size_t steps = 0;
    };
    std::optional<ElementOwed> owed_at_element = std::nullopt;

    // The root of a modeled sequence (RFC 0020 §3): the entry whose versions
    // carry a vector's, a string's or a span's abstract value, its length. The
    // version of a root is the storage generation of what it owns or views
    // (§4): every operation that may reallocate, shrink, replace or end that
    // storage establishes a new one, and an element write does not.
    struct Sequence {
        source::RepresentationKind kind = source::RepresentationKind::None;
        // A constant insertion index belongs to exactly one version of
        // this owner. Calls, aliases and loop heads can all change it.
        struct Length {
            std::uint32_t version;
            std::uint32_t count;
        };
        std::optional<Length> length = std::nullopt;
        // The element type, with the refinements the declaration names. For a
        // span, that of the container it views, since the elements are that
        // container's storage.
        Type element;
        // Whether the elements are storage a caller owns: those of a container
        // bound by reference, whatever this body can prove about the object.
        bool external_elements = false;
        // For a span local, the root of the container whose storage it views.
        std::optional<std::size_t> views = std::nullopt;
        // What established the current generation, for the diagnostic that a
        // view or reference formed before it is used after it.
        std::string invalidated;
    };
    std::optional<Sequence> sequence = std::nullopt;

    // Where an entry depends on a sequence's storage generation: the root it
    // belongs to and the generation it was formed at (RFC 0020 §4).
    struct Generation {
        std::size_t root = 0;
        std::uint32_t version = 0;
    };

    // An element place of a sequence: formed at a generation, it is the place a
    // subscript names only while that generation is current. After it changes,
    // the next access forms a new place, which owes its bound again.
    std::optional<Generation> formed_at = std::nullopt;

    // A span local, or a reference bound to a sequence element: it designates
    // storage formed at a generation, and using it at any other one is using
    // storage that may no longer exist, which is refused (STDMODEL-015).
    std::optional<Generation> borrows = std::nullopt;

    // A reference to what a pointer designates: why the storage is not read
    // through it, where the body holds no capability to read it, and why
    // nothing is reached through it any more, once an unsafe block ended every
    // capability of the pointer (SPEC.md VERIFIED-038, VERIFIED-043).
    std::optional<std::string> unreadable = std::nullopt;
    std::optional<std::string> revoked = std::nullopt;

    // Not a place: the version unsafe code left one at, by the name that place
    // has in its state, waiting for the statement being lowered to bind it
    // (unsafe_calls.cpp).
    std::optional<Place> left = std::nullopt;
    // Of a place waiting to be bound: unsafe code may hold the address of its
    // object (`Locals::kept`), so writes that owed no refinement may reach it.
    bool held = false;

    [[nodiscard]] bool is_deref() const {
        return pointer.has_value();
    }

    // Distinct members of one object are distinct storage, so a write to one
    // leaves the others alone. This is the only disjointness concluded here,
    // and it comes from Clang's resolved member identity (AGENTS.md storage
    // invariants): never from a type-based aliasing argument.
    // A symbolic step records only that some index was a term, not which one, so
    // a path alone does not tell `a[i]` from `a[j]`. Such a place is recognized
    // only when its index terms are supplied and are the same terms: without
    // them the entry is not this place, and the access forms its own.
    bool same_place(CXCursor object, const std::vector<PlaceStep>& projection,
                    const std::vector<Expr>* index_terms) const {
        if (tracks_initialization || is_deref() || clang_equalCursors(declaration, object) == 0 || path != projection) {
            return false;
        }
        if (!has_symbolic_step()) {
            return true;
        }
        return index_terms != nullptr && !index_value.empty() && bridge::same_terms(index_value, *index_terms);
    }

    // Whether the steps of this pointee place that select at a term select at
    // `index_terms`.
    [[nodiscard]] bool selected_at(const std::vector<Expr>& index_terms) const {
        return index_terms.size() <= index_value.size() &&
               bridge::same_terms(
                   {index_value.end() - static_cast<std::ptrdiff_t>(index_terms.size()), index_value.end()},
                   index_terms);
    }

    // Whether any step of this place's path is a symbolic element, which makes
    // the place undecided: which element it selects is not known here, so it is
    // never concluded disjoint from a sibling element.
    [[nodiscard]] bool has_symbolic_step() const {
        return std::ranges::any_of(path,
                                   [](const PlaceStep& step) { return step.kind == PlaceStep::Kind::SymbolicElement; });
    }

    // Whether this place and `other`, of one declaration, take different
    // members or different constant elements at some step of their paths,
    // which makes them distinct storage whichever element a symbolic step of
    // either selects: `this->items[i]` is never `this->size`, and `a[i].x` is
    // never `a[j].y` (C++ [intro.object]). Up to the step they diverge at, the
    // two paths walk one type, so a step of one is a step of the same kind of
    // the other. A symbolic step decides nothing: it may select any element,
    // the constant one beside it included (RFC 0014 §4).
    [[nodiscard]] bool diverges_from(const Local& other) const {
        const std::size_t shared = std::min(path.size(), other.path.size());
        for (std::size_t step = 0; step < shared; ++step) {
            if (path[step].kind == PlaceStep::Kind::SymbolicElement ||
                other.path[step].kind == PlaceStep::Kind::SymbolicElement) {
                continue;
            }
            if (path[step].index != other.path[step].index) {
                return true;
            }
        }
        return false;
    }

    // Whether a write to `other` reaches this place: `s` covers `s.x`, and
    // `s.x` covers neither `s.y` nor `s`.
    //
    // A dereference is covered only by a dereference of the same pointer
    // version. Two dereferences of *different* pointers are not concluded
    // disjoint here: that is decided by `may_alias`, which must assume they
    // overlap (RFC 0014 §4).
    [[nodiscard]] bool covered_by(const Local& other) const {
        if (is_deref() != other.is_deref()) {
            return false;
        }
        if (is_deref() && (pointer != other.pointer || pointer_version != other.pointer_version)) {
            return false;
        }
        if (!is_deref() && clang_equalCursors(declaration, other.declaration) == 0) {
            return false;
        }
        if (other.path.size() > path.size()) {
            return false;
        }
        return std::equal(other.path.begin(), other.path.end(), path.begin());
    }
};

// Unsafe code that ran, as a diagnostic names it: an unsafe block of the body,
// or a call that runs one, and for a call why it does.
struct UnsafeRun {
    std::string what;
    std::string why;
};

// The storage unsafe code may hold the address of, by the hash of what declares
// it: an object, or the elements alone of a container, from which C++ gives no
// way back to the object that owns them.
struct HeldStorage {
    std::unordered_set<unsigned> objects;
    std::unordered_set<unsigned> elements;

    [[nodiscard]] bool contains(unsigned declaration) const {
        return objects.contains(declaration) || elements.contains(declaration);
    }

    // Whether all that `other` holds of `declaration` is held here.
    [[nodiscard]] bool covers(const HeldStorage& other, unsigned declaration) const {
        return objects.contains(declaration) ||
               (!other.objects.contains(declaration) &&
                (elements.contains(declaration) || !other.elements.contains(declaration)));
    }

    [[nodiscard]] std::unordered_set<unsigned> declarations() const {
        std::unordered_set<unsigned> all = objects;
        all.insert(elements.begin(), elements.end());
        return all;
    }

    void add(const HeldStorage& other) {
        objects.insert(other.objects.begin(), other.objects.end());
        elements.insert(other.elements.begin(), other.elements.end());
    }

    void erase(unsigned declaration) {
        objects.erase(declaration);
        elements.erase(declaration);
    }
};

// The state of a path: the places it tracks, and what the unsafe code that ran
// on it may still do to them (unsafe.cpp).
struct Locals : std::vector<Local> {
    using std::vector<Local>::vector;

    // What a call handed to unsafe code, which may have kept the address: every
    // later run of unsafe code on the path reaches it (TRUST.md TCB-UNSAFE-002).
    HeldStorage kept;

    // The first unsafe code that ran on the path. From there on the path holds
    // none of the capabilities its contract stated: that code may have ended a
    // lifetime, released storage or moved a pointer's target, and nothing
    // checked that it did not (SPEC.md VERIFIED-043, UNSAFE-003, ARCHITECTURE.md
    // ARCH-UNSAFE-002). A loop that runs some is such a point for its every
    // iteration and for what follows it.
    std::optional<UnsafeRun> revoked;

    // STDOBL-024. Incoming exclusive handles whose contracts establish
    // storage validity when engaged. Each read still owes engagement.
    std::vector<std::pair<CXCursor, std::uint32_t>> readable_owners;

    // VERIFIED-049. Range formation confers no element access.
    std::vector<std::uint32_t> valid_ranges;

    // Calls that run unsafe code and stand inside the full-expression being
    // lowered, which C++ does not order against what else it evaluates: a read
    // of a place they reach may stand on either side of each, so every read is a
    // value of its own (SPEC.md EXPR-002, unsafe_calls.cpp).
    struct Unordered {
        UnsafeRun run;
        // The one whose operands C++ evaluates before any of them runs, where
        // there is one, and the state those operands are read in.
        CXCursor first = clang_getNullCursor();
        std::shared_ptr<const Locals> before;
        // Whether more of the full-expression is evaluated after the value in
        // hand, so whoever began this ends it.
        bool continues = false;
        bool several = false; // more than one such call
    };
    std::optional<Unordered> unordered;

    [[nodiscard]] bool evaluates_more() const {
        return unordered.has_value() && unordered->continues;
    }

    // The version each entry is at.
    [[nodiscard]] std::vector<std::uint32_t> versions() const {
        std::vector<std::uint32_t> held;
        held.reserve(size());
        for (const Local& entry : *this) {
            held.push_back(entry.version);
        }
        return held;
    }
};

// The place an access expression names: the object it is ultimately rooted in,
// and the path of projections taken into it.
//
// This is the one resolver for every access form. `s`, `s.x`, `s.x.y`, `a[1]`
// and `a[1].x` all walk the same chain, so a member of a member is an ordinary
// place rather than a special case, and no access form gets a resolution rule
// of its own (AGENTS.md storage invariants). Resolution is by Clang's member
// identity, so any spelling of one member is one place.
//
// The chain is walked outermost-first and the path is reversed at the end,
// because `s.x.y` is a member access `y` whose object is a member access `x`.
struct ResolvedAccess {
    CXCursor object = clang_getNullCursor();
    std::vector<PlaceStep> path;

    // Whether the access goes through a dereference of `object`, which must
    // hold a pointer. `*p`, `p->m` and `p[i]` all resolve this way, so one
    // capability rule and one read/write path serve all three.
    bool dereferenced = false;

    // The index expressions of the symbolic element steps in `path`, in the
    // order those steps appear. Each one owes a bounds obligation against its
    // array's extent, and the obligation is a proposition about values, so it
    // is proved by the kernel rather than tracked (RFC 0014 §10).
    std::vector<CXCursor> symbolic_indices;

    // Whether the access is rooted in the implicit object of the member
    // function it stands in: `this->x`, `(*this).x`, or `x` written alone
    // (SPEC.md CLASS-008). `this` is a pointer, but it is not a pointer the
    // body dereferences: it designates the object the function was called on,
    // which is the receiver's own storage, so no capability is owed to reach it.
    bool receiver = false;

    // The declaration the place is rooted in: the one `object` names, or for
    // the implicit object the canonical declaration of its class.
    CXCursor declaration = clang_getNullCursor();

    // Whether the first step is a subscript on the pointer itself, `p[i]`, which
    // selects one of the objects the pointer reaches, rather than a step into
    // the one object `*p` designates.
    bool indexes_region = false;

    // Whether some step selects an element of a std::array.
    bool library_array = false;

    // The data member selected last, or none.
    CXCursor field = clang_getNullCursor();

    // For each step, the number of elements of the array it selects one of, or
    // nothing where its type states none.
    std::vector<std::optional<std::uint64_t>> extents = {};
};

namespace bridge {
// What libclang reports, read one way (cursors.cpp): a string, the location a
// diagnostic names, a cursor's children, the data members of a record type in
// declaration order, whether a record type has any base subobject, which bases
// it holds the members of and where each base member stands among them, the
// object a downcast converts and whether its most-derived type is known
// (base_subobjects.cpp), an expression without the parentheses and
// implicit nodes around it, and the name a parameter is shown by: an element
// of an expanded function parameter pack, one of the parameters sharing the
// pack's name, is shown as C++26 indexes a pack, `values...[1]` (SPEC.md G.9),
// and the scope a declaration is declared in, seen through the `extern "C"`
// and `extern "C++"` blocks that declare into the scope enclosing them.
//
// The children `children_of` gives are a cursor's own: what a statement or an
// expression evaluates, what a declaration declares and is initialized by, and
// the names it refers to. An expression that stands in a type, a qualifier or a
// template argument list written there is not among them, as the `x` of
// `static_cast<decltype(x)>(y)`, `decltype(x)::b` and `Pick<sizeof(x), int> n`
// (SPEC.md EXPR-031). A scan that asks what the text names, evaluated or not,
// reads every child libclang shows, by `written_children_of`.
std::string take(CXString value);
source::SourceLocation presumed_location(CXSourceLocation location);
std::optional<std::size_t> main_file_offset(CXSourceLocation location);
std::vector<CXCursor> children_of(CXCursor cursor);
std::vector<CXCursor> written_children_of(CXCursor cursor);
// The members a class declares, those of an implicit specialization of a class
// template read from its pattern, and the member functions, constructors and
// destructor a class has, those C++ declares for it included (cursors.cpp).
std::vector<CXCursor> class_members(CXCursor definition);
std::vector<CXCursor> record_methods(CXType record);
std::vector<CXCursor> record_fields(CXType record);
std::string field_spelling(CXType record, const std::vector<CXCursor>& fields, std::size_t index);
bool record_has_base(CXType record);
std::expected<std::vector<CXType>, std::string> base_decomposition(CXType record);
std::vector<CXType> decomposed_bases(CXType record);
std::optional<std::vector<std::size_t>> base_positions(CXType to, CXType from);
bool base_upcast(CXType to, CXType from);
bool derives_from_class(CXType derived, CXType base);
std::optional<CXCursor> upcast_operand(CXCursor cursor);
std::optional<CXCursor> handed_upcast(CXCursor argument);
std::optional<CXCursor> downcast_operand(CXCursor cast);
CXCursor beneath_upcasts(CXCursor operand);
CXCursor handed_object(CXCursor argument);
bool most_derived_object(CXCursor origin);
// The original pointer parameter of a field access through a checked
// sequence of base conversions. This supplies no dereference capability.
std::optional<CXCursor> base_pointer_origin(CXCursor cursor);
// A type_info comparison or a dynamic pointer cast tested against nullptr.
std::optional<bool> type_identity_comparison(CXCursor cursor);
std::optional<CXCursor> downcast_origin(CXCursor cast);
// The operand of an implicit node: one Clang adds around an expression where the
// text writes nothing, for a conversion, the binding of a temporary or the end of
// a full-expression, or where C++20 rewrites a comparison. A construct libclang
// does not expose, as `decltype(x)()` or `va_arg(p, int)`, is no such node, and
// what it holds is not its value; `enclosed_operand` sees through a pair of
// parentheses as well, and `strip_parens` through all of either.
std::optional<CXCursor> implicit_operand(CXCursor cursor);
std::optional<CXCursor> enclosed_operand(CXCursor cursor);
CXCursor strip_parens(CXCursor cursor);
// The expression a cast the text writes converts, which stands after its type.
std::optional<CXCursor> cast_operand(CXCursor cast);
// Whether `cursor` is `T()` of a scalar type `T`, whose value is the zero of its
// type as that of `T{}` is ([dcl.init]). libclang exposes no kind of it and shows
// only what its type is written with, `x` of `decltype(x)()`.
bool value_initialization(CXCursor cursor);
// Whether `location` is where its text is written, not inside a macro's
// expansion, whose tokens the written text does not show and where one position
// may stand for several statements.
bool written_here(CXSourceLocation location);
std::string parameter_spelling(CXCursor parameter);
CXCursor enclosing_scope(CXCursor cursor);

// The body lowering's own, to which bridge.cpp forwards; each is documented
// where it is defined.
Type convert_type(CXType type, unsigned depth = 0, ReferenceModel references = ReferenceModel::Opaque,
                  const RefinementScope* known = nullptr, DestructorModel destructors = DestructorModel::Refused);
bool same_modeled_value(const Type& outer, const Type& inner);
std::string qualified_name_of(CXCursor cursor);
Expr unsupported_expression(CXCursor cursor, std::string reason);
source::ParameterPassing passing_of(CXType written);
CXCursor designated_object(CXCursor expression);
std::optional<ResolvedAccess> resolve_access(CXCursor cursor);
std::optional<std::size_t> local_scalar_target(const Locals& state, CXCursor declaration);
std::vector<Expr> index_terms(const ResolvedAccess& access, const Signature& signature, const Locals& locals);
std::optional<std::size_t> find_binding(const Locals& locals, CXCursor declaration,
                                        const std::vector<PlaceStep>& path = {},
                                        const std::vector<Expr>* index_terms = nullptr);
std::optional<std::string> stale_borrow(const Locals& locals, std::size_t binding);
Place place_of(const Locals& locals, std::size_t entry);
Expr read_place(const Locals& locals, std::size_t entry, CXCursor at);
Place anonymous_place(std::string spelling);
} // namespace bridge

} // namespace cppl::clangbridge::detail
