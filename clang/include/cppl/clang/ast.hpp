#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <variant>
#include <vector>

namespace cppl::clangbridge {

// A narrow, typed mirror of the semantic facts CPPL needs from Clang.
//
// Everything here is a *resolved* fact: types are canonical, calls name the
// overload Clang selected, and references name the declaration Clang bound.
// Nothing in this layer is recovered from source text, and no Clang data
// structure or pointer escapes it (ARCHITECTURE.md 11).

enum class TypeKind : std::uint8_t {
    Int,
    Bool,
    Proposition,
    Value,
    Void,
    // `float` or `double` on a target whose floating types the verifier models
    // exactly (SPEC.md FLOAT-004): IEC 559 binary32 or binary64, by `width`.
    Float,
    Unsupported,
};

// A refinement the written type named, with the values its indices were applied
// at (SPEC.md 17, 18). Clang canonicalizes a refinement to its base type, which
// is exactly right for the runtime program and wrong for verification, so the
// name the author wrote is recorded here beside the canonical facts.
struct Refinement {
    std::string name;
    std::vector<source::RefinementIndex> arguments;
    std::string identity = {};
    std::vector<source::BoundIndex> bindings = {};

    friend bool operator==(const Refinement&, const Refinement&) = default;
};

// One enumerator, as Clang resolved it. Enumerators sharing a value are aliases
// naming one logical case; all are kept so a diagnostic can name the one an
// author wrote.
struct Enumerator {
    std::string name;
    std::int64_t value = 0;

    friend bool operator==(const Enumerator&, const Enumerator&) = default;
};

// The resolved identity of a C++ representation whose proof-visible states a
// decomposition provider may model (SPEC.md 20.1, 20.4).
//
// `identity` is the declaration's USR, so a provider selects on resolved
// semantic identity rather than on a spelling: aliases, qualified names and
// template specializations that resolve to one declaration share it.
struct Representation {
    std::string identity = {};
    std::string name; // qualified name, for diagnostics only
    std::vector<Enumerator> enumerators;
    source::RepresentationKind kind = source::RepresentationKind::None;
    std::vector<source::Component> components;
    std::string rejection;

    // A partial record value can omit fields. Its components keep the
    // order of the remaining declarations (STORAGE-002, CLASS-015).
    std::vector<std::size_t> omitted_fields;
    [[nodiscard]] std::optional<std::size_t> field_component(std::optional<std::uint32_t> ordinal) const {
        if (!ordinal)
            return std::nullopt;
        std::size_t position = *ordinal;
        for (const auto omitted : omitted_fields) {
            if (omitted == *ordinal)
                return std::nullopt;
            if (omitted < *ordinal)
                --position;
        }
        return position;
    }

    friend bool operator==(const Representation& lhs, const Representation& rhs) {
        return lhs.identity == rhs.identity;
    }
};

struct Type {
    TypeKind kind = TypeKind::Unsupported;
    std::uint16_t width = 0; // value bits, for Int
    bool is_signed = true;
    std::string spelling;

    // Outermost refinement first. Empty for an ordinary C++ type.
    std::vector<Refinement> refinements;

    // A scoped enum has exactly its fixed underlying type's value set, so the
    // representation records what the named states are without narrowing the
    // value set to them.
    Representation representation;
    std::vector<Type> projections;

    // For the storage of a bit-field narrower than its declared type, its
    // width; otherwise 0 (SPEC.md DECLCOVER-011). The type is still the
    // declared one to everything that compares modeled values here, and is
    // verified as the integer of that width and the declared signedness: a
    // read of it is widened to the declared type, and a store reaches it only
    // through a conversion owing that the bit-field holds the value
    // (bit_fields.cpp).
    std::uint16_t bit_width = 0;

    friend bool operator==(const Type&, const Type&) = default;
};

enum class BinaryOp : std::uint8_t {
    Add,
    Sub,
    Mul,
    Div, // C++ `/`: truncating quotient
    Rem, // C++ `%`: remainder of the truncating quotient
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,        // C++ `&&` between Boolean operands
    Or,         // C++ `||` between Boolean operands
    ShiftLeft,  // C++ `<<` on integers; the count keeps its own promoted type
    ShiftRight, // C++ `>>` on integers
    BitAnd,     // C++ `&` on integers of one common type
    BitOr,      // C++ `|`
    BitXor,     // C++ `^`; `~x` is `x ^ ~0` at the promoted type
    // What `__builtin_add_overflow`, `__builtin_sub_overflow` and
    // `__builtin_mul_overflow` store, the exact result reduced modulo 2^width
    // into the operands' type, and what they return, whether the exact result
    // is not a value of that type (SPEC.md ARITH-015).
    AddWrapping,
    SubWrapping,
    MulWrapping,
    AddOverflows,
    SubOverflows,
    MulOverflows,
    Unsupported,
};

struct Expr;

struct ParameterRef {
    std::uint32_t index = 0;
    std::string name;
};

struct IntLiteral {
    std::int64_t value = 0;
};

struct CallEffect {
    std::uint32_t argument = 0;
    std::uint32_t version = 0;
    Type declared;
};

struct Call {
    std::string callee_usr;
    std::string callee_name;
    std::vector<Expr> arguments;
    std::vector<CallEffect> effects = {};

    // A standard-library operation whose meaning is a trusted library summary
    // (SPEC.md STDMODEL-013, RFC 0020 §6). `callee_usr` then names the summary,
    // not a declaration Clang resolved: the library's own body is never read.
    std::optional<source::LibraryCall> library = std::nullopt;

    // A validation expression, `validate<R>(e)` (SPEC.md RUNTIMECHECK-018): the
    // identity of the refinement R whose predicate the program tests its one
    // argument against at run time. `callee_usr` then names R's predicate probe,
    // a declaration the projector generated, which is never a function of the
    // program.
    std::optional<std::string> validation = std::nullopt;
    // The probe name in the analysis buffer. Two distinct calls can share
    // the same presumed location under #line (RUNTIMECHECK-014).
    source::ByteSpan validation_span = {};

    // The default argument this call stands in, when it stands in one a call
    // relies on: the parameter and the function whose default it is, as a
    // diagnostic names them. It is evaluated where that call stands, exactly
    // as if written there (SPEC.md R.16), so it changes nothing about what is
    // verified; it only says where a call nobody wrote at the call comes from.
    std::string default_argument = {};

    // A call whose target is decided by dynamic dispatch (SPEC.md CLASS-006,
    // CLASS-016): every override of the function it names that the call may
    // run instead, transitively, by Clang's USR. The call is verified from
    // the named function's contract, which holds of each of these only
    // because each was checked substitutable for the function it overrides.
    // Empty for a call whose target is statically determined.
    std::vector<std::string> dispatch = {};
    // A proof-only membership test of a resolved indexed refinement. Its
    // arguments are the actual indices, then the value; this is not a call
    // to C++ or a RUNTIME-CHECKED validation.
    std::optional<std::string> formal_membership = std::nullopt;
    // With this flag the final two arguments are operands of Eq at the same
    // family application, and membership of both is an owed requirement.
    bool dependent_equality = false;
};

struct Binary {
    BinaryOp op = BinaryOp::Unsupported;
    std::vector<Expr> operands;
};

struct Negation {
    std::vector<Expr> operands;
};

// Arithmetic negation, `-x`, of an integer operand C++ has already promoted:
// the promotion is the operand's own conversion, and the enclosing `Expr` has
// the promoted type (SPEC.md ARITH-006).
struct Minus {
    std::vector<Expr> operands; // one
};

// A conversion between two modeled integer types that Clang resolved: an
// integral promotion, a usual arithmetic conversion, the conversion of an
// initializer, an assignment, an argument or a returned value, or an explicit
// cast. The operand is converted to the type of the enclosing `Expr`. Nothing
// here decides which conversion C++ performs; this records the one Clang put
// in the program (SPEC.md ARITH-008).
struct Conversion {
    std::vector<Expr> operands; // one
    bool written = false;       // an explicit cast rather than an implicit conversion
    // A value stored into a bit-field, the enclosing `Expr`'s type being the
    // bit-field's storage: C++ gives the bit-field an implementation-defined
    // value where it cannot represent the one stored ([expr.ass], [dcl.init]),
    // so each evaluation owes that it can, whatever its signedness (SPEC.md
    // ARITH-008, DECLCOVER-011).
    bool stored = false;
    // An integer cast to an unscoped enumeration without a fixed underlying
    // type, the enclosing `Expr`'s type being the integer type of its values:
    // C++ leaves the cast undefined for any other value ([expr.static.cast],
    // [dcl.enum]), so each evaluation owes that it is one of them, whatever
    // the signedness (SPEC.md ARITH-008, DECLCOVER-007).
    bool enumerated = false;
};
struct Projection {
    std::uint32_t index = 0;
    std::vector<Expr> operands; // one subject, signature supplied by its type
};

// One element of an array value, selected at a term rather than a constant
// (FOUNDATIONS.md 45). Forming it proves nothing about the index: the
// `index < extent` obligation is owed separately, by the same `ElementBound` a
// tracked subscript owes (SPEC.md STORAGE-005).
struct Element {
    std::vector<Expr> operands; // subject, index
};

// A value of a record or array type assembled from the values its members hold
// where it is read: one operand per component of the enclosing `Expr`'s type, in
// component order, a member that is itself a record or an array being an
// `Aggregate` of its own. The bridge forms one only for an object it tracks as
// one place per scalar leaf, from every one of those places, or for the object a
// braced list initializes, from the version each of its members is bound to, so
// nothing about the object is left out (TRUST.md TCB-AGGREGATE-001).
struct Aggregate {
    std::vector<Expr> operands; // one per component, in order
};

struct FormalEquality {
    Type operand_type;
    std::vector<Expr> operands;
};
struct Universal {
    std::vector<Type> binders;
    std::vector<Expr> body;
};
// `exists (binders) { body }` (SPEC.md 9): the same shape as a universal, kept a
// distinct node so that nothing reads one as the other.
struct Existential {
    std::vector<Type> binders;
    std::vector<Expr> body;
};
struct Implication {
    std::vector<Expr> operands;
};
struct Connective {
    enum class Kind : std::uint8_t { Conjunction, Disjunction, Equivalence };
    Kind kind = Kind::Conjunction;
    std::vector<Expr> operands;
};
struct Conditional {
    std::vector<Expr> operands;
}; // condition, true return, false return

// One step into a place: a data member, or an array element. Numbered the way
// the representation's components are, so a component index and a field index
// denote the same member.
//
// `SymbolicElement` carries `symbol` instead of `index`: an element whose index
// is a term rather than a constant. Two symbolic elements are disjoint only
// when their index terms are proved unequal, never merely because the symbols
// differ (RFC 0014 §4).
struct PlaceStep {
    enum class Kind : std::uint8_t { Field, Element, SymbolicElement };

    Kind kind = Kind::Field;
    std::uint32_t index = 0;
    std::uint32_t symbol = 0;

    friend bool operator==(const PlaceStep&, const PlaceStep&) = default;
};

// Which storage a place is rooted in: a local of this body, the referent a
// by-reference parameter designates, or the pointee a pointer designates.
//
// `Deref` is the one root that crosses from a value to a place, and the only
// one requiring a capability to form (RFC 0014 §1). It is identified by the
// pointer's place and the version whose value it dereferences, so `*p` before
// and after a write to `p` are different places.
struct PlaceRoot {
    enum class Kind : std::uint8_t { Local, Parameter, Deref };

    Kind kind = Kind::Local;
    std::uint32_t id = 0;
    std::uint32_t version = 0;

    friend bool operator==(const PlaceRoot&, const PlaceRoot&) = default;
};

// A place designating C++ storage (SPEC.md 12.10, RFC 0014 §1): a root plus a
// path of projections into it, so `s.a.b` is an ordinary place rather than a
// special case. Identity is structural and comes from Clang's resolution,
// never from the spelling, which is carried for diagnostics only.
struct Place {
    PlaceRoot root;
    std::vector<PlaceStep> path;
    std::string spelling;

    friend bool operator==(const Place& lhs, const Place& rhs) {
        return lhs.root == rhs.root && lhs.path == rhs.path;
    }
};

// A subscript index that must lie within its array's extent (SPEC.md 12.10).
// Both sides are values, so the kernel proves it; only the capability part of
// an access is tracked contextually (RFC 0014 §10).
//
// The extent is a term rather than a count. A constant extent canonicalizes to
// a literal, but a dependent one -- `T(&)[N]` under a template, or the `n` of
// `readable(p, n)` -- denotes a value no integer is available for until the
// specialization exists, and enumerating elements to recover it is exactly what
// a symbolic extent cannot do (SPEC.md STORAGE-005, TEMPLATE-001).
struct ElementBound {
    // One element count, empty only while malformed. A vector because `Expr` is
    // incomplete here, the same reason `Capability::extent` is one.
    std::vector<Expr> extent;
    std::vector<Expr> operands; // index, body
};

// A memory capability a specification states: `readable(p)` / `writable(p, n)`
// (SPEC.md 12.10). It is resolved here so Clang owns its operands' C++ meaning,
// and it is carried apart from `Expr` because it is not a proposition the
// kernel ever sees (RFC 0014 §10).
struct Capability {
    enum class Kind : std::uint8_t { Readable, Writable, ValidRange };

    Kind kind = Kind::Readable;

    // The place holding the pointer whose pointee the capability describes. The
    // capability names the storage that pointer designates; it says nothing
    // about the pointer's own value, and non-nullness never establishes it
    // (SPEC.md VERIFIED-037).
    Place pointer;

    // The element count of the sized form. Empty abbreviates one object.
    std::vector<Expr> extent;

    // Stated as `p == nullptr || writable(p)`: held only where `p` is not null
    // (SPEC.md VERIFIED-046).
    bool nullable = false;

    source::SourceLocation location;
};

// The logical version of a place a write establishes, whatever syntax wrote it.
// `operands` are the value the version denotes and the rest of the body under
// it. Versions belong to the storage Clang resolved, never to a spelling, and
// they exist only in the verification model: the runtime statements are
// untouched.
struct PlaceVersion {
    std::uint32_t version = 0;
    Place place;
    std::vector<Expr> operands; // value, body

    // The type the place was declared with. The value's own type is the erased
    // one; this keeps what was declared, so a refinement the declaration named
    // is still known where the value enters it (SPEC.md 17.2).
    Type declared;
};

// A read of the version of a place that is current at this point.
struct PlaceRef {
    std::uint32_t version = 0;
    Place place;
};

// A loop, entered with its carried locals at their current versions.
//
// Each local the loop writes is carried: at the head it takes a fresh version,
// `heads`, which denotes whatever value it holds when an iteration begins.
// `operands` are each carried local's value on entry, then each invariant read
// at the head, then what happens from the head on: a conditional on the loop
// condition whose true arm is one iteration and whose false arm is what follows
// the loop. An iteration ends in an Iterate, a return, or a `break` into what
// follows the loop.
struct Loop {
    std::uint32_t loop = 0;
    std::vector<std::uint32_t> heads;
    std::vector<Place> places;
    std::uint32_t invariants = 0;
    std::uint32_t measures = 0; // 0 or 1: a `decreases` measure
    std::vector<Expr> operands; // entry values, invariants, measures, head
};

// The end of one iteration of `loop`: the value each carried local holds when
// the next iteration begins, in the loop's carried order.
struct Iterate {
    std::uint32_t loop = 0;
    std::vector<Expr> operands;
};

// The end of a path the source claims cannot be taken: the projector's block
// for `contradiction evidence;`, read where the statement stood (SPEC.md
// VERIFIED-023). `marker` names the block and `operands` are the evidence's
// arguments, each read at the versions current there. Nothing after it on the
// path is lowered, because the claim is that nothing after it is reached.
struct PathContradiction {
    std::string marker;
    std::vector<Expr> operands;
};

// The projector's block for a case split on a runtime path, read where the
// statement stood (SPEC.md CASE-017). `operands` are the subject, read at the
// versions current there, then the label of each arm that has an expression
// for one, then each arm's continuation of the path in written order. Which
// case an arm denotes is not decided here: the bridge knows the resolved C++
// and nothing about the representation's states.
struct CaseSplit {
    struct Arm {
        // The position among `operands` of this arm's label, when it has one
        // that is an expression rather than a name the representation reserves.
        std::optional<std::uint32_t> label;
        std::uint32_t binders = 0;
    };
    std::string marker;
    std::vector<Arm> arms;
    std::vector<Expr> operands; // subject, labels, one continuation per arm
};

// An unsafe block on this path (SPEC.md 26), read from the marker the projector
// put just inside its `{`. Its statements are not lowered: they run as
// ordinary C++ and nothing about what they compute is known. `operands` holds
// the rest of the path after the block, under fresh versions of every place the
// block may have written, so no fact from before it survives about them.
struct UnsafeRegion {
    std::string marker;
    std::vector<Expr> operands; // continuation
};

// A binder of an arm of a case split on a runtime path: the value the arm's
// case exposes, never storage. `type` of the enclosing `Expr` is the type Clang
// resolved for the binder's declaration; which value it names is the
// representation's to say.
struct CaseBinder {
    std::string marker;
    std::uint32_t arm = 0;
    std::uint32_t index = 0;
};

// A construct Clang resolved but CPPL does not model. Carrying the reason
// keeps the failure explainable instead of silently dropping the expression.
// Completion carries the value and the parameter values in the post-state.
struct ReturnState {
    std::vector<Expr> operands; // result, then each parameter
};

// Possible alias mutation: bind a fresh value without inheriting old facts.
// The place is named so a diagnostic can say which storage went stale.
struct UnknownVersion {
    std::uint32_t version = 0;
    Place place;
    Type value_type;
    std::vector<Expr> operands; // continuation

    // Whether the fresh value is still known to inhabit `value_type`.
    //
    // A havoc inherits no fact, which is right wherever the new value could
    // have come from outside this body. Where the storage is a local the body
    // never let escape, every write that could have reached it was modeled
    // here and owed the place's refinement, so the value is unknown *within*
    // that type rather than unknown outright.
    bool confined = false;
};

// `throw e;` on a verified path (SPEC.md 33, Annex K.1): the path ends by an
// exception rather than a normal return. `operands` holds the thrown value
// when it is one the bridge models; it is empty for an object of a standard
// exception class built from a string literal, whose construction reads and
// writes nothing a claim states.
struct ExceptionalExit {
    std::vector<Expr> operands;
};

// A site of a statement that may end it by an exception, as Clang resolved
// and declared it (Function::ExposedCall): `callee_usr` names the function a
// call there runs, and is empty where none is named, which no fixpoint shows
// not to throw; `construct` names what runs there where it is no call.
struct ThrowingSite {
    std::string callee_usr;
    std::string callee;
    std::string construct;
    source::SourceLocation location;
};

// A statement of a verified body that may end by an exception while a local
// whose destructor the body runs is alive (SPEC.md K.2, CLASS-005, EXCEPT-001;
// RFC 0031 MSP-020, MSP-022): two continuations. `operands` are the normal
// one, the statement as it completes and what follows it, and the exceptional
// one: each place the statement may have written before the exception, under a
// version that inherits no fact, then the destructor of each local alive
// there, the latest declared first, then the exception leaving the function.
// Elaboration keeps only the normal continuation where every site is a call
// of a function shown not to end by an exception.
//
// OperandOrder represents a choice C++ leaves open, with no throwing sites.
// the second continuation evaluates one operand of a full-expression before the
// calls beside it and ends there (SPEC.md EXPR-002, clang/src/operand_orders.cpp).
struct ExceptionalEdge {
    enum class Kind : std::uint8_t { Exception, OperandOrder };
    std::vector<ThrowingSite> sites;
    std::vector<Expr> operands; // normal continuation, alternative continuation
    Kind kind = Kind::Exception;
};

struct Unsupported {
    std::string reason;
};

// An operation on `float` or `double`, read as IEC 559 gives it (SPEC.md 30,
// RFC 0030). Kept apart from the integer nodes so that nothing stated of a
// machine integer is ever applied to a floating value: each consumer that
// gives this node a meaning names it.
enum class FloatOperation : std::uint8_t {
    Literal, // `bits`, the IEEE 754 interchange encoding of the expression's type
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    FromInteger, // an integer operand rounded into the expression's floating type
    Truncate,    // a floating operand truncated into the expression's integer type
    Convert,     // a floating operand rounded into the expression's floating type
};

struct Floating {
    FloatOperation op = FloatOperation::Literal;
    std::uint64_t bits = 0;
    std::vector<Expr> operands;
};

// A read of a local declared without an initializer, where the path does not
// know it has been assigned: the value read, and whether the local has been
// assigned, which every evaluation of the read owes (SPEC.md
// DEFINEDBEHAVIOR-010, STORAGE-004). The flag is a value the path tracks; a
// loop carries it as it carries the local.
struct InitializedRead {
    std::vector<Expr> operands; // whether assigned, value
    // What owes the flag: a read of a local; a read of a member of the object
    // a constructor constructs; a read of a member a constructor left
    // indeterminate; a constructor's normal return, of a member its
    // construction initializes (SPEC.md CONTRACT-011); the destructor a
    // local's lifetime ends with, handed each of its members (CLASS-005); a
    // read of a parameter its function assigns for its caller; that
    // function's normal return, of such a parameter; or a call handed a
    // local by reference that is not shown to assign it (VERIFIED-041).
    enum class Site : std::uint8_t { Local, Member, Constructed, Return, Destroyed, Parameter, Assigned, Handed };
    Site site = Site::Local;
};

// `old(e)` in a postcondition: `e`, read in the function's entry state
// (SPEC.md 11.4). The projector writes the form for Clang as a call of a
// function it declares, `$ol(e)`, which the bridge reads back as this
// (frontend/src/entry_values.cpp, clang/src/entry_values.cpp).
struct EntryValue {
    std::vector<Expr> operands; // the expression snapshotted
};

struct Expr {
    Type type;
    source::SourceLocation location;
    std::variant<ParameterRef, IntLiteral, Call, Binary, Negation, Conditional, PlaceVersion, PlaceRef, Loop, Iterate,
                 Projection, Element, FormalEquality, Universal, Implication, Connective, ReturnState, UnknownVersion,
                 ElementBound, PathContradiction, CaseSplit, CaseBinder, UnsafeRegion, Minus, Conversion, Aggregate,
                 ExceptionalExit, ExceptionalEdge, Unsupported, Existential, InitializedRead, EntryValue, Floating>
        node;
};

struct Parameter {
    std::string name;
    Type type;
    source::ParameterPassing passing = source::ParameterPassing::Value;
};

// One template argument of a specialization, as Clang resolved it.
//
// The argument is kept in the form Clang gives it -- an integral value or a
// canonical type spelling -- so that two specializations are compared by what
// they were instantiated at rather than by how the use site spelled it
// (SPEC.md 43, formal identity is semantic rather than spelling-only). A pack
// is kept as the list of its elements Clang prints for the specialization,
// `<unsigned int, int>`, which libclang offers in no other form (SPEC.md G.9).
// A member function's are its class's: the name of the class specialization
// it was instantiated with, `Enclosing`. Those of a specialization of a
// function template end with the name of the function whose body names the
// contract instantiated with it, `Enclosing` again: what Clang prints for two
// specializations can be alike, an integral argument without its type or the
// one spelling of two local classes (SPEC.md TEMPLATE-003).
struct TemplateArgument {
    enum class Kind : std::uint8_t { Integral, Type, Pack, Other, Enclosing };

    Kind kind = Kind::Other;
    long long integral = 0;
    std::string spelling;

    friend bool operator==(const TemplateArgument&, const TemplateArgument&) = default;
};

struct Function {
    // The name this parse gives the declaration, and every call, override
    // and contract that refers to it: Clang's USR while one declaration of
    // the unit carries it, and for each further one the USR with the symbol
    // it is linked as, or with its place among them where it is linked as
    // none (clang/src/symbols.hpp, SPEC.md TEMPLATE-003, DECLCOVER-016).
    std::string usr;
    std::string name;
    std::string qualified_name;
    std::vector<Parameter> parameters;
    Type result;
    source::SourceLocation location;
    bool has_body = false;
    std::size_t analysis_offset = 0;

    // Whether Clang gives the function external linkage: one entity across
    // every translation unit that declares it. A function with internal
    // linkage is a different entity in each unit even where its USR is spelled
    // the same, so no other unit's proof can describe it (SPEC.md TUBOUND-004).
    bool external_linkage = false;

    // The symbol that defines the function in a native object, as Clang
    // mangles it for the unit's target, platform prefix included; empty for a
    // function with no external linkage. A verification interface binds the
    // record of the function's contract to the object defining this symbol
    // (SPEC.md BIND-001), and the producing compile checks that its object
    // defines it before writing the record.
    std::string linkage_name;
    // Whether every unit using the function may define it, and a link keeps
    // any one definition: an inline function, explicitly or implicitly (one
    // defined in its class, a constexpr one), or an instantiation of a
    // template, implicit or explicit. An explicit specialization not declared
    // inline is an ordinary definition. Its definition is in a COMDAT section
    // of a COFF object, and weak in an ELF or Mach-O one, and no record of its
    // contract is written (SPEC.md BIND-001).
    bool vague_linkage = false;

    // The primary template this is a specialization of, empty when this is an
    // ordinary function. Clang's USR for a specialization embeds its template
    // arguments, and where it prints two alike the bridge names each apart,
    // so `usr` distinguishes `f<4>` from `f<5>` and the proof identity that
    // keys every obligation separates them (SPEC.md TEMPLATE-003).
    std::string primary_usr;

    // The arguments this specialization was instantiated at. Used to pair a
    // specialization with the instantiation of its own contract probes, so the
    // proposition checked is the one the author wrote for these arguments
    // (SPEC.md TEMPLATE-001).
    std::vector<TemplateArgument> template_arguments;

    // A resolved return expression or a finite conditional return tree.
    std::optional<Expr> returned_value;

    // When this probe states memory capabilities rather than a value, the
    // capabilities it states. A capability is not an `Expr`: it must not reach
    // the kernel's proposition language, so it leaves the bridge by its own
    // channel (RFC 0014 §10). A probe sets these or `returned_value`, never
    // both. A clause may state several, because a contract has one `expects`.
    std::vector<Capability> capabilities;

    // Why the body could not be reduced to a returned expression, when it
    // could not. Exactly one of returned_value / capabilities / body_rejection
    // is set for a function that has a body.
    std::optional<std::string> body_rejection;

    // The first write the body of a function no one executes here would make,
    // when it makes one. A Law's or a proof's proposition is the body of the
    // function the projector names after it, and a proposition writes nothing,
    // so one whose proposition would is refused by that write (SPEC.md
    // DOMAIN-004).
    std::optional<std::string> written_effect;

    // Why the body may hold state that outlives each call, when it may: the
    // thread-local local it declares. A pure function's value is then not
    // one of its arguments alone (SPEC.md PURE-002, CONSTRUCT-107).
    std::optional<std::string> hidden_state;

    // Why this member function, marked verified, is not one this
    // implementation verifies, when it is not: a virtual function that may
    // write its object, a member of a class template, a contract stated
    // outside the class, or an implicit object whose class is not modeled
    // (SPEC.md CLASS-014, CLASS-015, CLASS-018). Its
    // body is not lowered, and elaboration refuses it by name.
    std::optional<std::string> member_rejection;

    // What Clang resolved about a virtual member function's dispatch (SPEC.md
    // CONTRACT-014, CLASS-016): the functions it directly overrides, by USR,
    // and whether it is abstract -- pure virtual and defined nowhere in this
    // unit, so its contract describes its overrides and no body of its own --
    // and how many of `parameters`, first, are its implicit object's leaves.
    // Absent for a function that is not virtual.
    struct Dispatch {
        bool abstract = false;
        std::vector<std::string> overridden;
        std::size_t receiver = 0;
        // One entry per directly overridden method, in the same order.
        // Positions of its receiver leaves in this method's receiver. An
        // absent entry means Clang's modeled subobject could not be embedded.
        std::vector<std::optional<std::vector<std::size_t>>> receiver_maps = {};
    };
    std::optional<Dispatch> dispatch;

    // A constructor (SPEC.md CONTRACT-011, CLASS-004): how many of
    // `parameters`, first, are the leaves of the object it constructs. They
    // hold no value when it is entered, so none is supposed to satisfy its
    // refinement there and its precondition may not read one. Absent for any
    // other function.
    std::optional<std::size_t> constructed;

    // Each member of the implicit object whose type states a refinement of
    // the whole, outermost first: an `Aggregate` of the `ParameterRef`s of its
    // leaves, at that member's type. Its validity is part of the contract, as a
    // refined leaf's is: supposed at entry and owed by every caller there,
    // owed at every normal return and supposed by every caller after it
    // (SPEC.md REFINE-055, REFINEOBL-007; TRUST.md TCB-AGGREGATE-006).
    std::vector<Expr> object_premises;

    // For a destructor, how many of `parameters`, first, are the leaves of the
    // object it destroys. They hold their values when it is entered, and its
    // object's lifetime has ended where it returns, so its postcondition reads
    // them only as `old(...)` (SPEC.md CONTRACT-012). Absent for any other
    // function.
    std::optional<std::size_t> destructed;

    // Each call this body makes while a local whose destructor it runs is
    // alive, or inside a `try` block, to a function not declared not to
    // throw, that no exceptional continuation models. An exception ending
    // such a call would run that destructor as it leaves the local's scope,
    // where nothing shows the destructor's precondition holds or that the
    // members it is handed hold values, or enter a handler from a state
    // nothing lowered, so each callee must be shown not to throw (SPEC.md
    // CLASS-005, Annex K.3, TRUST.md TCB-EXCEPT-003). `local` is empty where
    // no such local is alive, and `try_line` is 0 outside a `try` block.
    struct ExposedCall {
        std::string callee_usr;
        std::string callee;
        std::string local;
        source::SourceLocation location;
        // What runs there, where it is no call: a `throw`, a range-based
        // `for`, an object's construction. Empty for a call.
        std::string construct = {};
        std::uint32_t try_line = 0;
        // What may already be initialized there and no modeled lifetime holds
        // yet, whose destructor the program provides and the exception would
        // run: "parameter 'p' of 'f'", an object passed by value, where this is
        // another argument of the same call (SPEC.md CLASS-020), or a part of
        // an aggregate, where this is a later part's initializer (SPEC.md
        // CLASS-005).
        std::string initialized = {};
    };
    std::vector<ExposedCall> exposed_calls;

    // What may end an unsafe block of this body by an exception, where the
    // function is not declared not to throw: each call to a function not
    // declared not to throw, whose `callee_usr` is empty when no function is
    // named, and each construct the block runs that is not read as unable to
    // throw. That code is not lowered, so the unit's fixpoint over which
    // functions may end by an exception reads it from here (SPEC.md
    // EXCEPT-001, TRUST.md TCB-EXCEPT-003). `local` is empty.
    std::vector<ExposedCall> unsafe_throwing;

    // Every site of this body, outside its unsafe blocks, that may end it by
    // an exception, as Clang resolved the program: a `throw`, a `new`, and a
    // call of a function not declared not to throw, a standard-library
    // operation's included, whatever summary models its value. For a
    // constructor, its mem-initializers too. The unit's fixpoint over which
    // functions may end by an exception reads them, so a function is shown
    // not to throw only where each of these is (SPEC.md EXCEPT-001,
    // EXCEPTCONCUR-002, TRUST.md TCB-EXCEPT-002). `local` is empty.
    std::vector<ExposedCall> throwing_sites;

    // Why nothing stated earlier of a place holds of its value at a version
    // unsafe code may have left it at, by that version. For a diagnostic only:
    // what a claim that reads the value and fails is told (SPEC.md
    // VERIFIED-042).
    std::unordered_map<std::uint32_t, std::string> unknown_causes;

    // For a constructor whose body is lowered, one entry for each of those
    // leaves: whether its construction initializes it, from a mem-initializer,
    // a default member initializer or a write of its body. Its postcondition
    // describes only those; any other is indeterminate where it returns.
    std::vector<bool> initialized_members;

    // The generated invariant declarations the body lowering attached to a
    // loop. Every one the projector emitted for this function must be here.
    std::vector<std::string> loop_invariants;

    // The blocks of the claims that a path cannot occur which the body lowering
    // read as the end of a path. Every one the projector emitted for this
    // function must be here.
    std::vector<std::string> path_contradictions;

    // The blocks of the case splits the body lowering read, each with the type
    // Clang resolved for its subject. Every one the projector emitted for this
    // function must be here; the subject's type is what an arm's binders are
    // declared at on the next pass.
    struct SplitSubject {
        std::string marker;
        Type type;
    };
    std::vector<SplitSubject> path_splits;

    // The markers of the unsafe blocks the body lowering read as regions of a
    // path. Every one the projector emitted for a verified function must be
    // here: one that is not stands where no path of the body reaches it.
    std::vector<std::string> unsafe_regions;

    // Every error in how the body declares or uses ghost state, where it
    // stands (SPEC.md GHOST-001, GHOST-002). Any one refuses the body.
    struct GhostError {
        std::string message;
        std::string note;
        source::SourceLocation location;
    };
    std::vector<GhostError> ghost_errors;

    // Every call a ghost initializer makes. A ghost initializer never runs, so
    // each must be to a function the formal core defines, which only
    // elaboration knows.
    struct GhostCall {
        std::string callee_usr;
        std::string callee;
        std::string ghost;
        source::SourceLocation location;
    };
    std::vector<GhostCall> ghost_calls;

    // The standard-library models the body lowering used, each once, in
    // `RepresentationKind` order (RFC 0020 §10). A claim resting on this body
    // rests on what those models state.
    std::vector<source::RepresentationKind> library_models;

    // Under a memory safety profile only (ParseRequest::profile), for a
    // verified function this unit defines: its body's modeled program, or why
    // it has none (SPEC.md 32.10, MEM-047). Outside the profile both stay
    // empty and nothing is lowered.
    std::optional<ResourceProgram> resource_program;
    std::optional<ResourceRefusal> resource_refusal;
    // Under a memory safety profile only, for the same verified definition:
    // the resource clauses its contract states (SPEC.md MEM-059).
    std::optional<StatedResourceContract> resource_contract;
    // The canonical native function type for a possible contract
    // import or export, including types that have the same core model
    // but different C++ identities (SPEC: TUBOUND-004).
    std::optional<source::Digest> interface_type = std::nullopt;

    // Exact available ABI observations for a non-vague external definition.
    std::optional<std::vector<std::string>> abi_snapshot = std::nullopt;
};

enum class Severity : std::uint8_t {
    Note,
    Warning,
    Error,
    Fatal,
};

// What a diagnostic reports, which the driver names as its category. Only
// Clang's own diagnostics are the user's C++ errors: a refusal the bridge makes
// of C++ that Clang accepted is not one, and must not be reported as one.
enum class Category : std::uint8_t {
    CppSemantic,          // one of Clang's own diagnostics: Clang rejected the C++
    UnsupportedSemantics, // well-formed, but outside the fragment this implementation models
    Elaboration,          // a construct the bridge could not give formal meaning
    Internal,             // the bridge itself failed; never a verification result
};

struct Diagnostic {
    Severity severity = Severity::Error;
    Category category = Category::Internal;
    std::string message;
    source::SourceLocation location;
    // Physical position in the parsed buffer, for mapping copied tokens
    // back to the source even where #line repeats a presumed location.
    std::optional<std::size_t> main_file_offset = {};
};

// A virtual member function of the unit that overrides another, verified or
// not, as Clang resolved it (SPEC.md CLASS-006, CLASS-017). A call through the
// base interface may run it, so an override of a verified function is owed
// verification of its own wherever it is declared.
struct Override {
    std::string usr;
    std::string qualified_name;
    source::SourceLocation location;
    std::vector<std::string> overridden; // the functions it directly overrides
};

// The return type Clang deduced for a verified function that writes none.
// `spelling` names it from the global namespace, at any scope, unless it is not
// `nameable`: a lambda's type, say, or that of a class declared in the body.
struct DeducedResult {
    std::size_t analysis_offset = 0;
    std::string spelling;
    bool is_void = false;
    bool nameable = false;
};

struct TranslationUnit {
    std::vector<Function> functions;
    std::vector<Override> overrides;
    std::vector<Diagnostic> diagnostics;
    bool has_errors = false;
    // The target triple Clang resolved the unit for: the one whose integer
    // widths, layout and ABI every type above has. Empty when Clang did not say.
    std::string target;
    // Set on the ABI-only path, from the main file libclang actually parsed.
    std::string abi_runtime_digest = {};
    // For the declarations `Selection::deduced_offsets` names, whether or not
    // Clang accepted the rest of the unit.
    std::vector<DeducedResult> deduced_results = {};
    // USRs expanded into typed collection bounds. Every such definition
    // must independently enter the unguarded definition table (ARITH-011).
    std::map<std::string, source::SourceLocation> required_index_definitions = {};

    [[nodiscard]] const Function* find_by_usr(std::string_view usr) const;
    [[nodiscard]] const Function* find_by_name(std::string_view name) const;
    [[nodiscard]] const Function* find_at_offset(std::size_t offset) const;

    // Every specialization declared at `offset`, in instantiation order.
    //
    // A template's specializations all report the primary's location, so they
    // share one offset and `find_at_offset` cannot name one of them. Each is a
    // separate function to check, with its own contract and its own proof
    // identity (SPEC.md TEMPLATE-001, TEMPLATE-003).
    [[nodiscard]] std::vector<const Function*> find_specializations_at_offset(std::size_t offset) const;
};

} // namespace cppl::clangbridge
