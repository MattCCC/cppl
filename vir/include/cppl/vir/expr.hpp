#pragma once

#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace cppl::vir {

// Where a VIR node came from in user source. Provenance is carried, never
// reconstructed later from text (ARCHITECTURE.md 17).
struct Provenance {
    source::SourceRange range;

    friend bool operator==(const Provenance&, const Provenance&) = default;
};

// Operations are typed variants, never strings or numeric tags.
enum class BinaryOp : std::uint8_t {
    Add,   // addition, at the operand type's machine semantics
    Sub,   // subtraction, likewise
    Mul,   // multiplication, likewise
    Equal, // equality comparison, yielding bool
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And, // C++ `&&` between Boolean operands
    Or,  // C++ `||` between Boolean operands
    Div, // C++ `/` on integers: the truncating quotient (SPEC.md ARITH-007)
    Rem, // C++ `%` on integers: the remainder of that quotient
    // C++ `<<` and `>>` on integers (SPEC.md ARITH-005). The result has the
    // left operand's promoted type; the count keeps its own promoted type.
    ShiftLeft,
    ShiftRight,
    // C++ `&`, `|` and `^` on integers of one common type. `~x` is `x ^ ~0`
    // at the promoted type, which is the value C++ gives it.
    BitAnd,
    BitOr,
    BitXor,
    // `__builtin_add_overflow`, `__builtin_sub_overflow` and
    // `__builtin_mul_overflow` (SPEC.md ARITH-015): the exact result reduced
    // modulo 2^width into the operands' type, which the builtin stores and
    // which is defined for every operand value, and whether the exact result
    // is not a value of that type, which it returns.
    AddWrapping,
    SubWrapping,
    MulWrapping,
    AddOverflows,
    SubOverflows,
    MulOverflows,
};

std::string describe(BinaryOp op);

struct Expr;

// Reference to a parameter of the enclosing function or law, by position.
struct ParameterRef {
    std::uint32_t parameter = 0;
    std::string name;

    friend bool operator==(const ParameterRef&, const ParameterRef&) = default;
};

struct IntLiteral {
    std::int64_t value = 0;

    friend bool operator==(const IntLiteral&, const IntLiteral&) = default;
};

struct CallEffect {
    std::uint32_t argument = 0;
    std::uint32_t version = 0;
    Type declared;
    friend bool operator==(const CallEffect&, const CallEffect&) = default;
};

struct Call {
    SymbolId callee;
    std::string callee_name;
    std::vector<Expr> arguments;
    std::vector<CallEffect> effects = {};

    // Set when the callee is a standard-library operation stated by a trusted
    // library summary rather than a verified function (SPEC.md STDMODEL-013,
    // RFC 0020 §6). `callee` then identifies the summary, and nothing about the
    // library's implementation is ever unfolded or verified.
    std::optional<source::LibraryCall> library = std::nullopt;

    // Set when the call is a validation expression, `validate<R>(e)` (SPEC.md
    // RUNTIMECHECK-018): the identity of the refinement R. Its result is true
    // only where the one argument's value satisfies R's predicate, which the
    // program tests at run time; nothing about it is proven, and what a path
    // supposes from it is RUNTIME-CHECKED at the call (RUNTIMECHECK-011,
    // RUNTIMECHECK-012).
    std::optional<std::string> validation = std::nullopt;

    // A call dispatched on the object's dynamic type (SPEC.md CLASS-006,
    // CLASS-016): every override of `callee` the call may run in its place,
    // transitively. The call is verified from `callee`'s contract, which holds
    // of each of these only because each was checked substitutable for the
    // function it overrides; the claim rests on all of them. Empty for a call
    // whose target is statically determined.
    std::vector<SymbolId> dispatch = {};

    // A proof-only application of a resolved refinement predicate to its
    // actual index terms and its value. Never a runtime validation or a
    // trusted library operation. Only proposition lowering consumes it.
    std::optional<std::string> formal_membership = std::nullopt;
    // With this flag the final two arguments are operands of Eq at the same
    // family application, and membership of both is an owed requirement.
    bool dependent_equality = false;

    friend bool operator==(const Call&, const Call&) = default;
};

struct Binary {
    BinaryOp op = BinaryOp::Add;
    std::vector<Expr> operands; // exactly two
    // A shift as C++20 defines it, set only where the unit is compiled in
    // C++20 or later: `x << k` is the value congruent to `x * 2^k` modulo
    // `2^w`, and `x >> k` is `x / 2^k` rounded down, for every `x` whose count
    // is in range. Unset, a signed operand owes to be nonnegative and, shifted
    // left, to stay within its type, as every mode defines it (SPEC.md
    // ARITH-005). The two agree wherever those conditions hold.
    bool every_operand = false;

    friend bool operator==(const Binary&, const Binary&) = default;
};

struct Negation {
    std::vector<Expr> operands;
    friend bool operator==(const Negation&, const Negation&) = default;
};

// Arithmetic negation, `-x`, of an integer operand at the expression's type,
// which is the operand's type after C++ promoted it (SPEC.md ARITH-006).
struct Minus {
    std::vector<Expr> operands; // one
    friend bool operator==(const Minus&, const Minus&) = default;
};

// The operand converted to the expression's type, an integral conversion Clang
// resolved: a promotion, a usual arithmetic conversion, the conversion of an
// initializer, an assignment, an argument or a returned value, or an explicit
// cast. Both types are modeled integers (SPEC.md ARITH-008).
struct Conversion {
    std::vector<Expr> operands; // one
    bool written = false;       // an explicit cast, for diagnostics
    // A store into a bit-field, whose storage is the expression's type. Owes
    // that the value is one of that type whatever its signedness: C++ leaves
    // the bit-field's value implementation-defined otherwise ([expr.ass],
    // [dcl.init]; SPEC.md ARITH-008, DECLCOVER-011).
    bool stored = false;
    // A cast to an unscoped enumeration without a fixed underlying type, whose
    // values are the expression's type. Owes that the value is one of them
    // whatever its signedness: C++ leaves the cast undefined otherwise
    // ([expr.static.cast], [dcl.enum]; SPEC.md ARITH-008, DECLCOVER-007).
    bool enumerated = false;
    friend bool operator==(const Conversion&, const Conversion&) = default;
};

struct Projection {
    std::uint32_t index = 0;
    std::vector<Expr> operands; // one subject, signature supplied by its type
    friend bool operator==(const Projection&, const Projection&) = default;
};

// One element of an array value, selected at a term (FOUNDATIONS.md 45).
//
// The index is an operand rather than a constant, which is the whole difference
// from `Projection`. Forming this observation proves nothing about the index:
// the `index < extent` obligation is owed separately, by the same
// `ElementBound` a tracked subscript owes (SPEC.md STORAGE-005).
struct Element {
    std::vector<Expr> operands; // subject, index
    friend bool operator==(const Element&, const Element&) = default;
};

// A value of a record or array type assembled from the values of its members:
// one operand per component of the expression's type, in component order, a
// member that is itself a record or an array being an `Aggregate` of its own
// (TRUST.md TCB-AGGREGATE-001).
//
// The formal core has no term that builds a value from its components, and none
// is added: a value of such a type is observed only by projection (KERNEL.md
// 2, 4). So this denotes no term on its own. A path that evaluates it binds a
// fresh value of the type and supposes, of each scalar leaf, that its
// projection is the operand's value. That supposes only that an object of the
// type holding those member values exists, which holds of every type whose
// members are all modeled, the only ones the bridge assembles. Anywhere the
// value is not bound so, it has no term, and lowering it fails closed.
struct Aggregate {
    std::vector<Expr> operands; // one per component, in order
    friend bool operator==(const Aggregate&, const Aggregate&) = default;
};

struct FormalEquality {
    Type operand_type;
    std::vector<Expr> operands;
    friend bool operator==(const FormalEquality&, const FormalEquality&) = default;
};
struct Universal {
    std::vector<Type> binders;
    std::vector<Expr> body;
    friend bool operator==(const Universal&, const Universal&) = default;
};
// Existential quantification (SPEC.md 9). Shaped as a universal, so a walk
// that reads a quantifier's binders and body reads this one too; every
// consumer that gives a quantifier a meaning names this node by itself.
struct Existential {
    std::vector<Type> binders;
    std::vector<Expr> body;
    friend bool operator==(const Existential&, const Existential&) = default;
};
// A read of a local declared without an initializer where the path does not
// know it has been assigned (SPEC.md DEFINEDBEHAVIOR-010). It denotes the value
// read; evaluating it owes that the flag is true, which is a definedness
// condition of the read like a divisor's of a division.
struct InitializedRead {
    std::vector<Expr> operands; // whether assigned (boolean), value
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
    friend bool operator==(const InitializedRead&, const InitializedRead&) = default;
};
struct Implication {
    std::vector<Expr> operands;
    friend bool operator==(const Implication&, const Implication&) = default;
};
struct Connective {
    enum class Kind : std::uint8_t { Conjunction, Disjunction, Equivalence };
    Kind kind = Kind::Conjunction;
    std::vector<Expr> operands;
    friend bool operator==(const Connective&, const Connective&) = default;
};

struct Conditional {
    std::vector<Expr> operands; // condition, true return, false return
    friend bool operator==(const Conditional&, const Conditional&) = default;
};

// The logical version of a place that a declaration, an assignment, a member
// initialization or any other write establishes, and the rest of the body under
// it. A version is what the place denotes from this point on; the runtime
// statement it came from is unchanged. Versions are unique within a body, and a
// value reads only versions numbered below its own.
//
// Every write in a verified body establishes one of these, whatever syntax it
// was written with, so the refinement crossing a write owes is generated from
// `declared` at one site rather than per form (AGENTS.md refinement storage
// invariants).
struct PlaceVersion {
    std::uint32_t version = 0;
    Place place = {};
    std::vector<Expr> operands; // value, body

    // The type the place was declared with, which is the erased type of the
    // value together with any refinement the declaration named (SPEC.md 17.2).
    Type declared = {};

    friend bool operator==(const PlaceVersion&, const PlaceVersion&) = default;
};

// A read of the version of a place that is current where the read stands.
struct PlaceRef {
    std::uint32_t version = 0;
    Place place;

    friend bool operator==(const PlaceRef&, const PlaceRef&) = default;
};

// A subscript's index must lie within its array's extent (SPEC.md 12.10
// VERIFIED-038, RFC 0014 §17 step 7).
//
// Both sides are terms, so this is an ordinary proposition the kernel proves
// with the existing arithmetic rules. That is the deliberate split: bounds
// safety is *proved*, while the capability permitting the access is tracked
// contextually and never reaches the kernel (RFC 0014 §10).
// The extent is a term, not a count: a constant one canonicalizes to a literal,
// while a dependent one denotes a value that has no integer until its
// specialization exists (SPEC.md STORAGE-005, TEMPLATE-001). Recovering an
// extent by enumerating elements works only for the constant case, so it is not
// how the extent is obtained.
struct ElementBound {
    // One element count. A vector because `Expr` is incomplete here.
    std::vector<Expr> extent;
    std::vector<Expr> operands; // index, body

    friend bool operator==(const ElementBound&, const ElementBound&) = default;
};

// A loop (SPEC.md 24). Each place the loop writes is carried: from the head on
// it denotes the version in `heads`, an unknown of which only the invariants
// and the condition are known. `operands` are each carried place's value on
// entry, then the `invariants` stated over the head versions, then what
// happens from the head on. Every iteration of the loop inside that last
// operand ends in an Iterate naming this loop, in a return, or in what follows
// the loop.
//
// A carried place is a place and not a name, so a loop that writes a member
// carries exactly that member and leaves its siblings alone.
struct Loop {
    std::uint32_t loop = 0;
    std::vector<std::uint32_t> heads;
    std::vector<Place> places;
    std::uint32_t invariants = 0;
    // 0 or 1. A loop with a measure requests termination, so its iterations
    // carry a descent obligation as well as preservation (SPEC.md 24.3).
    std::uint32_t measures = 0;
    std::vector<Expr> operands; // entry values, invariants, measures, head

    friend bool operator==(const Loop&, const Loop&) = default;
};

// The end of one iteration of `loop`: the value of each carried local when the
// next iteration begins, in the loop's carried order.
struct Iterate {
    std::uint32_t loop = 0;
    std::vector<Expr> operands;

    friend bool operator==(const Iterate&, const Iterate&) = default;
};

struct ReturnState {
    std::vector<Expr> operands; // result, then each parameter
    friend bool operator==(const ReturnState&, const ReturnState&) = default;
};

// Havoc: the place may have been written through an alias, so its new version
// denotes an unknown value and inherits no fact from the old one (SPEC.md
// 12.10). The place is named so a diagnostic can say which storage went stale,
// and so the same node serves every kind of place.
struct UnknownVersion {
    std::uint32_t version = 0;
    Place place;
    Type value_type;
    std::vector<Expr> operands; // continuation

    // Whether the fresh value still inhabits `value_type`, which lets the walk
    // suppose the type's predicate of it. Set only where every write that could
    // reach the place was modeled in this body and owed that predicate.
    bool confined = false;

    friend bool operator==(const UnknownVersion&, const UnknownVersion&) = default;
};

// `contradiction evidence;` written on a runtime path of a verified body
// (SPEC.md VERIFIED-023): the claim that no execution reaches this point. It
// ends the path and has no value; what it owes is an impossibility obligation,
// discharged only by the named proof and the facts established on the path.
//
// `proof` is absent when the name resolves to no proof declaration. That is
// reported where the name is resolved, and the claim stays an unproven one
// rather than being dropped.
struct PathContradiction {
    std::optional<ProofId> proof;
    std::string evidence;       // the name as written
    std::vector<Expr> operands; // the arguments the proof is instantiated at

    // The case of an enclosing split this claim accounts for, when it is
    // `omit label by contradiction evidence;` rather than a runtime path claimed
    // not to occur. The mechanism is the same; the claim, its origin and its
    // report are the omission's own (SPEC.md CASE-012, CASE-016).
    std::optional<std::string> omitted;

    friend bool operator==(const PathContradiction&, const PathContradiction&) = default;
};

// A split of a verified body's path by the state partition of a value read
// where the split is written, with no runtime control flow (SPEC.md CASE-017).
// `operands` are the subject, then the discriminator of each named case of the
// partition in the provider's order, then each arm's continuation of the path
// in written order.
//
// An arm stands for the named case `descriptor`, or for the residual case when
// it has none; a product has one arm and no discriminators. The path the arm
// continues supposes exactly what the proof-side split gives the same case:
// every earlier discriminator false and its own true, or, for the residual,
// every one false. Which states have an arm is checked where the split is
// walked as well as where it was built, because a state left without one would
// drop its path unchecked.
struct CaseSplit {
    struct Arm {
        std::optional<std::uint32_t> descriptor;
        std::string label;
        source::SourceLocation location;
        friend bool operator==(const Arm&, const Arm&) = default;
    };
    bool product = false;
    // Whether the partition has a residual case. Without one, the last named
    // case is exactly the negation of the others (decomposition::
    // ExhaustivenessModel::Complete), and its arm supposes that negation.
    bool residual = false;
    std::uint32_t discriminators = 0;
    std::vector<Arm> arms;
    std::vector<Expr> operands; // subject, discriminators, one continuation per arm

    friend bool operator==(const CaseSplit&, const CaseSplit&) = default;
};

// An unsafe block on a verified body's path (SPEC.md 26, INTERACT-018): runtime
// code whose safety is not established, passed through without being modeled.
// It states no fact and no value. `operands` holds the rest of the path, under
// fresh versions of every place the block may have written; from here on the
// path holds none of its contract's capabilities, and the contract proven over
// it rests on the region, which the trust report names (TRUST.md
// TCB-REPORT-005). The provenance is where `unsafe` was written.
struct UnsafeRegion {
    std::vector<Expr> operands; // continuation
    friend bool operator==(const UnsafeRegion&, const UnsafeRegion&) = default;
};

// A path that ends by throwing (SPEC.md 33, EXCEPT-001, Annex K.1). `ensures`
// describes normal return only, so the path owes no postcondition; evaluating
// `operands`, the thrown value when it is modeled, is owed like any other
// evaluation. It has no value, so no definition unfolds through it.
struct ExceptionalExit {
    std::vector<Expr> operands;

    friend bool operator==(const ExceptionalExit&, const ExceptionalExit&) = default;
};

// A statement that may end by an exception (SPEC.md Annex K.2, CLASS-005;
// RFC 0031 MSP-020, MSP-022): two paths from one state. `operands` are the
// normal continuation and the exceptional one, which gives each place the
// statement may have written a fresh version, runs the destructor of every
// local alive there, the latest declared first, and ends at an
// `ExceptionalExit`. Each is walked as a path of its own, and neither has a
// value, so no definition unfolds through it.
struct ExceptionalEdge {
    std::vector<Expr> operands; // normal continuation, exceptional continuation

    friend bool operator==(const ExceptionalEdge&, const ExceptionalEdge&) = default;
};

// `old(e)` in a function postcondition: the value `e` has in the function's
// entry state, never in its post-state (SPEC.md 11.4, CONTRACT-009,
// VERIFIED-031, JUDGMENT-006). Its one operand is stated as any other
// specification expression is, over the function's parameters; what makes it
// an entry value is that each parameter it reads denotes that parameter's value
// on entry. Only the statement of a postcondition gives the node a meaning
// (obligations/entry_values.cpp): anywhere else lowering it fails closed.
struct EntryValue {
    std::vector<Expr> operands; // the expression snapshotted

    friend bool operator==(const EntryValue&, const EntryValue&) = default;
};

// An operation on `float` or `double`, at IEC 559's meaning (SPEC.md 30,
// RFC 0030). A node of its own, so that nothing stated of a machine integer
// applies to a floating value: a literal is its interchange encoding `bits` of
// the expression's type; arithmetic and the comparisons take two floating
// operands of one type (`Neg` one); `FromInteger` rounds an integer operand
// into the expression's floating type, `Convert` a floating one, and
// `Truncate` takes a floating operand to the expression's integer type. What
// C++ leaves undefined of each is owed apart (obligations/float_definedness).
struct Floating {
    enum class Op : std::uint8_t {
        Literal,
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
        FromInteger,
        Truncate,
        Convert,
    };
    Op op = Op::Literal;
    std::uint64_t bits = 0;
    std::vector<Expr> operands;
    friend bool operator==(const Floating&, const Floating&) = default;
};

std::string describe(Floating::Op op);

struct Expr {
    ExprId id;
    Type type;
    Provenance provenance;
    std::variant<ParameterRef, IntLiteral, Call, Binary, Negation, Conditional, PlaceVersion, PlaceRef, Loop, Iterate,
                 Projection, Element, FormalEquality, Universal, Implication, Connective, ReturnState, UnknownVersion,
                 ElementBound, PathContradiction, CaseSplit, UnsafeRegion, Minus, Conversion, Aggregate,
                 ExceptionalExit, ExceptionalEdge, Existential, InitializedRead, EntryValue, Floating>
        node;

    friend bool operator==(const Expr&, const Expr&) = default;
};

// Several consumers dispatch over `Expr::node` with an `if constexpr` chain
// whose final `else` handles one remaining alternative. Such a chain accepts a
// new alternative silently, routing it to whichever branch the `else` happens
// to be: a node the verifier does not understand would be treated as one it
// does, which is the shape of a soundness bug rather than a missing feature.
//
// This assertion does not make those chains exhaustive. It makes adding an
// alternative fail here first, so the author has to visit every dispatch site
// and decide what the new node means to each (AGENTS.md 7 "exhaustive
// handling"). Update the count only together with those sites.
static_assert(std::variant_size_v<decltype(Expr::node)> == 31,
              "a VIR expression alternative was added or removed: review every dispatch over Expr::node, "
              "including describe() in vir.cpp, lowering in obligations/generate.cpp, the walk in "
              "obligations/contracts.cpp, and conversion in elaboration/elaborate.cpp");

std::string describe(const Expr& expr);

} // namespace cppl::vir
