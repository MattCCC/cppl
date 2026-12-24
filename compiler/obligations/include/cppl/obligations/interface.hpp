#pragma once

#include "cppl/artifact/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/representation.hpp"

#include <string>
#include <string_view>
#include <vector>

namespace cppl::obligations {

// The version of the verification semantics this compiler implements: what
// every obligation it generates means, what its models of C++ and of the
// standard library state, and what a contract it records states and rests on.
// An interface is used only by a compiler of the same release implementing the
// same version, whatever build of it that compiler is (SPEC.md TUBOUND-005,
// TUBOUND-013), and the version is maintained by hand. It MUST change with any
// change that could make a recorded result mean something else to a consumer;
// keeping it honest is an obligation of the reuse TCB (TRUST.md TCB-XTU-008,
// TCB-VERSION-003). Version 2 records runtime validation sites. Version 3
// records as sites only explicit validation expressions: a refinement crossing
// proven from path facts is proven statically and is no site (SPEC.md
// RUNTIMECHECK-010, RUNTIMECHECK-011). Version 4 quantifies a binder or a
// parameter of a refinement type over that refinement's values only, so a
// contract stating such a quantifier states less than it did (SPEC.md
// FORALL-001). Version 5 models a call to a function whose unsafe code may
// write what it is handed as writing every reference, pointer and view it
// hands over, so a contract proven through one under version 4 may rest on a
// `const` argument kept that was not (TRUST.md TCB-UNSAFE-004). Version 6
// passes, returns and copies whole struct values, supposing of a value assembled
// from its members only that its members hold those values, so a contract it
// records may rest on that correspondence, which no earlier version stated
// (TRUST.md TCB-AGGREGATE-001); and it refuses a call to a function whose unsafe
// code may write what it is handed anywhere but in a position of its own, where
// version 5 passed over that call's writes, so a contract version 5 recorded
// through one may rest on an argument kept that was not (TCB-UNSAFE-004).
// Version 7 gives a member function's implicit object one place per element of
// a `std::array` member, so the parameter positions a contract it records
// numbers differ from version 6's for such a class, and it follows an object a
// reference designates member by member, handing back the value its members
// assemble, which version 6 stated of no contract (TRUST.md TCB-AGGREGATE-003).
// Version 8 owes a signed subscript index that it is not negative as well as
// below the extent, so a contract version 7 recorded may rest on an element
// read or written at a negative index, which names no element (TRUST.md 36.4).
// Version 9 records the std::array model of a contract whose body, or a
// callee's, writes an element of a `std::array` through `operator[]`, so a
// contract version 8 recorded may rest on that model without naming it
// (TRUST.md 36.4, TCB-LIB-010).
// Version 10 gives a signed shift in C++20 and later the value C++20 defines,
// owing only its count there, and records as an interface's language mode the
// one the Clang driver compiles in, not how the arguments spell it, so a
// contract version 9 stated of a C++20 shift owed what C++20 does not, and its
// recorded mode may name none (SPEC.md ARITH-005, ARITH-014).
// Version 11 owes a refinement a record or array type states of the whole of
// every version of an object tracked member by member, and states in a member
// function's contract that each such member of its implicit object holds it at
// entry and at return, so a contract version 10 recorded may rest on an object
// that left its refinement, and its parameters' contract states no such member's
// validity (SPEC.md REFINE-055, REFINEOBL-002; TRUST.md TCB-AGGREGATE-006).
// Version 12 relates a product of unknowns to its factors by lemmas the kernel
// checks, so a contract or a signed product's representability that version 11
// left unproven may be proven (SPEC.md ARITH-003, ARITH-006; KERNEL.md 12). It
// also proves a goal about a `bool` that holds the value of a comparison by
// splitting on that comparison. And it drops the object a static member
// function is called through only where evaluating it does nothing, and
// refuses any other, so a contract version 11 recorded may rest on a call whose
// object's evaluation wrote what the contract claims unchanged (SPEC.md
// CLASS-012; TRUST.md TCB-OBJ-014). It also pairs each specialization of a
// variadic template with the contract instantiated at its own pack, and reads
// the comma folds, the folds that are a whole `if` condition and the
// `sizeof...` Clang expanded, so a contract version 11 left unresolved may be
// proven (SPEC.md G.9, G.10 TEMPLATE-004). And it holds what a call inside an
// expression writes of what it is handed to the sequencing rule, so a contract
// version 11 recorded may rest on a read beside such a call in a comma's
// operand, in an order C++ does not fix (SPEC.md EXPR-002; TRUST.md
// TCB-EFFECT-006). And it enters a reference parameter its function assigns
// for its caller holding no value, owed assigned at each return, which version
// 11 did not check of that function (SPEC.md VERIFIED-041; TRUST.md
// TCB-EFFECT-007). And it admits a verified pure function stating
// preconditions as a definition each application in a specification owes them
// for, so a contract version 11 refused may be proven, and identifies a
// contract by whether each definition it reaches is so guarded and by what, so
// the identity of one reaching a pure definition differs from version 11's
// (SPEC.md PURE-008, TUBOUND-004). It also proves bounds of `&`, `|` and `^`
// of two unknowns by lemmas over their bits, and a goal about a shift by an
// unknown count by splitting on the count (SPEC.md ARITH-005).
// Version 13 refutes a linear system by substituting each equality it states
// for a variable of it before combining every pair of rows, and combines every
// pair only where that is abandoned, so a contract version 12 left unresolved
// at the bound on rows may be proven; the kernel still checks each certificate
// (TRUST.md TCB-PRODUCER-001). The search also rounds a row whose unknowns'
// coefficients share a factor its constant does not, as a split of the
// integers the kernel checks, and automation establishes an implication's
// premise without case analyses, leaving them to the case split on its guard
// around the goal; both may prove what version 12 left unresolved and change
// nothing the kernel accepts. It also models `float` and `double` as binary32
// and binary64 where the options a unit is compiled with establish them, owing
// each floating operation's definedness and recording the default
// floating-point environment as a model of every contract that rests on it,
// where version 12 refused every floating value (SPEC.md FLOAT-001 to
// FLOAT-004; TRUST.md TCB-ARITH-007 to TCB-ARITH-010). It evaluates an `if`
// condition that is, whole or under `!`, a call writing what it is handed as a
// step of its own, which version 12 refused (SPEC.md EXPR-002, VERIFIED-019),
// and finds the standard library's templates through the `extern "C++"`
// blocks a header first declares them in (STDMODEL-010). It states a struct
// payload of a case-analysis value member by member, and a payload a contract
// clause reads as its projection, owing its state there (TRUST.md TCB-LIB-012,
// TCB-LIB-014), where version 12 refused both. And it verifies
// `__builtin_add_overflow`, `__builtin_sub_overflow` and
// `__builtin_mul_overflow` writing a local or a parameter as the core's
// wrapping operation and the negation of its representability test, and splits
// cases on such a test, so a contract version 12 refused may be proven (SPEC.md
// ARITH-015 to ARITH-017). It also reads a capability a precondition states
// under a null test, held where the pointer is tested not null and owed only
// to a callee stating the same (SPEC.md VERIFIED-046).
// And where splitting a goal on its innermost selection first leaves it
// unproven, it takes first each outermost selection the premises decide, so a
// contract version 12 left unresolved past the bound on case splits may be
// proven (SPEC.md PROOF-002). That pass takes the outermost selection where
// none is decided, tries only an implication concluding that two terms the
// goal names are equal, and takes cases on distinct values of one machine term in
// either association, so a caller's contract version 12 left unresolved from a
// callee's implications may be proven (SPEC.md CALL-001).
// Where its refutation search refutes nothing, it searches again pinning first
// each wrap of a comparison the rows leave a single integer, so a claim version
// 12 left unresolved at the bound on nodes may be proven (SPEC.md EQ-010).
// It bounds a product guarded through a quotient by one factor, and a quotient
// by a divisor of at least 2, by the kernel's integer lemma table, and takes
// cases on a value a table of implications is premised on, so a contract
// version 12 left unresolved may be proven (KERNEL.md 11, rule 19; RFC 0033).
// It takes first, of the implications in scope, those whose premise arithmetic
// settles as the path stands, so a goal stated case by case under a guard is
// reached through its own case before the search's bound is spent on the
// others, and a contract version 12 left unresolved may be proven (SPEC.md
// VERIFIED-008, LOOP-002). It models `std::clamp` over one integer type by the
// value the standard states, owing `!(hi < lo)` where each call is evaluated
// and recording the std::clamp model of every contract that rests on it, where
// version 12 refused the call (SPEC.md STDOBL-043; TRUST.md TCB-LIB-015).
// A specification's connective restates its first operand's truth, owing the
// operand's definedness once beside it, where version 12 restated the whole
// operand, so a chain of connectives whose operands owe definedness, which
// version 12 doubled at every level until it aborted, may be proven, and one
// past the bound on what a connective states is refused by name; the identity
// of a contract whose compound clause owes definedness differs from version
// 12's (SPEC.md SPECEXPR-002, TUBOUND-004).
// It reads a standard-library operation not declared not to throw as one that
// may, so a function running one is not shown not to end by an exception, and
// it runs the destructor of every local alive where a statement may end by an
// exception, owing each precondition there (SPEC.md Annex K.2; TRUST.md
// TCB-OBJ-012, TCB-EXCEPT-003): a contract version 12 proved may be refused,
// and one it refused for a `throw` or a call made while such a local was alive
// may be proven. It lowers a `try` statement's handlers, entered by each
// exception their types may catch with what was written before it, so a
// contract version 12 refused for a `try` block may be proven (SPEC.md Annex
// K.3; TRUST.md TCB-EXCEPT-005).
// In a specification's term, beneath `!` or compared as a value, `&&` and `||`
// owe their second operand's definedness where the first selects it, where
// version 12 owed it wherever the clause was stated, so a contract version 12
// refused may be proven, and the identity of one whose term holds such an
// operation differs from version 12's (SPEC.md ARITH-010, TUBOUND-004).
// It finds a table of cases among the conclusions of implications whose
// premise is in scope, and takes cases where a goal bounds what the cases are
// taken on, so a count kept within its cases only by refuting the last may be
// proven where version 12 left it unresolved (SPEC.md VERIFIED-008, LOOP-002).
// A contract clause may apply a verified pure function its contract
// characterizes, which version 12 refused (SPEC.md SPECEXPR-006).
// Version 14 restricts checked arithmetic to Clang's builtin declarations.
// A namespaced function sharing the name no longer gets the builtin's
// write, flag or exemption from address escape (ARITH-015 to ARITH-017).
// Version 15 forms the assignment target after the right operand's call
// effects. Version 14 could check a subscript against the pre-call index
// (STORAGE-010, VERIFIED-040).
// Version 16 checks bounds embedded in clauses and pure expressions,
// including singleton array selections whose projection erases the index
// (STDMODEL-011, STORAGE-005). Version 15 could omit this obligation.
// Version 17 preserves cv-qualifiers in type-selected variant operations
// and selects repeated alternatives by index (STDMODEL-004).
// Version 18 binds sequence storage constructors to their dependent
// exception specification across units, checks possible self-assignment
// and retains the capability source of a converted span (TUBOUND-004,
// STDMODEL-016, STDMODEL-021).
// Version 19 states scalar and array library functions over their native
// domains, uses IEEE equality for floating sum payloads, and tracks local
// ownership and the libc++ release in the dependencies of a contract.
// Version 20 binds function invariants at both boundaries, compares
// virtual capabilities and records complete-object base cleanup semantics.
// Version 21 accounts for escaping throw expressions and exception specifications.
// Version 22 preserves dependent index scope and unsigned conversions into
// mathematical domains, binds runtime validators to their declarations and
// evaluates nested conditional closure effects on the selected path.
// Version 23 checks call preconditions before folding constant refinement
// indices, including substitutions through aliases and their defaults.
// Version 24 distinguishes RTTI profiles in both C++ and Objective-C++
// and resolves pointer cast tests on known complete objects.
// Version 25 binds verification interfaces to Clang's C++ exception mode.
// Version 26 refuses unmodeled assembly jumps and changes to untracked
// parameters across unsafe boundaries (CONSTRUCT-104, UNSAFE-005).
// Version 27 checks guarded pure calls in collection bounds at the arguments
// they are selected at, and follows the class of a by-value parameter through
// casts and local closures through their aliases (DEP-009, EXPR-029).
// Version 28 reads `__builtin_expect(e, c)` as `e`, keeps the premises of a Law
// with its own body in `let h = L;`, gives a case omitted in such a body an
// identity of its own, and admits collection terms and the congruent reading in
// the certificate of a typed Law (ARITH-019, PROOF-018, COLLTERM-001,
// SCHEMA-094).
// Version 29 proves two sequences equal from equal sizes and equal reads below
// both sizes, accepts for a required equation the one that an assumption in
// force states beside equal arguments, and refuses a value of a typed quotient
// in every place but its equality and its lifts (SCHEMA-060, SCHEMA-029,
// SCHEMA-086). A call that runs unsafe code changes what an unsafe block at its
// place would (VERIFIED-042, TRUST.md TCB-UNSAFE-004).
inline constexpr std::string_view kVerificationSemanticsVersion = "cppl-verification-29";

// A contract another translation unit proved, offered to this one by the
// verification interface that recorded it (SPEC.md TUBOUND-003).
//
// The driver has read the interface strictly and checked that it was produced
// under this unit's configuration, from sources that have not changed since
// (TUBOUND-005). What remains is decided where the contract would be used: whether
// this unit's own declaration of the function states the recorded statement
// (TUBOUND-004), and whether using it would recurse through another unit (TUBOUND-008).
// Nothing in an entry is ever read as a proposition.
struct ImportedEntry {
    std::string origin; // the interface file, for diagnostics and the report
    artifact::Entry entry;
    source::Digest identity; // artifact::identify(entry)
};

// An entry an imported interface records that is not usable here, and why: the
// interface is stale or was produced under another configuration, another
// interface records a different contract for the same function, or what the
// entry rests on is not recorded as it was when it was proven (SPEC.md TUBOUND-005,
// TUBOUND-009). A call relying on it is refused with that reason.
struct RefusedEntry {
    std::string symbol;
    std::string origin;
    std::string reason;
};

// A law another translation unit proved, with its evidence, offered to the laws
// this unit states by an interface that passed the same checks. It is never
// relied on: this unit's kernel checks the evidence for this unit's own law,
// relative to this unit's own trusted laws where the proof supposes any, and a
// law it does not prove stays unproven (SPEC.md LAW-002, LAW-007, TRUSTED-002).
struct ImportedLaw {
    std::string origin; // the interface file, for the report
    artifact::LawRecord record;
};

// A law another translation unit proved and its interface has no room for
// (SPEC.md SCHEMA-100): why a unit that states it without a proof is refused.
struct OmittedLaw {
    std::string origin; // the interface file
    std::string name;
};

// Every contract the interfaces a unit imports record, at most one per symbol,
// and every law, with the names of those that they leave out.
struct Imports {
    std::vector<ImportedEntry> entries;
    std::vector<RefusedEntry> refused;
    std::vector<ImportedLaw> laws = {};
    std::vector<OmittedLaw> omitted = {};

    [[nodiscard]] const ImportedEntry* find(std::string_view symbol) const;
    [[nodiscard]] const RefusedEntry* refusal(std::string_view symbol) const;
};

// A standard-library model as a verification interface records it: the
// identity this compiler gives the model and the name a report shows (RFC 0020
// §10, TRUST.md TCB-LIB-010). The interface format itself names no model.
[[nodiscard]] artifact::Model library_model(source::RepresentationKind model);

// Whether `model` is one this compiler has, with the identity and the name this
// compiler gives it. A compiler of the same verification semantics gives every
// model both, so a record naming any other was not written by one (SPEC.md
// TUBOUND-005), and a model a report names is never a name an interface chose.
[[nodiscard]] bool known_library_model(const artifact::Model& model);

// The default floating-point environment as a verification interface records
// it among what a contract rests on, beside the library models: what another
// unit's claim on floating values holds only within (SPEC.md FLOAT-004).
[[nodiscard]] artifact::Model floating_environment_model();

// The contracts this unit proved, as its own verification interface records
// them (SPEC.md TUBOUND-002): each with its statement identity, whether it is total,
// and what it rests on, its own trusted laws, standard-library models and unsafe
// blocks and those of every contract of another unit it was proven through
// (TUBOUND-006, STDMODEL-018). A contract imported rather than proven here is not
// among them, and neither is one whose statement identity could not be computed.
[[nodiscard]] std::vector<artifact::Entry> exported_contracts(const Program& program, const TrustClosure& closure);

} // namespace cppl::obligations
