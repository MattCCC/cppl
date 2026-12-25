#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

// What C++ requires of an operation for its behavior to be defined, where the
// requirement is not already met by every value of the operand types (SPEC.md
// 29, 31, Annex T).
enum class Definedness : std::uint8_t {
    // A signed `+`, `-`, `*` or unary `-`: the exact result is a value of the
    // type (ARITH-006, DEFINEDBEHAVIOR-001).
    SignedOverflow,
    // `/` and `%`: the divisor is not zero (ARITH-007, DEFINEDBEHAVIOR-002).
    ZeroDivisor,
    // A signed `/` and `%`: the operands are not the least value and -1
    // (ARITH-007, DEFINEDBEHAVIOR-003).
    QuotientOverflow,
    // A conversion to a signed type that cannot hold every value of the
    // source type: the value is one it holds (ARITH-008).
    Conversion,
    // A store into a bit-field that cannot hold every value of the stored
    // type, signed or not: the value is one it holds, since C++ leaves the
    // bit-field's value implementation-defined otherwise (ARITH-008,
    // DECLCOVER-011).
    BitField,
    // An integer cast to an unscoped enumeration without a fixed underlying
    // type: the value is one of the enumeration's, those of the narrowest
    // integer type holding its enumerators, since C++ leaves the cast
    // undefined otherwise (ARITH-008, DECLCOVER-007).
    Enumeration,
    // `<<` and `>>`: the count is at least 0 and below the width of the
    // promoted left operand (ARITH-005, DEFINEDBEHAVIOR-004).
    ShiftCount,
    // A signed `<<` or `>>`: the shifted operand is nonnegative. Before
    // C++20 a left shift of a negative value is undefined and a right shift
    // of one implementation-defined; like a conversion to a signed type, it
    // is required in every mode (ARITH-005, ARITH-008, DEFINEDBEHAVIOR-005).
    NegativeShift,
    // A signed `<<`: the result is a value of the type, so no set bit is
    // shifted into or past the sign bit (DEFINEDBEHAVIOR-005).
    ShiftOverflow,
    // A read of a local declared without an initializer, where the path does
    // not know it has been assigned: it has been (DEFINEDBEHAVIOR-010,
    // STORAGE-004).
    Initialization,
    // A `-` of `@N`, or `@N(x)`: the exact result is a natural number
    // (SPEC.md 19.1). The domains are the integer type of width 0, which no
    // other condition here applies to: their arithmetic is exact.
    Natural,
    // An application of a verified pure function whose callers owe its
    // preconditions: they hold of the arguments (SPEC.md PURE-008). Only a
    // specification is searched for these; a body's call owes them where the
    // path makes it, as every verified call does.
    Precondition,
    // A floating `/`: the divisor is not a zero (SPEC.md FLOAT-003).
    FloatDivisor,
    // A floating `+`, `-`, `*`, `/`, unary `-` or narrowing conversion: the
    // result is an infinity only if an operand is one, and a NaN only if an
    // operand is one (FLOAT-003).
    FloatRange,
    // A floating value converted to an integer type: it is finite and the
    // type holds its truncation (FLOAT-003).
    FloatTruncation,
    // A payload of a std::optional, std::variant or std::expected read in a
    // specification: the value is in that payload's state (SPEC.md
    // STDMODEL-003 to STDMODEL-005, TRUST.md TCB-LIB-012). Only a specification
    // is searched for these; a body's read owes it where the path makes it,
    // as the summary of the read states.
    PayloadState,
    // An observation of a proof-only mathematical collection. Sequence
    // indexing owes a natural in-range index; map lookup owes membership.
    CollectionAccess,
    // Formal equality at a restricted verification type requires both values
    // to inhabit that type; the core equality itself remains at the base.
    FormalMembership,
    // A subscript embedded in a value or specification (STORAGE-005).
    ElementIndex,
};

// One operation an expression evaluates whose behavior is defined only under a
// condition.
struct DefinednessSite {
    const vir::Expr* operation = nullptr;
    Definedness kind = Definedness::SignedOverflow;
    // The conditions of the `?:` that select the operation within its
    // expression, outermost first, each with the outcome under which the
    // operation is evaluated. An operation in an arm C++ does not evaluate
    // owes nothing. `&&` and `||` select by routes and connectives instead
    // (see `collect` in definedness.cpp).
    std::vector<std::pair<const vir::Expr*, bool>> guards;
    // The definition a `Precondition` site applies.
    const GuardedDefinition* applied = nullptr;
};

// The operations `expression` evaluates, operands before the operation they
// belong to. A read of a local is not searched: its value was evaluated, and
// owed its conditions, where the local was written. A binding within the
// expression evaluates both operands. Control nodes such as loops and
// claims belong to the separate path walk.
// A call of a definition `guarded` holds is such an operation too.
[[nodiscard]] std::vector<DefinednessSite> definedness_sites(const vir::Expr& expression, Guarded guarded = nullptr);

// The first node of `body`, anywhere in it, that is such an operation, with no
// guards: whether and where one exists, never what it owes on a path.
[[nodiscard]] std::optional<DefinednessSite> first_definedness_site(const vir::Expr& body, Guarded guarded = nullptr);

// `operation`, which `expression` holds, with the conditions that select it there,
// as `definedness_sites` lists them for the operations it finds.
[[nodiscard]] std::optional<DefinednessSite> site_within(const vir::Expr& expression, const vir::Expr& operation);

// Whether C++ sequences the evaluation of `call` before the site's operation:
// the call is inside one of its operands, or inside a guard that selects it.
[[nodiscard]] bool sequenced_before(const DefinednessSite& site, const vir::Expr& call);

using TermLowerer = std::function<std::expected<kernel::Term, Failure>(const vir::Expr&)>;

// The same clause applications must be visible when proving the
// membership of a lookup result as when stating its collection binder.
struct IndexContext {
    const IndexApplications* applications = nullptr;
    std::size_t binders = 0;
};

// Defined in float_definedness.cpp (SPEC.md FLOAT-003): whether a kind is a
// floating operation's, the kinds a floating operation owes, the condition
// one owes unguarded, and what a failed one says.
[[nodiscard]] bool is_floating(Definedness kind);
[[nodiscard]] std::vector<Definedness> floating_definedness(const vir::Expr& expression);
[[nodiscard]] std::expected<kernel::Proposition, Failure> floating_condition(const DefinednessSite& site,
                                                                             const TermLowerer& lower);
[[nodiscard]] std::vector<std::string> explain_floating(const DefinednessSite& site);

// The condition a site owes, supposing each of its guards: `g1 -> ... -> c`.
[[nodiscard]] std::expected<kernel::Proposition, Failure> definedness_condition(const DefinednessSite& site,
                                                                                const TermLowerer& lower,
                                                                                const Program* program = nullptr,
                                                                                IndexContext indices = {});

// What a failed obligation for the site says: the operation, the condition
// and the types, then the rule it rests on.
[[nodiscard]] std::vector<std::string> explain(const DefinednessSite& site);

// The conjunction of the conditions of every operation `expression` would
// evaluate, or nothing when it evaluates none (SPEC.md ARITH-010).
[[nodiscard]] std::expected<std::optional<kernel::Proposition>, Failure> definedness_of(
    const vir::Expr& expression, const TermLowerer& lower, Guarded guarded = nullptr, const Program* program = nullptr,
    IndexContext indices = {});

// What the operations `expression` evaluates owe where the condition is an
// obligation of its own rather than part of what a specification states: as
// `definedness_of` gives it, and where constants decide every condition, those
// conditions all the same. So such an obligation exists exactly where an
// operation owes a condition, which the coverage audit counts from the
// expression alone.
[[nodiscard]] std::expected<std::optional<kernel::Proposition>, Failure> owed_definedness(
    const vir::Expr& expression, const TermLowerer& lower, Guarded guarded = nullptr, const Program* program = nullptr);

// What a C++ condition in a specification states: that every operation it
// would evaluate is defined, and that it is true. A condition with no such
// operation states exactly its truth, as it always has (SPEC.md ARITH-010).
[[nodiscard]] std::expected<kernel::Proposition, Failure> specified(const vir::Expr& condition,
                                                                    const TermLowerer& lower, Guarded guarded = nullptr,
                                                                    const Program* program = nullptr);

// The conjunction of two requirements, either of which may be nothing.
[[nodiscard]] std::optional<kernel::Proposition> conjoined(std::optional<kernel::Proposition> left,
                                                           std::optional<kernel::Proposition> right);

// `stated`, owed together with `requirement` when there is one.
[[nodiscard]] kernel::Proposition requiring(std::optional<kernel::Proposition> requirement, kernel::Proposition stated);

// What a specification states, and what it requires to be defined: that every
// operation C++ would evaluate of it is, under the outcomes that select it
// (SPEC.md ARITH-010, SPECEXPR-002). What it states always implies what it
// requires. `truth` is what it states where its requirement holds, and states
// nothing of definedness: `stated` holds exactly where `required` and `truth`
// both do, and with nothing required `truth` is `stated` itself. A connective
// reads an operand's truth wherever it restates the operand, so no operand's
// requirement is restated once for every connective above it.
struct Specification {
    kernel::Proposition stated;
    std::optional<kernel::Proposition> required;
    kernel::Proposition truth;
};

enum class Combination : std::uint8_t { Conjunction, Disjunction, Implication, Equivalence };

// The most nodes, of its propositions and of the terms in them, a
// specification's connective may state: past it, the specification is refused
// before it is built, and nothing is assumed in its place. Each connective
// restates its first operand's truth in what it requires, so an operand nested
// under `n` connectives may be restated up to `n` times, and an equivalence
// restates both operands twice; this bounds what such a chain allocates.
inline constexpr std::uint64_t kMaxSpecificationNodes = std::uint64_t{1} << 20U;

// The nodes of `proposition` and of every term it states, counted no further
// than `cap`.
[[nodiscard]] std::uint64_t proposition_nodes(const kernel::Proposition& proposition, std::uint64_t cap);

// Two specifications joined by a connective. Its first operand's requirement
// is owed whatever the outcome: a disjunction or implication owes it beside
// what it states, so that a true second disjunct or a false premise never
// hides an undefined first operand (EXPR-016). The second's is owed where the
// first selects it: where a conjunct or premise holds, where a disjunct fails
// (BOUNDARYEX-001); an equivalence owes both. Refused, at `location`, where
// the joined specification would state more than kMaxSpecificationNodes.
[[nodiscard]] std::expected<Specification, Failure> combine(Combination combination, Specification left,
                                                            Specification right,
                                                            const source::SourceLocation& location);

// `specified`, with its requirement beside it.
[[nodiscard]] std::expected<Specification, Failure> specification(const vir::Expr& condition, const TermLowerer& lower,
                                                                  Guarded guarded = nullptr,
                                                                  const Program* program = nullptr,
                                                                  IndexContext indices = {});

// The same, for a proposition already lowered from `expression`.
[[nodiscard]] std::expected<kernel::Proposition, Failure> specified(const vir::Expr& expression,
                                                                    kernel::Proposition stated,
                                                                    const TermLowerer& lower, Guarded guarded = nullptr,
                                                                    const Program* program = nullptr);

} // namespace cppl::obligations::detail
