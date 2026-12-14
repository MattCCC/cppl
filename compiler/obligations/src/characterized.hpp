#pragma once

// Contract-characterized application (SPEC.md SPECEXPR-006): which verified
// pure functions a contract clause may apply although the formal core does
// not unfold their bodies, and how a clause that applies one is stated.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <vector>

namespace cppl::obligations::detail {

// A contract clause as stated, with the characterized applications it makes.
struct Clause {
    kernel::Proposition proposition;
    Applications applications;
};

// Lowers a contract clause over `binders`. Each application of a
// characterized function it makes is stated by a binder of its own, of which
// the clause supposes what the function's contract states at the
// application's arguments where its preconditions hold, and that applications
// at equal arguments are equal; the application owes the preconditions where
// it is evaluated. An application of a candidate that is not characterized,
// or one inside a quantifier's body, is refused with the reason. A clause
// that applies none is stated exactly as `lower_predicate` states it.
[[nodiscard]] std::expected<Clause, Failure> lower_clause(const vir::Expr& expression, const Program& program,
                                                          const DefinitionMap& definitions, std::size_t binders);

// `clause` with `extra`, a proposition over the clause's binders, conjoined to
// what it states, inside the binders and premises of its applications.
[[nodiscard]] kernel::Proposition conjoined(const kernel::Proposition& clause, const Applications& applications,
                                            kernel::Proposition extra);

// `term`, stated over `values.size()` binders and then `inner` more, with each
// of the former replaced by its value: what an application's argument is once
// the clause is instantiated at `values` and its applications' binders are
// the innermost.
[[nodiscard]] kernel::Term specialize_term(kernel::Term term, const std::vector<kernel::Term>& values,
                                           std::size_t inner);

// Adds to `applied` each candidate for characterization (`program.shaped`)
// that `clause` applies and it does not already hold.
void collect_applied(const vir::Expr& clause, const Program& program, std::vector<std::string>& applied);

// The functions of one unit just established, by their contracts' indices:
// one, or a recursion group. Decides which of them are characterized,
// recording each in `program.characterized` or, with the reason it is not, in
// `program.uncharacterized`. Only candidates (`program.shaped`) are decided.
void characterize(Program& program, const std::vector<std::size_t>& contracts,
                  const std::vector<const vir::Function*>& functions, const DefinitionMap& definitions);

} // namespace cppl::obligations::detail
