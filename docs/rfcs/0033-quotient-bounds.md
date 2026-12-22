# RFC 0033: Bounds through a quotient by an unknown divisor

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (V1 closure: Laws and kernel-checked proofs (G2), rule 19 `int_fact`; no row of its own). Implemented in C++L 1.2.0 at `cppl-kernel-0.14.0` and
`cppl-core-0.14.0`. The kernel's rule 19, `int_fact`, concludes a row of a
table of six closed propositions about a signed machine type's truncated
quotient and the representability of a product (`KERNEL.md` 11), each proven
true in every interpretation by `formal/rocq/IntFacts.v` (`int_row_sound`) with
no axiom and no admitted proof. Automation instantiates the rows
(`compiler/automation/src/quotients.cpp`) and takes cases on a value a table
of implications is premised on (`compiler/automation/src/tables.cpp`); the
kernel checks every step. No syntax is added.

## Summary

C++ code that multiplies safely checks a quotient first: `a > INT64_MAX / b`
before forming `a * b`, `quotient + 1` only once the divisor is known to be at
least 2. The kernel's linear arithmetic reads a quotient by a divisor that is
not a literal as an unknown, bounded only through its remainder (`KERNEL.md`
12), so it could not show such a product or sum stays within its type, and a
program that guards exactly as C++ requires was refused. The core gains six
proven facts about the truncated quotient at each signed machine type:

| Row | Name | Statement, for `x`, `d`, `a`, `c`, `b`, `e` of the type |
| --- | --- | --- |
| 0 | `quot_mul_fits_dividend` | `x != MIN -> mul_fits(quot(x, d), d)` |
| 1 | `quot_mul_fits_divisor` | `d != -1 -> mul_fits(quot(x, d), d)` |
| 2 | `mul_fits_toward_zero_nonneg` | `0 <= a -> a <= c -> mul_fits(c, b) -> mul_fits(a, b)` |
| 3 | `mul_fits_toward_zero_nonpos` | `a <= 0 -> c <= a -> mul_fits(c, b) -> mul_fits(a, b)` |
| 4 | `quot_antitone_divisor_nonneg` | `0 <= x -> 0 < d -> d <= e -> quot(x, e) <= quot(x, d)` |
| 5 | `quot_antitone_divisor_nonpos` | `x <= 0 -> 0 < d -> d <= e -> quot(x, d) <= quot(x, e)` |

With them `a <= INT64_MAX / b` gives `mul_fits(a, b)`: the quotient times `b`
fits (row 0, since `INT64_MAX` is not the least value), and `a` lies between
zero and the quotient (row 2). A divisor of at least 2 keeps `x / d` between
`x / 2` and zero (rows 4 and 5), which linear arithmetic bounds, so
`x / d + 1` and `x / d - 1` fit.

## Motivation

Programs that compute with 64-bit integers check before they multiply: a
product is formed only once `a <= INT64_MAX / b`, or its mirror image for the
sign at hand, has ruled out overflow. Programs that round a quotient half away
from zero move it by one once the remainder says so, and programs that
tabulate powers of ten build `power * 10` in a loop whose invariant states
`power` for each step. All three were refused: `a * b`, `quotient + 1` and
`power * 10` were not shown to stay within `int64`. Each is defined in C++ and
each guard is the one the C++ standard's rules require, so refusing them made
the verified subset refuse ordinary, correct C++ for a reason the user could
not act on.

## Goals

- Prove a product within its type from a guard through a quotient of the
  type's bound by one factor, in each sign case.
- Prove a quotient by a divisor of at least 2 moved one further from zero
  within its type, where the dividend's sign is known.
- Prove a value a loop invariant states case by case, `(step == k ==> power ==
  10^k)`, bounded where the step's range is a run of the table's values.
- Add nothing the kernel does not check, and no axiom.

## Non-goals

- Unsigned types: their quotients cannot overflow and their products wrap,
  so none of the rows is needed there.
- Nonlinear facts beyond these rows: the product of a quotient with anything
  but its divisor, or a bound of `x / d` by `x / c` for divisors not both
  positive.
- A general decision procedure for division.

## Proposed syntax

None.

## Static semantics

Rule 19 of `KERNEL.md` 11:

```text
                 int_row(k, ts) = P
(19) int_fact    ------------------------------
                 Γ; H ⊢ int_fact(k, ts) : P
```

`int_row(k, [int(w, signed)])` is defined for `k` below 6 and `1 <= w <= 64`
and is the row above at that type, a closed proposition: its variables are
bound by `Forall` and its premises are implications. Any other `k` or `ts` is
refused as malformed. The goal must be the row exactly.

## Runtime semantics

Unchanged. No check is added and the program is not changed: verification
erases as before.

## C++ interoperability

Unchanged.

## Safety

Each row is a theorem of `formal/rocq/IntFacts.v` about the model's
`Z.quot` and range test, proven for every machine width:

- the quotient of a value of the type by a divisor other than zero is a value
  of the type unless the dividend is the least value and the divisor `-1`
  (`quot_in_range`), and its product with the divisor lies between zero and
  the dividend (`quot_mul_between`, `mul_quot_in_range`);
- a factor between zero and another leaves the product between zero and the
  other's (rows 2 and 3, by `nia`);
- the quotient of a dividend not negative shrinks as a positive divisor grows
  (`quot_antitone_nonneg`, by `Z.div_le_compat_l`), and of one not positive
  grows toward zero (`quot_antitone_nonpos`).

`int_row_sound` proves every row true in every interpretation, and
`int_row_beyond` that no `k` of 6 or more has a row. `Checker.v`'s
`chk_sound` covers rule 19 with that theorem, and `Audit.v` requires all of
them closed under the global context.

The automation is untrusted. `quotient_evidence` instantiates rows with
`forall_elim` and discharges their premises with `implies_elim` and linear
arithmetic; `table_case_split` takes cases with `cond_elim` on `step <= c`
and uses an implication only where linear arithmetic proves its premise. The
kernel checks each step.

A table's analysis is begun only for a goal that mentions a variable the
table's conclusions mention, so the premise `step == 10` an implication's use
is attempted with does not spend the budget of 32 analyses. Before its cases it
supposes both sides of each conjunction in scope on their own, one level at a
time, each eliminated from its conjunction once, and arithmetic cites a fact by
such a hypothesis where one states it alone. Reached through conjunction
elimination at each use instead, every fact from a twenty-clause invariant
restates the invariant at each level above it: the evidence of the 19-row
power-of-ten table was 41.7 MB, past what `cppl-recheck` reads, and is 6.4 MB
this way. A conjunction offered again, as such a side is, is not taken apart
again, which keeps a search's view of its premises linear in their size. These
choose how evidence is shaped and never what it may conclude.

## Trust impact

The kernel grows by one rule and a six-row table (`kernel/src/int_facts.cpp`,
a transcription of `IntFacts.v`'s `int_row`); `tests/kernel/int_facts_test.cpp`
writes the rows again apart from it, and `tests/architecture/formal_model.sh`
compares the kernel's row count with the model's. The trusted computing base
gains that transcription (TCB-CORE-008) and nothing else. No axiom is added.

## Erasure

Unchanged.

## Diagnostics

Unchanged: an operation whose guard does not establish it is refused as
before, with the obligation that failed.

## Alternatives considered

- **Strengthen the linear translation of a quotient by an unknown.** The
  translation would have to state `d * q` for an unknown `d`, which is not
  linear; any finite case split on `d` leaves the general case.
- **Type narrowing.** A product of two `int64` unknowns does not fit any
  narrower type, and a guard through a quotient is not a range.
- **Rewrite the C++.** The guards are the standard, correct ones; refusing them
  is the defect.

## Drawbacks

A new kernel rule and core version: evidence and verification interfaces
written at `cppl-core-0.13.0` are not read at `cppl-core-0.14.0` and are
produced again.

## Testing strategy

- `tests/kernel/int_facts_test.cpp`: every row concludes itself at every
  signed machine width and nothing else; no row at unsigned, `@Z`, float or
  missing types or past the table; each row equal to its statement written
  again from `IntFacts.v`.
- The independent model and the generator of `KERNEL.md` 16 build `int_fact`
  derivations, perturbed, and require every accepted goal true in the model.
- `tests/unit/evidence_test.cpp`: `(int_fact ROW TYPE)` reads back and
  rechecks; another row or type is rejected. The fuzz seed
  `tests/fuzz/corpus/evidence/integer-table` is such evidence.
- `tests/unit/table_cases_test.cpp`: a conjunction is taken apart once,
  however often it is offered.
- `e2e_proof_evidence`: the fixture's evidence, the 19-row table's included,
  is read and accepted again by `cppl-recheck`; `e2e_quotient_bounds` holds it
  under a million forms, where citing the invariant's clauses through their
  conjunctions alone takes it to the 4194304 a document may hold.
- `e2e_quotient_bounds` and `negative_quotient_bounds`: the guards, the
  rounding and the table proven and run, and their twins refused (an
  off-by-one guard, a guard dividing by a divisor that may be zero, a guard of
  the wrong sign, `INT64_MIN / -1`, a divisor that may be 1, a remainder
  doubled past the type, a table one row past `int64`, a wrong row).
- Mutation entries for the rule's row and statement checks, the
  automation's premises, the analysis's relevance gate and the side
  suppositions that keep its evidence within what a document may hold.

## Compatibility

Programs verified before verify the same. Evidence and interfaces carry the new
core version.

## Unresolved questions

None.
