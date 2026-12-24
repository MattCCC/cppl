# Validating the native semantics and auditing the native proofs

The native kernel correspondence
([TRUST.md 5.5](../../docs/TRUST.md#55-native-kernel-correspondence-m7)) is
proven about the kernel's C++ source as `NativeCxxSemantics.v` interprets it.
Two gates check what such a proof cannot establish about itself:

| Gate | Question | Nature of the result |
| --- | --- | --- |
| `verify_native_semantics.sh` | Does the interpretation agree with ISO C++? | evidence within stated bounds |
| `verify_native_obligations.sh` | Do the theorems state what is required, without hidden assumptions? | checked by Rocq |

Neither gate proves the correspondence. Both are deterministic, need only Rocq,
the host compiler, bash and awk, and fail when an input or a result is missing.
`make ci-native-kernel` runs both, and the mutation tests of section 3.

## 1. Semantics gate

```sh
tools/formal/verify_native_semantics.sh [host|formal|all]
```

A *probe* is a C++ function of three integers. Probes are kept in
`tests/formal/semantics/probes` and `kernel_probes`; those for integer
arithmetic are generated. The host compiler and `NativeCxxParser.v` read the
same text of a probe, and three answers are compared for every state:

1. The **reference** (`reference/`) is a separate program that states the
   outcomes ISO C++ permits. It includes neither the kernel nor the Rocq model;
   the gate checks this.
2. The **trace** records the compiled probe. Every state runs in a worker
   process under the sanitizers. For enumerated states, the run is repeated with
   each of its allocations refused in turn. A separately built executable
   without sanitizer instrumentation also runs every state for which no
   reference alternative permits undefined behavior. It receives only those
   keys and sweeps its own allocations. If the compiler accepts
   `-fno-allocation-dce`, the gate uses it to retain allocation calls
   during this sweep. Its trace must match the reference
   independently, including order and completeness of the keys. A silent
   sanitizer run never admits a key to this second comparison. Both checks
   are finite and depend on the accuracy of the reference.
3. Rocq evaluates the **interpreter** on the same inputs. Its allocation sweep
   rejects the first request of each library operation in turn. No intermediate
   state of an operation escapes. `denial_at_first_request` proves that a
   refusal later in the same operation yields the same allocation failure.
   Length errors remain separate.

States are enumerated exhaustively within the bounds given in the reference.
Outside them they are sampled reproducibly: `CPPL_SEMANTICS_SEED` sets the seed
and `CPPL_SEMANTICS_SAMPLES` the number of samples.

`CPPL_SEMANTICS_JOBS` bounds concurrent work when compiling the
reference, building and running probes and checking the Rocq comparison.
The [CI settings](../../docs/CI.md#native-kernel-refinement-checks-m7)
also describe how mutation runs share this limit. A failed compilation
stops submission of new work once the queue observes the failure. The
gate waits for the remaining compilers and skips linking that program.

### Coverage accounting

`primitives.tsv` has one row for each probe, with its area, the clauses of the
standard it tests, its possible outcomes, and the status of the Rocq semantics:

| Status | Meaning | What is proven |
| --- | --- | --- |
| `exact` | same outcome as C++ | equality on every state |
| `unspecified` | the standard permits several outcomes | the outcome is a permitted one |
| `conservative` | `Undefined` on some defined states | equal or `Undefined`, and `Undefined` at least once |
| `refused` | `Undefined` on every state | exactly that |
| `defect` | an outcome C++ does not permit | the difference is present |
| `unmodeled` | not evaluated by the semantics | nothing |

All five probes in `ownership.cpp` run on the host. Their translation unit
uses in-place construction of an element with a user-defined constructor,
outside the fragment of `std::vector::emplace_back` the interpreter handles.
`unsupported_ownership` checks the exact elaboration refusal. The other
translation units must elaborate and each evaluated probe must resolve to
its own definition.

`conservative` and `refused` can make a true theorem unprovable, but not a false
one provable. `defect` can do both. The gate fails when a status does not match
the semantics, in either direction.

`SemanticCoverage.v` collects the C++ forms used by the kernel from the syntax
trees. `residual.tsv` must list exactly those that no `exact`, `unspecified` or
`conservative` probe uses.

`SemanticVerdicts.v` and `SemanticFacts.v` interpret the source of `check` on
every row of `tests/kernel/check_edges.tsv` and of the integer and
floating-point fact tables, and compare the verdicts with those of the model.
`verdict_defects.tsv` must list exactly the rows on which they differ.

## 2. Obligations gate

```sh
tools/formal/verify_native_obligations.sh              # report
tools/formal/verify_native_obligations.sh --complete   # completion gate
tools/formal/verify_native_obligations.sh --update     # rewrite the lock files
```

`audit/NativeObligations.v` states the required results independently of the
development that proves them. `audit/obligations.tsv` maps each statement to the
theorem that proves it, or to `-` if there is none.

| Check | What it rejects |
| --- | --- |
| type of the registered theorem | a weaker conclusion, an additional premise, an omitted outcome, an assumed refinement |
| witness for the premises of an endpoint | a vacuous theorem |
| `says_more` | a conclusion that repeats a premise or holds trivially |
| `Print Assumptions` | axioms, admitted proofs, unchecked recursion |
| `unsafe.awk` | any command that disables a check of Rocq, whether or not a theorem depends on it |
| `relations.awk` | a refinement premise that is unrecorded, not discharged by the named theorem, or discharged by itself |
| `statements.lock` | a changed or removed statement among the theorems in `Audit.v` and its `Audit*.v` imports |
| `specification.lock` | a changed definition that a registered statement depends on |

The default mode reports unresolved obligations. `--complete` also fails if an
obligation is open, a `defect` is recorded, a theorem is not audited and locked,
or the semantics gate has not passed on the same tree. An obligation is closed
only by proving it; its statement must not be weakened.

A theorem counts as audited where a `Print Assumptions` of an `Audit*.v` names
it by its module. One command may name several: Rocq then walks what they share
once, which matters for theorems about a host, where one walk takes about 90
seconds. A conjunction made of them does not count, because the gate reads and
locks the statement of each name.

`audit/residual_trust.tsv` lists what remains trusted. Every run prints it.

## 3. Mutation tests

```sh
tools/formal/test_native_semantics.sh [host|formal|all] [mutation...]
tools/formal/test_native_obligations.sh
```

The first script changes the kernel, a probe or the Rocq semantics in a copy of
the tree, as listed in `tests/formal/semantics/mutations.tsv`. The named probe
must detect each change. The second gives the audit invalid proofs, circular
premises and altered specifications from `tests/formal/obligations`. Each must
be rejected for the expected reason. A mutant that does not build is a test
error, not a detected mutant.

## 4. Maintenance

- **New C++ form in the kernel.** The gate names it. Add a probe, its reference
  and its row in `primitives.tsv`, or record the reason in `residual.tsv`.
- **Changed semantics.** The gate names every row whose status no longer
  matches. Update those rows.
- **New proof.** Enter the theorem in `obligations.tsv`. If it depends on a
  refinement relation, record the relation in `relations.tsv`.
- **Intended change of a statement or definition.** Run `--update` and review
  the difference in the lock files.
