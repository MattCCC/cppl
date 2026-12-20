# Native declaration audit

The native check covers all **296,619** distinct keys in the pinned
[declaration index](IMPORT.md#corpus-and-verification-results).
The index includes theorem statements, definitions and signatures.
Only the [published C++L laws](README.md) have independent C++L evidence.

| Environment | Keys | Scope |
| --- | ---: | --- |
| Lean 4 | 279,034 | Public theorem declarations, including 230,560 in Mathlib modules |
| Rocq Stdlib | 9,853 | Imported arithmetic, list and permutation modules and dependencies |
| MathComp | 7,732 | The boot environment and its MathComp dependencies |

## Reproduce the audit

Prepare the compiled Mathlib checkout and pinned toolchain from the
[extraction instructions](IMPORT.md#reproduce-the-environments). Use the
pinned MathComp image with Podman. From the C++L repository root run

```sh
mkdir -p tmp/math-audits
bash tools/math/upstream-audit.sh tmp/mathlib tmp/math-audits
```

The command prints the fresh output directory to standard error. Keep it
outside version control. The script runs both native checkers and compares
the resulting D1 files against the pinned digests. It counts the combined
Stdlib and MathComp dump once. The standalone Stdlib file must match its
own pinned digest as well. A change to a declaration, its encoded type or
its dependency list requires review before updating a digest.

### Lean

`Extract.lean` visits theorem roots in sorted kernel-name order and
recursively visits the constants referenced in their types and bodies.
It starts with an empty kernel environment at trust level zero. Lean's
kernel checks the declarations, including inductive groups and opaque
values. The audit compares generated constructors, recursors and quotient
constants with the loaded environment. The encoder reads the checked
theorem types and proof references from the rebuilt environment.

Before replay, `AuditTests.lean` checks that the driver accepts a valid
proof of True, rejects that same proof at type False and rejects both
a missing dependency and an unexpected axiom.

The only axiom names encountered were `Classical.choice`, `Quot.sound`
and `propext`. The replay rejects an unexpected axiom, a missing dependency,
an unsafe or partial dependency, or a kernel error. These Lean assumptions
stay in the upstream environment.

### Rocq

The script runs `rocqchk -o` on all imported module roots in a container
with networking disabled. It reconciles the checker trace by qualified
name with **10,436 opaque constants**, **7,099 definitions** and **50
external signatures**. Module signatures may occur repeatedly in the
trace. Signature checking establishes well-formedness only.

The pinned run used predicative Set and no rewrite rules. Rocq reported
no axioms, type-in-type, unsafe fixpoints or assumed positivity. Its
separate diagnostic about index irrelevance listed eight inductive
types. The native run also retains the existing checks of assumptions
for selected Rocq inputs.

### Evidence boundary

`check-upstream.sh DIR` repeats digest, key and diagnostic checks on
stored output. It cannot certify a proof from a log. The native audit
is reproducible independently of the offline C++L build. Every selected
translation still requires its premises, definedness obligations,
C++L proof reconstruction and independent kernel replay.
