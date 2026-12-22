# AGENTS.md

This file defines mandatory rules for AI agents and automated coding tools working on CPPL.

These rules are repository invariants.

They apply to:

- code generation
- refactoring
- bug fixing
- tests
- compiler changes
- proof-system changes
- language changes
- architecture changes
- documentation changes
- dependency changes
- performance work
- automated migrations

When these rules conflict with convenience, speed, local test success, or milestone pressure, these rules win.

---

# 1. Project mission

CPPL is the formal verification platform. Its C++ language extension, C++L, is a source-compatible C++ superset for expressing formal intent as machine-checkable Laws, proving that implementations satisfy those Laws, and erasing proof-only information before ordinary native compilation through Clang/LLVM.

Existing valid supported C++ should compile under C++L with zero source changes unless the user explicitly opts into verification features.

The target pipeline is:

```text
formal intent
    ↓
C++L source
    ↓
formal elaboration
    ↓
verification IR
    ↓
proof obligations
    ↓
automation / explicit proofs
    ↓
small trusted proof kernel
    ↓
PROVEN
    ↓
proof erasure
    ↓
ordinary C++
    ↓
Clang / LLVM
    ↓
native binary
```

Do not introduce architecture that undermines this model.

---

# 2. C++ superset invariant

C++L is a genuine C++ superset.

```text
C++ ⊂ C++L
```

Supported ordinary C++ must remain valid C++L.

Mandatory rules:

- C++L-specific words should be contextual, not globally reserved, unless `docs/SPEC.md` explicitly requires otherwise.
- Existing C++ keywords take precedence.
- Do not repurpose existing C++ keywords for unrelated C++L semantics.
- Do not reinterpret valid supported C++ syntax.
- Do not create a second incompatible C++ template system.
- Do not create a new mandatory native ABI without explicit architectural approval.
- Prefer Clang as the authority for ordinary C++ semantics.

Before adding syntax, check:

- current C++ keywords
- future/draft C++ keywords where known
- declaration ambiguity
- template ambiguity
- macro interaction
- module interaction

Preserve:

```text
valid supported C++
    remains
valid C++L
```

---

# 3. Laws are specifications

A `law` is formal intent.

A Law is not:

- a test
- a fixture expectation
- documentation
- an assertion
- a heuristic
- a Boolean helper
- a solver hint

Never weaken, remove, bypass, or reinterpret a Law merely because an implementation cannot prove it.

If implementation and Law disagree:

```text
1. determine intended semantics
2. determine whether implementation is wrong
3. determine whether Law is wrong
4. fix the incorrect layer
```

Never change theorem meaning merely to make tests pass.

Tests encode semantics.

They do not define semantics.

Fixture majority does not define language behavior.

---

# 4. Verification status invariant

C++L must preserve these distinctions:

```text
PROVEN
TRUSTED
RUNTIME-CHECKED
UNSAFE
UNVERIFIED
UNRESOLVED
```

Never silently convert:

```text
UNRESOLVED → PROVEN
TRUSTED    → PROVEN
UNSAFE     → PROVEN
UNVERIFIED → PROVEN
```

Never treat:

```text
proof failure
```

as:

```text
warning
runtime assertion
automatic trust
implicit skip
successful verification
```

`PROVEN` must mean proven according to the current formal system.

---

# 5. Single proof authority

There must be one final authority for theorem validity:

```text
the trusted proof kernel
```

Not:

```text
kernel
OR solver
OR frontend
OR AI
OR runtime assertion
OR passing test
```

Automation may propose evidence.

Only the kernel decides whether that evidence is valid.

This principle applies to:

- SMT solvers
- tactics
- proof search
- simplifiers
- rewriters
- AI-generated proofs
- frontend elaboration

Preferred model:

```text
complex producer
    ↓
candidate proof / certificate
    ↓
small trusted checker
    ↓
accept / reject
```

---

# 6. Trusted Computing Base invariant

The Trusted Computing Base must remain as small as practical.

Any change that enlarges the TCB must:

1. be explicit;
2. update `TRUST.md`;
3. include rationale;
4. include negative tests;
5. be called out in review.

Preferred direction:

```text
trusted
    ↓
independently checked
```

not the reverse.

No component may silently introduce logical truth.

Any axiom or trusted assumption must be explicit and machine-visible.

---
