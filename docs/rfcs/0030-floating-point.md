# RFC 0030: Floating point as its own sort, on a proven IEEE 754 model

## Status

Accepted. [Machine arithmetic status](../STATUS.md#machine-arithmetic-status)
records the implementation. Its rules are `SPEC.md` FLOAT-001 to FLOAT-004 as 1.1.0 froze
them. The model this RFC rests on is written and checked:
`formal/rocq/FloatRound.v`, `formal/rocq/FloatOps.v`, `formal/rocq/FloatEncode.v`
(the kernel's literal encoding), `formal/rocq/FloatCell.v` and
`formal/rocq/FloatKernel.v` (the kernel's evaluation) and
`formal/rocq/FloatExamples.v`, whose main theorems `formal/rocq/Audit.v` prints
and `tools/formal/check.sh` requires to be closed under the global context.
The literal encoding, the evaluation, the term formers and the `float_fact`
rule below are fixed, and the core is extended with them
(`formal/rocq/FloatFacts.v`, Implementation 3), so the kernel side can be
built against them. Two questions are decided (see
Decisions).
The kernel implements the core (Implementation 4), and the bridge
(Implementation 5) lowers `float` and `double` onto it where the driver
establishes the target assumption: literals, `+`, `-`, `*`, `/`, unary `-`,
the six comparisons, conversions between the two formats and to and from
integer types, and updates of a local, member or element. Each operation owes
its FLOAT-003 condition where it is evaluated; one on literals is decided by
the kernel's evaluation, and one on symbolic operands is proven from the rows
of `float_fact` where literal bounds in scope make it defined, and left
unproven otherwise.
`SPEC.md` 30, COVERAGE-012 and Annex X.2 (CONSTRUCT-002) are met
(`e2e_floating_values`, `negative_floating_values`). The bridge also
handles floating selections by checking the two paths separately, including
in ghost initializers (`e2e_floating_selections`, `negative_floating_selections`).
The supported comparisons of a three-way result are covered separately
by `e2e_floating_forms` and `negative_three_way`.

## Summary

`float` and `double` become types of the formal core whose values are the
values of IEEE 754 binary32 and binary64: signed zeros, signed infinities, one
NaN, and finite values. They are never real numbers (FLOAT-002). Each
arithmetic operation means "round the exact result to nearest, ties to even",
with the IEEE special cases. The kernel decides a concrete operation by
evaluating it exactly, by an integer algorithm proven equal to the model. It
states classification and comparison as Boolean primitives, and uses only facts
proven of the model about symbolic floating-point terms. Linear arithmetic,
real-number identities and rewriting by algebraic laws never apply to them. A
conversion to an integer type owes its definedness, as C++ requires. All of
this holds only on a target whose `float` and `double` are IEC 559 binary32 and
binary64, evaluated without excess precision or contraction, in the default
floating-point environment. The bridge establishes that for each translation
unit and refuses otherwise.

## Motivation

The verified subset refuses every floating-point value (`clang/src/expressions.cpp`:
"floating-point values are not modeled"). `docs/SPEC.md` 30 (FLOAT-001,
FLOAT-002), COVERAGE-012, EDGECASE-025 to EDGECASE-027 and Annex X.2 require
floating arithmetic to be verified under its runtime semantics: rounding,
precision, NaN, infinity, signed zero and the target's behavior. A verifier may
not treat `double` as the reals. Doing that needs a model of IEEE 754 binary
arithmetic that:

- states the rounding exactly;
- is computable, so that a concrete operation is decided rather than assumed;
- carries proofs of the properties automation would use.

The model has to be self-contained: the Coq model may use no external library
(no Flocq), and no axiom. The kernel has no real numbers, and gains none.

## Goals

- A floating-point type former for binary32 and binary64, whose values are
  exactly the model's (`FloatOps.float` with `valid`).
- Concrete operations evaluated exactly, so `0.1 + 0.2 == 0.3` is decided
  false, and `0.1 + 0.2 > 0.3` true, by normalization.
- Classification (`is_nan`, `is_inf`, `is_finite`, sign) and comparisons
  (`<`, `<=`, `==`, unordered) as Boolean primitives, so that C++ conditions
  over floats are ordinary propositions at `u1`.
- Conversions from integers (rounded) and to integers (truncated, owing their
  definedness, C++ [conv.fpint]), and between binary32 and binary64.
- Symbolic facts only from a fixed table of theorems proven of the model.
- A target probe that establishes, or refuses, the IEC 559 assumption.

## Non-goals

- Real-number reasoning, error bounds, intervals or any abstraction of a float
  by a real.
- `long double`, `__float128`, `_Float16`, `std::bfloat16_t` and other formats.
  The format record makes each one a definition, but the target facts and the
  bridge are not proposed here.
- Rounding modes other than to nearest, the floating-point environment
  (`<cfenv>`), exception flags and traps.
- NaN payloads and the sign of a NaN, the bits of a value (`std::bit_cast`,
  `memcpy`, unions), and `std::signbit` or `std::copysign` of a NaN.
- Library functions (`std::sqrt`, `std::fma`, `std::nextafter`, ...). Each
  needs a model of its own, and the stdlib models are a separate step.
- Three-way comparison `<=>` of floats (`std::partial_ordering`).
- Fast-math semantics in any form.

## The model

All of it is in `formal/rocq`, over `Z` and Coq's standard library only.

**Formats** (`FloatRound.v`). A format is a record of three integers: `prec`
(significand bits), `emin` (the exponent of the least subnormal) and `gmax`
(the spacing of the largest binade, in units of the least subnormal).

- binary64 is `Format 53 (-1074) 2045`.
- binary32 is `Format 24 (-149) 253`.

A finite value is an integer `w`, counted in units of `2^emin`.

- `representable f w`: `w` is a multiple of its own spacing, `2^cexp(w)`,
  where `cexp(w) = max(0, log2|w| - prec + 1)`, and that spacing is at most
  `2^gmax`.
- `fmax f`: the largest finite value.
- `threshold f`: twice the boundary at which rounding overflows, that is,
  `fmax` plus half the last spacing.

**Rounding** (`FloatRound.v`). `round_pos f N D` rounds the exact positive
quotient `N / D` to nearest, ties to even. The result is `None` exactly when
it overflows. The declarative statement it meets is:

- `nearest f N D w`: `w` is representable, and no representable value is
  strictly closer to `N / D`;
- `ties_even f N D w`: of two equally close values, `w` is the one with an
  even significand.

Both compare `|N - w·D|` without division.

**Values and operations** (`FloatOps.v`):

- `float ::= FZero s | FInf s | FNaN | FFin w`. NaN carries neither a sign nor
  a payload.
- `round f z N D` signs the result of `round_pos`. Zero is `FZero z`, with `z`
  the sign the operation fixes for an exact zero. A nonzero quotient that
  underflows to zero keeps its own sign. An overflow is a signed infinity.
- An operation's `outcome` is either a value the IEEE special cases fix
  (`Exact`) or an exact quotient to round (`Rounded z N D`).
- `fadd`, `fsub`, `fmul`, `fdiv`, `of_int` and `fconvert` evaluate the
  outcome. `fadd_rel`, `fmul_rel`, `fdiv_rel`, `of_int_rel` and
  `fconvert_rel` relate the outcome to every value the inductive `rounds`
  allows. `rounds` states the rounding with no algorithm.
- `trunc` (conversion to an integer, toward zero) and `to_int_defined`
  (finite, and its truncation in the target's range).
- `fcompare`, `flt`, `fle`, `feq` and `funordered`. NaN is unordered with
  everything, itself included, and `+0 == -0`.

**Theorems**, each closed under the global context. The 31 in bold are those
`Audit.v` prints the assumptions of:

| Property | Theorems |
| --- | --- |
| Rounding is correct: representable, nearest, ties to even | **`round_pos_correct`**, `round_unbounded_nearest`, `round_unbounded_ties`, `round_unbounded_representable` |
| Rounding is unique, so the relation and the evaluator agree | **`round_pos_unique`**, **`round_rounds`**, **`rounds_round`**, **`eval_holds`** |
| Overflow is exactly at the threshold | **`round_pos_none`** |
| Each operation's relation is its evaluator | **`fadd_correct`**, **`fmul_correct`**, **`fdiv_correct`**, **`of_int_correct`**, **`fconvert_correct`** |
| Results are values of the format | `round_valid`, `fadd_valid`, `fmul_valid`, `fdiv_valid`, `fconvert_valid` |
| Monotonicity | **`round_pos_monotone`**, **`round_monotone`**, **`fadd_monotone`**, **`fmul_monotone`**, **`of_int_monotone`** |
| Exactness | **`round_pos_exact`**, **`round_exact`**, **`fmul_one_r`**, **`fadd_zero_r`**, **`of_int_exact`**, **`fmul_one_r_binary64`**, **`of_int_exact_binary64`**, `fmul_one_r_binary32`, `of_int_exact_binary32` |
| Commutativity | **`fadd_comm`**, **`fmul_comm`** |
| NaN, infinities and signed zeros | `fadd_nan_l`, `fadd_nan_r`, `fadd_inf_opposite`, `fadd_inf_same`, `fadd_inf_finite`, `fadd_zeros`, **`fadd_cancel`**, `fmul_nan_l`, `fmul_nan_r`, `fmul_zero_inf`, `fmul_inf_zero`, `fmul_inf_inf`, `fdiv_nan_l`, `fdiv_nan_r`, `fdiv_zero_zero`, `fdiv_inf_inf`, `fdiv_by_zero`, `fdiv_by_inf`, `fadd_finite_not_nan`, `fmul_finite_not_nan`, `fdiv_finite_not_nan`, `round_sign`, **`fmul_sign`**, **`fdiv_sign`** |
| Comparisons | `feq_nan_l`, `feq_nan_r`, `feq_zeros`, `funordered_nan`, `flt_irrefl`, `flt_finite`, `fle_finite`, **`flt_trans`**, **`fle_total`** |
| Truncation | **`trunc_spec`** |

`FloatExamples.v` evaluates concrete operations by computation:

- 0.1 is `0x1.999999999999ap-4`;
- 0.1 + 0.2 is `0x1.3333333333334p-2`, which is neither equal to nor less
  than 0.3;
- 1/3, the ties of `2^53 + 1` and `2^53 + 3`, subnormal ties and the signs
  they keep;
- overflow at exactly half a spacing past the largest value;
- the special cases: `inf - inf`, `0/0`, `1/-0`;
- truncation;
- binary32's `0.1f`, and conversions in both directions between the formats.

## Proposed syntax

None. Floats are written in C++, and contracts use C++'s operators on them.
`x == y` in a contract is C++'s `==` (`feq`), under which NaN is unequal to
itself.

## Static semantics

### Types (`KERNEL.md` 2, and a new section beside 3)

```text
T ::= ... | float(F)       F in {binary32, binary64}
```

The values of `float(F)` are the model's `float` values that are `valid F`:

- `FZero s` and `FInf s`, each with sign `s`;
- `FNaN`;
- `FFin w`, with `w` nonzero and representable.

`float(F)` is distinct from every integer type and from `@Z`. A value reaches
an integer type only through `ftrunc`, and an integer reaches `float(F)` only
through `fof_int`. No rule relates a float to a real number, and no type of
the core is the reals.

### Terms and primitives (`KERNEL.md` 4, 5)

```text
t ::= ... | flit(F, b)          F in {binary32, binary64}; b the canonical encoding of a value of F
        | fprim(op, T, ts)    op a float primitive; T its annotation type
```

#### The term formers (fixed)

The core version becomes `cppl-core-0.12.0`, with eight term formers instead
of six:

- `flit(F, b)` is well typed, at `float(F)`, exactly when `b` is canonical
  (`canonicalb`). Its value is `decode F b`. In C++ it is
  `FloatLiteral { FloatFormat format; std::uint64_t bits; }`.
- `fprim(op, T, ts)` is a float primitive. In C++ it is
  `FloatPrim { FloatOp op; Type type; std::vector<Term> arguments; }`, with
  its own enumeration. These are its 16 members, in this order:
  `FAdd, FSub, FMul, FDiv, FNeg, FEq, FLt, FLe, FUnord, IsNan, IsInf,
  IsFinite, Signbit, FOfInt, FTrunc, FConvert`.
  The integer `prim` and its `PrimOp` do not change, so no integer fold, rule
  or translation sees a float.
- The annotation `T` follows the integer `prim`. For the arithmetic, the
  comparisons and the classification, it is the operands' type `float(F)`.
  For a conversion, it is the target: `float(F)` for `fof_int` and
  `fconvert`, and a machine integer type `int(w, s)`, `1 <= w <= 64`, for
  `ftrunc`. A conversion's source type is its operand's.
- A float value carries its format beside the model's value, so `ftrunc` and
  `fconvert` read the source format from the operand.

The evidence formers gain `float_fact` (Rules, below).
`tests/architecture/formal_model.sh` also compares the number of `FloatOp`
members with the model's float primitives.

#### The literal encoding (fixed)

A float literal carries its format `F` and one unsigned integer `b`. `b` is
the IEEE 754 interchange encoding of the value (IEEE 754-2019 3.4), so the bit
pattern a C++ `double` or `float` holding the value has:

| format | width of `b` | sign `s` | biased exponent `E` | trailing significand `T` |
| --- | --- | --- | --- | --- |
| binary64 | 64 bits | bit 63 | bits 62..52 (11 bits) | bits 51..0 (52 bits) |
| binary32 | 32 bits | bit 31 | bits 30..23 (8 bits) | bits 22..0 (23 bits) |

The kernel holds `b` in a `std::uint64_t`. For binary32, the high 32 bits are
zero.

`FloatEncode.v` states the encoding of any format with three derived
constants. `hp = 2^(prec-1)` is the weight of `E`'s least bit (2^52, 2^23).
`top = gmax + 2` is `E` all ones (2047, 255). `span = (top + 1)·hp` is the
weight of the sign bit (2^63, 2^31). Then `b = s·span + E·hp + T`, with
`0 <= T < hp` and `0 <= E <= top`.

**Meaning** (`decode`), in units of the least subnormal (2^-1074 and 2^-149):

| `E` | `T` | value |
| --- | --- | --- |
| `top` | `0` | `FInf s`: +inf or -inf |
| `top` | not `0` | `FNaN` |
| `0` | `0` | `FZero s`: +0 or -0 |
| `0` | not `0` | `FFin (±T)`: a subnormal |
| `1` to `top - 1` | any | `FFin (±(hp + T)·2^(E-1))`: a normal value |

**Canonical** (`canonicalb`). `b < 2·span`, so it fits the format's width.
A NaN is canonical only as `top·hp + hp/2`, the positive quiet NaN with no
payload: `0x7FF8000000000000` for binary64 and `0x7FC00000` for binary32.
Every other pattern of the width is canonical, including both zeros and both
infinities. The kernel refuses a non-canonical literal as malformed.

**Encoding a value** (`encode`), as the kernel writes the result of a fold:

- `FZero s` is `s·span`.
- `FInf s` is `s·span + top·hp`.
- `FNaN` is `top·hp + hp/2`.
- `FFin w` is `s·span + c·hp + m`, where `s = (w < 0)`, `c = cexp(w)` and
  `m = sig(w)`. For a subnormal, `c = 0` and `m < hp`, so `E = 0` and
  `T = m`. Otherwise `m >= hp`, so `E = c + 1` and `T = m - hp`.

**Proven** (`FloatEncode.v`; the first four audited):

- `decode_valid`: every `b` denotes a value of the format.
- `encode_decode`: `decode (encode x) = x` for every value `x`.
- `encode_canonical`: `encode x` is canonical.
- `decode_encode`: `encode (decode b) = b` for every canonical `b`.
- `encode_inj` and `decode_inj` follow: two canonical literals of one format
  denote the same value exactly when their `b` are equal. So
  `Eq(float(F), flit(F, b1), flit(F, b2))` is decided by `b1 == b2`, and the
  term order compares `(F, b)`.

`FloatExamples.v` checks the layout against IEEE 754 by computation:

- `span`, `hp` and `top` are `2^63`, `2^52` and `2^11 - 1` for binary64, and
  `2^31`, `2^23` and `2^8 - 1` for binary32;
- 0.1 is `0x3FB999999999999A`, 0.1 + 0.2 is `0x3FD3333333333334`, 1.0 is
  `0x3FF0000000000000`;
- the largest finite value is `0x7FEFFFFFFFFFFFFF`, the least subnormal is
  `0x1`, and -0 is `0x8000000000000000`;
- the infinities are `0x7FF0000000000000` and `0xFFF0000000000000`, and NaN
  is `0x7FF8000000000000`;
- `0x7FF0000000000001` denotes NaN but is not canonical;
- 0.1f is `0x3DCCCCCD`, NaN in binary32 is `0x7FC00000`, and 1.0f is
  `0x3F800000`.

**The bridge** writes `b` as `std::bit_cast<std::uint64_t>` (or
`std::uint32_t`) of the value the compiler gave the literal, and replaces any
NaN by the canonical one. That is a reinterpretation of bits, with no host
floating-point arithmetic (TCB-CORE-008).

| `op` | operands | result | value (the model's) |
| --- | --- | --- | --- |
| `fadd` `fsub` `fmul` `fdiv` | `float(F), float(F)` | `float(F)` | `fadd` `fsub` `fmul` `fdiv` |
| `fneg` | `float(F)` | `float(F)` | `fneg` |
| `feq` `flt` `fle` `funord` | `float(F), float(F)` | `u1` | `feq` `flt` `fle` `funordered` |
| `is_nan` `is_inf` `is_finite` | `float(F)` | `u1` | the classification |
| `signbit` | `float(F)` | `u1` | `signbit` (0 for NaN; see below) |
| `fof_int` | any integer type | `float(F)` | `of_int` |
| `ftrunc` | `float(F)` | integer `T` | `wrap(T, trunc)`, total |
| `fconvert` | `float(G)` | `float(F)` | `fconvert G F` |

Like `quot`, these are total. NaN and infinity are values of the type,
reached through ordinary evaluation. `ftrunc` gives `wrap(T, 0)` of a
non-finite value, and the lowering owes the cases C++ leaves undefined.

The term formers are fixed by `static_assert` on the variant sizes, so adding
`flit` and the primitives fails to compile until each site is reviewed
(`KERNEL.md` 4).

### Propositions (`KERNEL.md` 7)

`Eq(float(F), a, b)` is identity of model values: `+0` and `-0` differ, and
NaN equals NaN. That is a congruence for every primitive above, since each one
is a function of model values, so `refl` and `eq_elim` stay sound. It is not
C++'s `==`. The lowering states C++'s `==`, `!=`, `<`, `<=`, `>` and `>=` only
by `feq`, `flt` and `fle` (the last two swapped for `>` and `>=`), as
equalities at `u1`. It never states them by `Eq`. Identity treats every NaN
alike, and that is sound only because nothing that tells NaNs apart is
admitted (see Safety).

### Normalization (`KERNEL.md` 9)

- A primitive whose operands are all literals folds to its value. The kernel
  computes the value with the bounded algorithm below, whose equality to the
  model's evaluator is a Coq theorem, so the fold is the
  model's `eval`, and by `eval_holds` the one value the declarative rounding
  allows.
- The operands of `fadd` and `fmul` are put in term order (`fadd_comm`,
  `fmul_comm`).
- Nothing else folds or rewrites. The model refutes each identity a ring
  normalizer would use:
  - `x + 0 = x` fails at `x = -0`;
  - `x - x = 0` fails at infinities and NaN;
  - `(x + y) + z = x + (y + z)` fails, so reassociation is out (EDGECASE-027);
  - `x * (y + z) = x*y + x*z` fails;
  - `x == x` fails at NaN.

  A float term is never read as a polynomial.

#### The evaluation (fixed)

The kernel folds a primitive on literals with integers of at most 128 bits,
written in `formal/rocq/FloatKernel.v` as functions on the encodings. Each is
proven to give the encoding of the model's value, so a C++ transcription
needs only to follow it. Shifts, `log2` and comparisons below are on
nonnegative integers. `log2(n)` is the index of the highest set bit
(`std::bit_width(n) - 1`), and `log2(0) = 0`, as `Z.log2` has it. Exponents
(`q`, `e`, `k`, `G`) stay within a few thousand and fit in an `int32_t`.

**Constants** of a format, with `P = prec`:

| | `P` | `emin` | `gmax` | `HP = 2^(P-1)` | `TOP = gmax + 2` | `SPAN = (TOP+1)·HP` |
| --- | --- | --- | --- | --- | --- | --- |
| binary64 | 53 | -1074 | 2045 | `2^52` | 2047 | `2^63` |
| binary32 | 24 | -149 | 253 | `2^23` | 255 | `2^31` |

**Fields and classes** (`fsign`, `fexp`, `ffrac`, `classify`). From `b`:
`s = b / SPAN` (the sign bit), `r = b mod SPAN`, `E = r / HP`, `T = r mod HP`.

| condition | class | operand |
| --- | --- | --- |
| `E = TOP`, `T ≠ 0` | NaN | |
| `E = TOP`, `T = 0` | infinity of sign `s` | |
| `E = 0`, `T = 0` | zero of sign `s` | |
| otherwise | finite | `m = (E = 0 ? T : HP + T)`, `q = (E = 0 ? 0 : E − 1)` |

A finite operand is `(−1)^s · m · 2^(q + emin)`, with `0 < m < 2^P`,
`0 ≤ q ≤ gmax`, and `m ≥ HP` when `q > 0` (`operand_view`). The constant
results are `NAN = TOP·HP + HP/2`, `INF(s) = s·SPAN + TOP·HP` and
`ZERO(s) = s·SPAN`.

**A cell** `(n, e, t)` stands for the exact result's magnitude `|v|`. In half
units, `2|v| / 2^emin` lies in `[n·2^e, (n+1)·2^e)`, at its left end exactly
when the sticky bit `t` is 0 (`cell` in `FloatCell.v`). Every cell built
below has `e ≥ 0`, and `e = 0` or `n ≥ 2^P`. Two helpers build cells:

- `exact(m, k)`, for an exact value with `2|v| / 2^emin = m·2^k` and `m > 0`:
  - if `k < 0`: `(m >> −k, 0, (m mod 2^−k) ≠ 0)`. A shift of 128 or more
    gives `(0, 0, 1)`.
  - if `k = 0` or `m ≥ 2^P`: `(m, k, 0)`.
  - otherwise, with `t = min(k, P − log2(m))`: `(m << t, k − t, 0)`.
- `sticky(n, k, t)`: if `k < 0`, `(n >> −k, 0, t | ((n mod 2^−k) ≠ 0))`,
  with the same rule for wide shifts; otherwise `(n, k, t)`.

**Rounding** a cell `(n, e, t)` to nearest, ties to even (`round_cell`):

1. `L = (e = 0 ? log2(n >> 1) : log2(n) + e − 1)`, the exponent of `|v|` in
   units, and `G = max(0, L − P + 1)`, the exponent of its spacing.
2. `k = G − e`. It is at least 0 and below 128.
3. `J = n >> k` counts half spacings. Its low bit is the guard bit. The sticky
   bit is `S = t | ((n mod 2^k) ≠ 0)`.
4. The decision, with `H = J >> 1` (`rne_j`):

   | guard `J & 1` | sticky `S` | the value is | `Q` |
   | --- | --- | --- | --- |
   | 0 | any | below the midpoint | `H` |
   | 1 | 1 | above the midpoint | `H + 1` |
   | 1 | 0 | on the midpoint | `H` if `H` is even, else `H + 1` |

5. Carry and overflow. If `Q = 2^P`: overflow if `G + 1 > gmax`, else
   `(M, g) = (HP, G + 1)`. Otherwise: overflow if `G > gmax`, else
   `(M, g) = (Q, G)`.
6. The result, with sign `σ`: `INF(σ)` on overflow, `ZERO(σ)` if `M = 0`,
   and `σ·SPAN + g·HP + M` otherwise. With `M ≥ HP`, `g·HP + M` is
   `(g+1)·HP + (M − HP)`, so the implicit bit carries into the exponent
   field, and a result of `g = 0`, `M ≥ HP` is the least normal value
   (`finish_correct`).

**The finite operations** build `σ` and the cell. Special operands are in
the next table. `(sx, mx, qx)` and `(sy, my, qy)` are the operands.

- **`fadd`** (`kadd_fin`). Let `a` be the operand of larger `q`, `x` on a
  tie, and `b` the other. `d = qa − qb`.
  - If `d ≤ P + 2`: `X = ±ma·2^d ± mb`, signed by `sa` and `sb`, is exact, and
    `|X| < 2^(2P+3)` (`kadd_width`). If `X = 0`, the result is
    `ZERO(sx & sy)`. Otherwise `σ = (X < 0)`, and the cell is
    `exact(|X|, qb + 1)`.
  - If `d > P + 2`: `b` is below an eighth of `a`'s spacing, so `σ = sa`, and
    the cell is `(8·ma − (sa ≠ sb), qa − 2, 1)`.
- **`fsub`** is `fadd(x, fneg(y))`.
- **`fmul`** (`kmul_fin`). `σ = sx ^ sy`. The cell is
  `exact(mx·my, qx + qy + 1 + emin)`, with `mx·my < 2^(2P)` (`kmul_width`).
- **`fdiv`** (`kdiv_fin`). `σ = sx ^ sy`. Let
  `K = P + 1 + log2(my) − log2(mx)` (at least 0), `A = mx << K`, `N = A / my`
  and `R = A mod my`. The cell is `sticky(N, qx − emin + 1 − qy − K, R ≠ 0)`.
  `A < 2^(2P+1)` and `2^P ≤ N < 2^(P+2)` (`kdiv_width`).
- **`fof_int(n)`** (`kof_int`). `n = 0` gives `ZERO(0)`. Otherwise
  `σ = (n < 0)`, and the cell is `exact(|n|, 1 − emin)`. `|n|` of a 128-bit
  integer fits in an unsigned 128-bit integer.
- **`fconvert`** from format `G` (`kconvert_fin`). `σ = s`. The cell is
  `exact(m, q + 1 + emin(G) − emin(F))`.

For binary64, every intermediate integer is below `2^109`, or below `2^128`
for `fof_int` of a 128-bit integer (`kadd_width`, `kmul_width`,
`kdiv_width`, `norm_width`).

**Special operands** (`kadd`, `kmul`, `kdiv`, `kconvert`). The first row that
matches applies. `x` and `y` are the operands' encodings, `σ = sx ^ sy`.

| `fadd` | | `fmul` | | `fdiv` | |
| --- | --- | --- | --- | --- | --- |
| a NaN | `NAN` | a NaN | `NAN` | a NaN | `NAN` |
| inf, inf | `x` if `sx = sy`, else `NAN` | inf and zero | `NAN` | inf, inf | `NAN` |
| inf, any | `x` | an inf | `INF(σ)` | inf, any | `INF(σ)` |
| any, inf | `y` | a zero | `ZERO(σ)` | any, inf | `ZERO(σ)` |
| zero, zero | `ZERO(sx & sy)` | finite, finite | as above | zero, zero | `NAN` |
| zero, finite | `y` | | | any, zero | `INF(σ)` |
| finite, zero | `x` | | | zero, finite | `ZERO(σ)` |
| finite, finite | as above | | | finite, finite | as above |

`fconvert` takes a NaN to `NAN`, an infinity or zero to the same in `F`, and
a finite value as above.

**The other primitives.**

- **`fneg`** (`kneg`). A NaN is itself; otherwise the sign bit flips.
- **Comparisons** (`kcompare`). If either is a NaN, unordered. Otherwise
  compare `key(x)` with `key(y)` as signed integers, where
  `key(b) = (s ? −r : r)`. The two zeros both have key 0, so they are equal.
- **Classification** (`classify`, `ksignbit`). `is_nan`, `is_inf` and
  `is_finite` read the class. `signbit` is `s`, and 0 for a NaN.
- **`ftrunc`** (`ktrunc`). A non-finite operand or a zero gives 0. A finite
  operand gives `±(q ≥ −emin ? m << (q + emin) : m >> (−emin − q))`, signed by
  `s`, and `wrap(T, ·)` of that. For `q + emin` at least the width of `T`,
  the wrapped value is 0 (`shift_wrap`).

**Proven** (`FloatKernel.v`, `FloatCell.v`, all in the audit):

| claim | theorems |
| --- | --- |
| Each primitive is the model's, on canonical operands | **`kadd_correct`**, **`ksub_correct`**, **`kmul_correct`**, **`kdiv_correct`**, **`kof_int_correct`**, **`kconvert_correct`**, **`kneg_correct`** |
| Comparison, classification and truncation are the model's, on any `b` in range | **`kcompare_correct`**, **`classify_correct`**, **`ktrunc_correct`** |
| The finite cases, by themselves | `kadd_fin_correct`, `kmul_fin_correct`, `kdiv_fin_correct`, `kconvert_fin_correct` |
| Rounding from a cell is `round_pos` | **`round_cell_correct`**, `round_unbounded_j` |
| Rounding is constant between consecutive midpoints | **`round_pos_stable`** |
| The widths | `kadd_width`, `kmul_width`, `kdiv_width`, `norm_width`, `shift_wrap` |

### Rules (`KERNEL.md` 11)

Concrete facts need no new rule: `refl` closes an equality whose normal forms
agree after folding. Symbolic facts get one new rule (fixed):

```text
                 row(k, ts) = P
(N) float_fact   ------------------------------
                 Γ; H ⊢ float_fact(k, ts) : P
```

`float_fact(k, ts)` carries a row number `k` and the row's types `ts`. It
carries no terms and no premises. Each row is a closed proposition: its
variables are bound by `Forall`, and its premises are implications. A proof
instantiates a row with `forall_elim` and discharges its premises with
`implies_elim`. The checker computes `row(k, ts)` and refuses a `k` and `ts`
with no row. Otherwise the row must equal the goal structurally.

`formal/rocq/FloatFacts.v` defines the table (`float_row`). It proves every
row true in every interpretation, from the theorem of `FloatOps.v` or
`FloatOrder.v` the row transcribes (`float_row_sound`, in the audit), so `check_sound` covers the
rule. A row is added only with its proof, and never because it is "obviously
true of the reals".

**Notation.**

- `T1(t)` is `Eq(u1, t, lit(u1, 1))` and `T0(t)` is `Eq(u1, t, lit(u1, 0))`.
- `op(a, b)` is `fprim(op, float(F), [a, b])`, and `op(a)` is
  `fprim(op, float(F), [a])`.
- `∀1`, `∀2` and `∀3` are one, two and three nested `Forall(float(F), ·)`.
  Variables are de Bruijn indices: under `∀2`, `x` is `#1` and `y` is `#0`;
  under `∀3`, `x` is `#2`, `y` is `#1` and `z` is `#0`.
- `+0` is `flit(F, 0)`. `-0` is `flit(F, 0x80000000)` for binary32 and
  `flit(F, 0x8000000000000000)` for binary64. `ONE` is `flit(F, 0x3F800000)`
  and `flit(F, 0x3FF0000000000000)`.
- `→` is `Implies`, nested to the right.

`ts` is `[float(F)]` for every row but 15 and 16, which take
`[float(F), int(w, s)]`. Row 15 takes any integer type. Row 16 takes a
machine type with `w` at most the precision: 24 for binary32, 53 for binary64.

| `k` | theorem | row |
| --- | --- | --- |
| 0 | `fadd_comm` | `∀2 Eq(float(F), fadd(x, y), fadd(y, x))` |
| 1 | `fmul_comm` | `∀2 Eq(float(F), fmul(x, y), fmul(y, x))` |
| 2 | `fadd_nan_l` | `∀2 T1(is_nan(x)) → T1(is_nan(fadd(x, y)))` |
| 3 | `fadd_nan_r` | `∀2 T1(is_nan(y)) → T1(is_nan(fadd(x, y)))` |
| 4, 5 | `fmul_nan_l`, `fmul_nan_r` | rows 2 and 3 with `fmul` |
| 6, 7 | `fdiv_nan_l`, `fdiv_nan_r` | rows 2 and 3 with `fdiv` |
| 8 | `fadd_finite_not_nan` | `∀2 T1(is_finite(x)) → T1(is_finite(y)) → T0(is_nan(fadd(x, y)))` |
| 9 | `fmul_finite_not_nan` | row 8 with `fmul` |
| 10 | `fdiv_finite_not_nan` | `∀2 T1(is_finite(x)) → T1(is_finite(y)) → T0(feq(y, +0)) → T0(is_nan(fdiv(x, y)))` |
| 11 | `fmul_one_r` | `∀1 T1(is_finite(x)) → Eq(float(F), fmul(x, ONE), x)` |
| 12 | `fadd_zero_r` | `∀1 T1(is_finite(x)) → T0(feq(x, +0)) → Eq(float(F), fadd(x, +0), x)` |
| 13 | `fadd_monotone` | `∀3 T1(is_finite(x)) → T1(is_finite(y)) → T1(is_finite(z)) → T1(fle(x, y)) → T1(fle(fadd(x, z), fadd(y, z)))` |
| 14 | `fmul_monotone` | `∀3 T1(is_finite(x)) → T1(is_finite(y)) → T1(is_finite(z)) → T1(fle(+0, z)) → T1(fle(x, y)) → T1(fle(fmul(x, z), fmul(y, z)))` |
| 15 | `of_int_monotone` | `Forall(int(w, s), Forall(int(w, s), T1(prim(LessEqual, int(w, s), [#1, #0])) → T1(fle(fof_int(#1), fof_int(#0)))))` |
| 16 | `of_int_exact` | `Forall(int(w, s), Eq(int(w, s), fprim(ftrunc, int(w, s), [fof_int(#0)]), #0))` |
| 17 | `flt_irrefl` | `∀1 T0(flt(x, x))` |
| 18 | `flt_trans` | `∀3 T1(flt(x, y)) → T1(flt(y, z)) → T1(flt(x, z))` |
| 19 | `fle_total` | `∀2 T0(is_nan(x)) → T0(is_nan(y)) → Or(T1(fle(x, y)), T1(fle(y, x)))` |
| 20 | `feq_nan_l` | `∀2 T1(is_nan(x)) → T0(feq(x, y))` |
| 21 | `feq_nan_r` | `∀2 T1(is_nan(y)) → T0(feq(x, y))` |
| 22 | `feq_zeros` | `T1(feq(+0, -0))`, with no binder |

Here `fof_int(t)` is `fprim(fof_int, float(F), [t])`.

Rows 23 to 50, at `cppl-core-0.13.0`, are stated in `KERNEL.md` 11 and
proven from `formal/rocq/FloatOrder.v`. The bridge's obligations on
operands that are not literals need them: a finite value is neither NaN
nor infinite and one that is neither is finite (23 to 25), a value between
finite bounds is finite (26), negation keeps the class and reverses `fle`
(27 to 30), `flt` gives inequality and `fle` (31, 32, 36), `fle` and `flt`
are transitive together (33 to 35), `fadd`, `fsub`, `fmul` and `fdiv` are
monotone in each operand when all three operands are finite, under the
sign premises that make it true (37 to 48; a divisor of either zero is
excluded, since `z / +0` and `z / -0` are infinities of opposite signs),
`fsub(x, y)` is `fadd(x, fneg(y))` (49), and `fof_int` of a machine
integer is finite (50, at `[float(F), int(w, s)]` for a machine type; at
`@Z` it is false). No `k` of 51 or more has a row (`float_row_beyond`).

`trunc_spec` has no row. It states truncation of the value in units of the
least subnormal, and the core has no term for that. Row 16 states what the
lowering needs from it: an integer of at most `prec` bits converts exactly,
so truncating it back gives it again.

### Linear arithmetic (`KERNEL.md` 12)

Float terms never enter the translation. Rule 9 translates only equalities
at an integer type, so a fact or a goal `Eq(float(F), a, b)` makes it refuse
the whole step, as an equality at any other non-integer type does (`fact` and
`refuted` in `formal/rocq/Linear.v`). A `u1` term built by a float primitive,
such as `flt(x, y)`, is an opaque factor like any other `u1` term, with a value
variable in `{0, 1}`. So linear arithmetic can combine Boolean facts about
floats, never their values.

### What the lowering owes (DEFINEDBEHAVIOR, `SPEC.md` 29.6)

On each path that evaluates it:

- **`x / y`** owes `feq(y, 0) = 0`. C++ makes division by zero undefined
  ([expr.mul]/4), whatever IEEE 754 defines.
- **A conversion of `x` to an integer type `T`** owes
  `is_finite(x) = 1 ∧ min(T) <= trunc(x) <= max(T)` (C++ [conv.fpint]/1, the
  model's `to_int_defined`). Conversion to `bool` is `not(feq(x, 0))`, which
  is 1 for a NaN ([conv.bool]), and owes nothing.
- **Overflow and invalid operations** (decided). [expr.pre]/4 is read as
  the letter has it, which is sound under either reading. The obligation is
  that a result is infinite only when an operand is
  (`is_inf(r) → is_inf(x) ∨ is_inf(y)`), and NaN only when an operand is
  (`is_nan(r) → is_nan(x) ∨ is_nan(y)`). Inexact results and underflow owe
  nothing: they are in the type's range. `SPEC.md` states the requirement as
  FLOAT-003.
- **`std::signbit(x)`**, once the stdlib model maps it to `signbit`, owes
  `is_nan(x) = 0`. C++ does not fix the sign of an arithmetic NaN.

## Runtime semantics

Unchanged. Proofs are erased and the program runs as compiled. The proof is
about that run because of the target probe below.

## C++ interoperability: the target assumption

The model is the runtime's semantics only on a target where all of the
following hold. The bridge establishes each, under the options the program is
compiled with (ARITH-014, TCB-CLANG-006), before any float is verified, and
refuses the translation unit's floating-point code otherwise:

1. **The formats are binary32 and binary64.**
   `std::numeric_limits<float>::is_iec559` and `<double>::is_iec559` hold, with
   `digits` 24 and 53, `min_exponent` -125 and -1021, `max_exponent` 128 and
   1024, `denorm_min()` equal to `0x1p-149f` and `0x1p-1074`, and
   `round_style == std::round_to_nearest`. The probe is a `static_assert` over
   these, compiled with the program's own arguments; any failure refuses.
2. **No excess precision.** `FLT_EVAL_METHOD == 0`, also by `static_assert`
   (`__FLT_EVAL_METHOD__`). This refuses x87 evaluation, where `float + float`
   is computed in a wider format.
3. **No contraction and no fast math.**
   - The last option that sets contraction must set it off
     (`-ffp-contract=off`, or `-ffp-model=strict`). Clang's default `on`
     contracts `a*b + c` into a fused operation within an expression, which
     the model does not compute, so an absent option refuses.
   - `__FAST_MATH__` and `__FINITE_MATH_ONLY__` must not be set.
   - Any of these options refuses: `-ffast-math`, `-Ofast`,
     `-funsafe-math-optimizations`, `-fassociative-math`, `-freciprocal-math`,
     `-ffinite-math-only`, `-fno-signed-zeros`, `-fapprox-func`,
     `-fdenormal-fp-math` other than `ieee`, and `-mdaz-ftz`.
   - These in the source refuse the region they cover:
     `#pragma STDC FP_CONTRACT ON`, `#pragma clang fp contract(on|fast)`,
     `#pragma clang fp reassociate(on)` and `#pragma float_control`.
4. **The default floating-point environment.** At every verified operation,
   the rounding mode is to nearest, subnormals are neither flushed nor treated
   as zero, and no exception traps. A verified body that calls a `<cfenv>`
   function, or uses `#pragma STDC FENV_ACCESS ON` or `#pragma STDC
   FENV_ROUND`, is refused. That code outside verified bodies leaves the
   environment as it found it cannot be checked within one translation unit.
   It is reported beside every claim that rests on a float, as a target
   assumption (`TRUST.md` 25–31), and never enters the kernel as a fact
   (decided; `SPEC.md` FLOAT-004).
5. **Literal values are the compiler's.** A decimal literal's value is the one
   the native compiler chose ([lex.fcon] lets it choose either neighbor of an
   unrepresentable value). The bridge reads that value exactly, from
   libclang's evaluation of the literal, as the bits of the `double` that holds
   it. A `float` literal's value is held exactly in a `double`. The bridge
   emits `flit` from those bits (the encoding above), with no host
   arithmetic, and the kernel checks canonicity. The model's `round` of the decimal's `N / D` is what a
   correctly rounding compiler gives, and Clang's is one. The bridge may
   cross-check against it, but the compiler's value is authoritative
   (CONSTRUCT-002).

Lowering:

- `+ - * /` map to `fadd fsub fmul fdiv` at the operands' common type after the
  usual arithmetic conversions. Clang's implicit casts are followed exactly:
  `IntegralToFloating` is `fof_int`, `FloatingCast` is `fconvert`, and
  `FloatingToIntegral` is `ftrunc` with its obligation.
- Unary `-` maps to `fneg`. `++` and `--` add or subtract the literal 1.
- `x op= y` is the operation followed by the conversion back to `x`'s type.
- `float` operands stay `float`, which item 2 guarantees.
- A comparison maps to `feq`, `flt` or `fle`, at `u1`.
- A call to a function with no stdlib model is refused, as today.

## Safety

These are refused, each by name:

- every format but binary32 and binary64, and `long double`;
- reading the bits of a float, whether by `std::bit_cast`, `memcpy`,
  `reinterpret_cast`, a union or a `char` view;
- `std::signbit`, `std::copysign` or `std::isnan` until the stdlib model
  exists, and then `signbit` and `copysign` of a possible NaN;
- `<cfenv>` and the pragmas of item 3 and item 4;
- `<=>` on floats;
- `volatile` floats;
- floats in a `pure` function's observations before this RFC's lowering exists.

A program that the model cannot follow fails verification. It is never
verified under a weaker meaning (FLOAT-001, UB-001).

## Trust impact

- **The logical TCB** grows by the float literal, the primitives, their
  evaluation and the `float_fact` rule. Each is transcribed from a Coq
  definition whose properties are proven, as the integer core is
  (`TRUST.md` 41).
- **TCB-CORE-008** is unchanged and now matters directly: the kernel
  evaluates floats with its integer algorithm only, never the host's
  floating-point unit.
- **TCB-CORE-009**: the bounded algorithm stays within 128 bits by a proven
  bound, and still checks for overflow.
- **The correspondence layer** gains the target probe (items 1 to 3), the
  literal reading (item 5) and the reported environment assumption (item 4).
- **The Coq model** rests on Coq's kernel alone: no axiom, no Flocq, nothing
  admitted (TCB-META-003).

## Erasure

Nothing is inserted. The probe is a separate compilation and is not part of
the program.

## Diagnostics

Each refusal names its cause: which probe failed, which option or pragma, the
format, the construct reading bits, or the `<cfenv>` call. Each unproven
obligation names the operation and the case (`division by a zero`,
`conversion out of range or of a NaN`, `overflow`, `invalid operation`).

## Alternatives considered

- **Floats as reals with error terms.** FLOAT-002 forbids it, and the kernel
  has no reals.
- **Flocq.** It is excluded as an external library, and it would put a large
  development, and its axioms on the reals, under the audit.
- **An SMT floating-point theory.** It is excluded: no solver is trusted, and
  no new solver is added.
- **Arbitrary-precision integers in the kernel**, to run the model's own
  algorithm (exact sums need up to about 2100 bits). That is a large addition
  to the TCB. The bounded algorithm with guard and sticky bits fits in 128
  bits, and needs one more proven lemma.

## Drawbacks

- Symbolic float reasoning is limited to the lemma table. Bounds such as
  `0 <= x <= 1 → 0 <= x*x <= 1` need monotonicity lemmas (which exist) chained
  by hand, or by automation that only composes table rows.
- The strict reading of [expr.pre]/4 owes no-overflow and no-invalid
  obligations that are hard to discharge symbolically.

## Testing strategy

- A float edge table (`tests/kernel/float_edges.tsv`) of operations,
  operands and results. The kernel is checked against it, and `check.sh`
  generates from it Coq Examples proven by `vm_compute`, as for the
  normalization edges: for each row, `FloatOps.v`'s operation (by
  `FloatOps.eval`) on the decoded operands encodes to the result,
  `FloatKernel.v`'s evaluation gives it, and the row's term has the type the
  kernel test requires and normalizes to it. The `check.sh` half is done,
  over the table's 83 rows.
- Differential tests against the build host's hardware on IEC 559 hosts. These
  run in tests only, never in the kernel.
- Mutation entries for each new check: canonicity, the folds, the operand
  order, each table row's premises, and each probe item.
- Positive and negative fixtures for every lowering and every refusal above.

## Compatibility

New core and kernel versions (`KERNEL.md` 18). No existing proof changes:
floats were refused, so no proof mentions one.

## Implementation

What the kernel step needs, in order:

1. **Coq: encoding.** Done: `FloatEncode.v`, the encoding above, with
   `decode_valid`, `encode_decode`, `encode_canonical` and `decode_encode`.
2. **Coq: the bounded algorithm.** Done: `FloatCell.v` and `FloatKernel.v`,
   the evaluation above, with guard and sticky bits within 128 bits, proven
   equal to the model's value for each primitive, with rounding stability
   (`round_pos_stable`).
3. **Coq: the core.** Done, at `cppl-core-0.12.0`:
   - `Syntax.v` gains `float(F)`, `flit` and the primitives.
   - `Semantics.v`'s `val` gains a float carrier, and `Typing.v` types the
     primitives as above (`type_sound`).
   - `Normalize.v` gains the folds and the operand order (`nfprim_sound`);
     `nf_sound` is proven again. `FloatExamples.v` checks the folds by
     computation, among them `0.1 + 0.2 == 0.3` false and
     `0.1 + 0.2 > 0.3` true.
   - `FloatFacts.v` states the row table and proves it
     (`float_row_sound`). `Checker.v` gains `float_fact`, and
     `check_sound` and the audit are proven again.
   - `tests/architecture/formal_model.sh` compares the `FloatOp` members
     with the model's 16 float primitives. Until step 4 lands, it fails on
     the core version, so this step lands with the kernel.
4. **The C++ kernel** transcribes 1 to 3, with `static_assert`s, versions,
   the edge table and mutation entries. Done.
5. **The bridge**: the probe (items 1 to 3), the literal reading (item 5),
   the lowering, the obligations and the refusals, with fixtures. Done, with
   `cppl-verification-13`; the `float-bridge-*` mutation entries. The rows
   that bound a symbolic operation (rows 23 to 50 of `cppl-core-0.13.0`:
   finiteness from bounds, the classification of `fneg`, `flt` against
   `feq`, monotonicity of `fadd` to `fdiv`, and `fof_int` finite) bound an
   operation on unknowns from literal bounds in scope
   (`compiler/automation/src/float_bounds.cpp`), so it is proven defined
   where they make it so.
6. **Documents**: `KERNEL.md` 2 to 5, 7, 9, 11, 12, 14 and 15 (no reals, no
   rounding mode but to nearest, no NaN payload) and 17; `TRUST.md` (the
   correspondence items and TCB-CORE-008); `SPEC.md` 30 where it states the
   target assumption; `STATUS.md`. `KERNEL.md`, `FOUNDATIONS.md` 110 (the
   model) and `TRUST.md` (TCB-CORE-008, TCB-ARITH-007 to TCB-ARITH-010, 41
   and B.6) are written; `SPEC.md` and `STATUS.md` land with the kernel.

## Decisions

- **[expr.pre]/4 on IEC 559 targets.** Overflow and invalid operations are
  owed as obligations, reading [expr.pre]/4 literally. That is sound whether
  or not an IEC 559 target defines them, and the permissive reading is never
  taken. `SPEC.md` FLOAT-003.
- **The floating-point environment.** It is reported as a target assumption
  beside each claim that uses a float, and never enters the kernel as a fact.
  `SPEC.md` FLOAT-004.

## Unresolved questions

- **Library functions.** Whether `std::sqrt`, `std::fma`, `std::fabs` and the
  classification functions are modeled first. Each correctly rounded one is a
  `Rounded` outcome over an exact value. `fma` is `x*y + z` rounded once.
- **Literal cross-check.** Whether the bridge refuses a literal whose
  compiler value differs from `round` of its decimal value. Clang rounds to
  nearest, so a difference would show a bridge defect.
