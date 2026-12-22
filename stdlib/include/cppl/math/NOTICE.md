# Third-party mathematical declarations

CPPL contributors extracted and translated selected statements, including
their hypotheses, into the accompanying headers. The matching environment
records in `tools/math/library.ir` identify every source module and name.
The original implementations and proof terms are not distributed here.
CPPL reconstructs the evidence independently.

The schema selection in `tools/math/ports/release.tsv` links 316 Stdlib
and 62 Mathematical Components declarations to their C++L names and
binder roles. The corresponding records, module paths and dependency
lists are preserved in `tools/math/library.ir`. CPPL contributors translated
the statements into the natural, positive and signed arithmetic headers.

## Rocq Standard Library

[Stdlib V9.2.0](https://github.com/rocq-prover/stdlib/tree/8dd155bc10529814202f8f4c643e5ae6c2c88fa6)
is copyright INRIA, CNRS and contributors. See the [GNU Lesser General
Public License version 2.1](third_party/LGPL-2.1.txt). The selected
signatures are from Arith.Arith_base, Arith.PeanoNat, Bool.Bool, Lists.List,
NArith.BinNat, PArith.BinPos, PArith.Pnat, PArith.POrderedType,
ZArith.BinInt, ZArith.Zabs, ZArith.Zmax, ZArith.Zmin,
ZArith.auxiliary, ZArith.Zcompare, ZArith.Zdiv,
ZArith.Zdivisibility, ZArith.Znat, ZArith.Znumtheory, ZArith.Zorder,
micromega.ZMicromega and omega.OmegaLemmas. The exact declaration names
and dependency edges are recorded in tools/math/library.ir.

## Mathematical Components

[MathComp 2.6.0](https://github.com/math-comp/math-comp/tree/7cde45afa55ead3410e17081d9ab4bdd53def3e7)
boot/ssrnat.v, boot/seq.v, boot/div.v and boot/fintype.v are copyright
2006-2016 Microsoft Corporation and Inria.
See the [CeCILL-B license](third_party/CeCILL-B.txt).

## Lean and Mathlib

The [Lean 4.24.0](https://github.com/leanprover/lean4/tree/797c613eb9b6d4ec95db23e3e00af9ac6657f24b)
and [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)
selections are under the [Apache License 2.0](third_party/Apache-2.0.txt).
The same license applies to the original nine selected declarations from
[Batteries](https://github.com/leanprover-community/batteries/tree/8da40b72fece29b7d3fe3d768bac4c8910ce9bee/Batteries/Data),
pinned by the Mathlib Lake manifest. They come from Batteries.Data.List.Lemmas,
Batteries.Data.List.Perm and Batteries.Data.Vector.Lemmas. CPPL specializes
them to its sequence operations and reconstructs their proofs locally.
The 577 later typed translations include 509 Lean Init and 64 Mathlib
statements plus four from Batteries.Data.Nat.Bisect. CPPL contributors
translated the types and premises into ASCII declarations and proved
the resulting statements in C++L. See the [typed module notices](third_party/Lean-typed-notices.txt)
and the source links in `tools/math/ports/typed-release.tsv`.

The [recovery manifest](../../../../tools/math/ports/recovered.tsv)
identifies another 125 Stdlib, seven Mathematical Components and 660
Lean declarations translated by CPPL contributors. The Lean selection
includes 348 Mathlib records, 310 Lean Init records, one Lean Std record
and one Batteries record. See the [original module notices](third_party/Lean-recovery-notices.txt).
The revisions and licenses above also apply to this selection.

The [next batch](../../../../tools/math/ports/accepted.tsv) identifies 69
Stdlib, nine Mathematical Components and 358 Lean declarations translated
by CPPL contributors. The Lean selection includes 255 Mathlib records,
99 Lean Init records, two Lean Std records and two Batteries records.
See the [original module notices](third_party/Lean-batch-notices.txt).
The revisions and licenses above apply to these declarations.

See [additional module notices](LEAN-NOTICES.md) for algebra, order,
natural divisibility, finite sets, lists, maps, multisets, fixed-length vectors,
indices, bit vectors and intervals. GenericInt, GenericNat, GenericBool, GenericSet and IntervalInt
identify applications of generic upstream declarations to concrete types.
The following notices cover the selected modules. All rights reserved.

* Init.Data.Nat.Basic is copyright (c) 2014 Microsoft Corporation.
* Init.Data.Bool is copyright (c) 2023 F. G. Dorais. No rights reserved.
* Init.Prelude and Init.Data.Nat.Div.Basic are copyright (c) 2020 and
  2016 Microsoft Corporation respectively. Authors include Leonardo de
  Moura and Mario Carneiro.
* Mathlib.Data.Bool.Basic is copyright (c) 2014 Microsoft Corporation.
  Authors Leonardo de Moura and Jeremy Avigad.
* Mathlib.Data.Nat.Choose.Basic is copyright (c) 2018 Chris Hughes.
  Authors Chris Hughes, Bhavik Mehta and Stuart Presnell.
* Mathlib.Data.Int.NatAbs is copyright (c) 2021 Anne Baanen.
  Authors Anne Baanen and Jeremy Tan.
* Init.Data.Nat.Lemmas, Mathlib.Data.Nat.Init and Mathlib.Algebra.Group.Nat.Even
  are copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation.
  Authors include Floris van Doorn, Leonardo de Moura, Jeremy Avigad and
  Mario Carneiro.
* Init.Data.Nat.Div.Lemmas and Init.Data.Int.LemmasAux are copyright
  (c) 2024 Lean FRO. Author Kim Morrison.
* Init.Data.Int.Lemmas, Init.Data.Int.Order, Init.Data.Int.DivMod.Lemmas,
  Mathlib.Data.Int.Lemmas, Mathlib.Algebra.Order.Group.Unbundled.Int and
  Mathlib.Data.Int.Order.Basic are copyright (c) 2016 Jeremy Avigad.
  Authors include Jeremy Avigad, Mario Carneiro, Kim Morrison and Markus Himmel.
* Mathlib.Tactic.IntervalCases is copyright (c) 2019 Kim Morrison.
  Authors Kim Morrison and Mario Carneiro.
* Mathlib.Algebra.Ring.Parity is copyright (c) 2022 Damiano Testa.
* Mathlib.Algebra.Group.Int.Even, Mathlib.Algebra.Order.Ring.Int and
  Mathlib.Algebra.Ring.Int.Parity are copyright (c) 2016 Jeremy Avigad.
  Authors include Jeremy Avigad, Emirhan Duysak, Adem Alp Gök and Junyan Xu.
* Mathlib.Data.Nat.Dist is copyright (c) 2014 Floris van Doorn.
  Authors Floris van Doorn and Jeremy Avigad.

The C++L versions change binder notation, specialize operations to
mathematical domains, lower logical equivalence to paired implications
and express extrema and absolute values through conditionals.
