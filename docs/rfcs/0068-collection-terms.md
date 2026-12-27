# RFC 0068: Collection terms in typed Law certificates

## Status and scope

Accepted for C++L 1.2.0. SPEC COLLECTION-001 to COLLECTION-005 and
COLLTERM-001 to COLLTERM-012 state the rules; GRAMMAR.md 3.1 gives the syntax
of a collection literal. The trusted reader of typed evidence gains three
forms and the rules that compute their observations. Nothing under `kernel/`
changes, and no axiom, trusted Law or trusted step is added. The reader, the
encoder and their tests are in the tree;
[TEST_MATRIX.md](../agent/TEST_MATRIX.md) records which tests have run.

[RFC 0062](0062-collection-constructions.md) made a collection construction
(SCHEMA-085) an observation expansion in the encoder alone, so a position that
does not observe it (a lambda body, an argument of a Law or a function, a
stored element) refused it. This RFC adds three general introduction forms,
one per collection kind, and such a position now holds the value that the
construction denotes. It adds no reader rule for any single operation.

## Motivation

Without terms, the abstract monoid and lattice Laws of the library cannot be
instantiated at `concat`, `set_union` or `set_intersection`, and
`reverse_involutive(B, transform(s, f))` cannot be written. Instantiating a
Law statement `P[c/x]` needs `c` as a term.

## Design

### Certificate nodes

`c` is the context size at the term. `within` is legal only as the body shown.

- **Sequence:** `(sequence_of 0 T S1 .. Sk)`, with k >= 0 and at most 64
  segments.
  - Each segment is
    `(segment 0 n (lambda 0 (params 0 (natural 0)) (within 0 (lt 0 (ref c) n) B)))`:
    a length, and a read function defined below that length.
  - The guard of `within` is a lexical guard (SCHEMA-076) for the reads in `B`.
  - k = 0 is the empty sequence.
- **Set:** `(set_of 0 T (lambda 0 (params 0 T) P))`.
- **Map:** `(map_of 0 K V (lambda 0 (params 0 K) D) (lambda 0 (params 0 K) (within 0 D B)))`.

### Typing

- **COLLTERM-001 (sequences):**
  - `seq T` is a valid type;
  - every length `n` is `natural`;
  - the guard is exactly `lt(ref c, n)`;
  - `B : T` in the context extended by `natural`.
- **COLLTERM-002 (sets):**
  - `set T` is a valid type;
  - `P` is a proposition;
  - `P` is decidable by the judgment of a choice guard, membership allowed;
  - `P` is bounded.
- **COLLTERM-003 (maps):**
  - `map K V` is a valid type;
  - `D` is decidable and bounded;
  - the guard of `within` equals `D`;
  - `B : V`.

The map question: the domain needs a decision procedure, and the hypothesis
is exactly `forall k, {D k} + {~ D k}`, the one every choice guard already
carries. Map values are scalar, so a value function never needs an inhabitant
of its type.

**Boundedness** (finiteness, SCHEMA-014) is syntactic, at the bound slot `x`:

- `contains(A, x)` where `A` does not mention `x`;
- `x == t` or `t == x` where `t` does not mention `x`;
- `false`;
- `p && q` when either side is bounded;
- `p || q` when both sides are bounded.

### Computation (reader, post-order, one hook at the end of `TypedDefinitions::expand`)

- **COLLTERM-004:** `size` of a sequence term is the right-nested sum of its
  lengths. It is `0` for no segment and the length itself for one segment.
- **COLLTERM-005:**
  - A read of a one-segment term is its body at the index.
  - The read's witness must be `i < size(X)`, or `i < total`.
- **COLLTERM-006:**
  - At an atomic proposition, a read of a term with two or more segments
    that stands at an evaluation-total position is lifted. Such a position is
    not under a choice arm, a binder, a lambda, a `match`, a `decide` or a
    term body.
  - The lifted form is
    `(i < n1 ==> Q[B1(i)]) && ((!(i < n1) && i - n1 < size(rest)) ==> Q[rest[i - n1]])`.
  - This is exactly the shape of the encoder's `lift` for `concat`.
- **COLLTERM-007 (normal form):**
  - Segments of literal length 0 are dropped.
  - A segment whose index occurs only in reads `X[j]` of a segmented term `X`,
    witnessed by `j < size(X)` with length equal to the total of `X`, splits
    into the segments of `X` with the body composed.
  - A single view segment of a non-term `Y` of type `seq T` is `Y`.
  - Concatenation is then reassociated syntactically, and the empty term is
    its unit.
- **COLLTERM-008:** `contains(set_of P, k)` is `P[k]`.
- **COLLTERM-009:** `==` with a collection-term operand, when the two sides
  differ, is extensional, in the encoder's shapes:
  - sequences: equal sizes and equal reads below both sizes;
  - sets: membership `<==>`;
  - maps: same domain and equal values at common keys.
- **COLLTERM-010:** `contains(map_of, k)` is `D[k]`.
- **COLLTERM-011:** a map read is `B[k]`.
- **COLLTERM-012:** a read of a term that stays has its canonical witness
  `i < size(X)` restored. The witness `i < total(X)` is the same proposition
  by COLLTERM-004.

Existing certificates hold no collection term, so no rule fires on them.
They stay byte-identical and behaviour-identical.

### Soundness (formal/rocq/CollectionTerms.v, audited by AuditCollectionTerms.v)

All 39 theorems are closed under the global context.

| Rule | Theorems |
| --- | --- |
| Typing of sequences | `tab`, `tab_length`, `tab_nth`, `tab_ext` (no functional extensionality: induction) |
| 004 | `seq_of_length` |
| 005 | `read_first`, `read_single` |
| 006 | `read_cases` (an equivalence in both directions) |
| 007 | `seq_of_empty_segment`, `segment_split`, `seq_of_replace`, `view_single`, `view_eta` |
| 009 | `sequence_equal`, `set_of_equal`, `map_equal` |
| 008 | `set_of_member` |
| Finiteness | `bounded_covered`, `bounded_listing` |
| 010 and 011 | `map_of_member`, `map_of_some`, `map_of_read` (value function irrelevant in its proof, as `read_irrelevant` and `lookup_irrelevant` show) |
| 012 | `read_irrelevant` |
| Free-monoid law of the terms | `concat_term`, `transform_term`, `concat_term_associative`, `concat_term_unit` |

`Peano_dec.le_unique` is used (constructive, axiom-free).

### Reference checker

`tools/formal/replay_driver.ml` rebuilds the guards in scope of every read for
the extracted `gcheck`. The body of a term sees the guard of its `within` like
the consequent of an implication. The extracted checker computes no term. A
terminal edge whose Law mentions one is left to the native reader, and so is a
Law over a quotient that mentions a term over a variable or a definition. A
closed term is one constant of a Law over a quotient, which needs its
equivalence and independence claims as any other.

## Driver

The encoder writes a term only in a position that does not observe the
construction (COLLECTION-004), so the certificate of an observed construction
stays as it was. `Encode::expr` takes the construction that `Encode::operand`
left as a value to `Encode::collection_value`, which builds the term with the
one untrusted builder of `cppl/artifact/collection_terms.hpp`.

A fact in scope or an earlier Law is applied at a construction, as in
`exact h(concat(s, t));`. Its proposition is read at the term, by
`forall_elim` for a Law and by the `instance` edge of RFC 0066 for a fact.
In both the reader expands the instance before it compares it with the goal.
The fact `forall(@Seq<T> x){ f(x) == size(x) }` at `concat(s, t)` thus closes
`f(concat(s, t)) == size(s) + size(t)`.

An operand that is itself a term contributes its segments, so nested
constructions keep one flat term. For an operand `s` that is no term:

| Construction | Term |
| --- | --- |
| `concat` | two view segments |
| `update` | one segment, body `choice(j == i, v, s[j])` |
| `reverse` | one segment, body `choice(size(s) - (j + 1) < size(s), s[size(s) - (j + 1)], s[j])` |
| `transform` | one segment, body `f(s[j])` |
| `set_union`, `set_intersection`, `set_difference`, `insert`, `erase` (set) | membership predicates; `insert` and `erase` need a scalar element |
| `filter` | membership predicate for a `bool` predicate only |
| `keys` | domain membership |
| `put` and `erase` (map) | map terms; both need a scalar key |
| `@Seq<T>{a1, ..., an}` | one segment of length 1 per element, none for the empty literal |
| `@Set<T>{a1, ..., an}` | the disjunction of the equalities with the elements, `false` without elements; a nonempty literal needs a scalar element |
| `@Map<K,V>{}` | domain `false`; its value function is read at no key and holds a scalar literal of type V |

Refused as a term, by name:

- `slice`, because its read bound `b + j < size(s)` is arithmetic, not lexical;
- `filter` with a `@Prop` predicate, because it is undecidable;
- equality-based sets and maps of a rigid element or key type;
- a construction that reads a construction (COLLECTION-001), because its cases
  belong to the comparison that holds the read;
- a term of more than 1024 nodes, the size of a certificate.

## Limits

- `forall_elim` and `instance` compare the instantiated statement structurally
  with the encoder's expansion. This matches for `transform` and either
  association of `concat` over sequence parameters. The encoder observes
  the first sequence and the remaining sequences in order, as the reader
  does for segments. A lexical bound may still state the original sum.
  The following observations can still differ:
  - reads of `update`, `reverse`, `put` and the `erase` of a map, where the
    reader keeps a `choice` or the body and the encoder uses arms;
  - reads of a sequence literal, which the encoder writes with one case for
    each position and the reader by its segments;
  - `u == {}`, where the encoder writes that no read of `{}` is defined.
- `==` with a construction is written extensionally even where both sides are
  the same construction or have one normal form (COLLTERM-007), while an
  equality of two identical terms stays an equality (COLLTERM-009). A Law
  that concludes `s == s`, applied at `transform(s, f)`, therefore does not
  prove the written `transform(s, f) == transform(s, f)`, which needs no Law.
- A read whose index reads a segmented term inside a read witness is refused.

## Alternatives

- Per-operation reader nodes (RFC 0062) were rejected: twelve rules in the
  trusted base against three.
- Encoder-only unfolding cannot justify `P[c/x]`.
