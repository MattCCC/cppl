# RFC 0062 — Collection constructions in typed Laws

## Status and scope

Implemented for C++L 1.2.0 in typed Law units (SCHEMA-085), on top of the
member and index notation and the lexical witnesses of SCHEMA-076. Concrete
Laws and C++ clauses keep writing the expanded meanings until the Clang
projection of the domains carries constructions. Nothing under `kernel/`
changes, the certificate grammar and the reader are unchanged, and no
axiom, trusted Law or assumption is added.

COLLECTION-001 to COLLECTION-005 extend the first version, which had no
literals and refused a read that holds a read of a construction and every
construction that nothing observes. The reads and the literals are expanded
below; a construction that nothing observes (COLLECTION-004) is a collection
term of [RFC 0068](0068-collection-terms.md), which changes the reader.

## Motivation

A Law about a collection operation names the operation: "the size of
`concat(s, t)` is the sum of the sizes", "reading `update(s, i, v)` at `i`
gives `v`". Without constructions every such Law must be stated over the
expanded meaning by hand, which is longer, easy to get wrong and hides the
operation the Law is about. The reader already checks the observations
`size`, `at` and `contains`, and every construction of the table below is
fully determined by them.

## Design: observations only

An observed construction is an encoder-only term. It never reaches a
certificate: each observation of it becomes its meaning over observations of
its operands, so the reader checks only nodes it already knows and the trusted
computing base does not grow.

| Construction | Operands | size | membership | read at `i` |
| --- | --- | --- | --- | --- |
| `concat(s, t)` | two sequences of one element type | `size(s) + size(t)` | - | `s[i]` if `i < size(s)`, else `t[i - size(s)]` |
| `update(s, i, v)` | sequence, natural, element | `size(s)` | - | `v` if `j == i`, else `s[j]` |
| `reverse(s)` | sequence | `size(s)` | - | `s[size(s) - (j + 1)]` |
| `transform(s, f)` | sequence of T, `f : @Fn<T, U>` | `size(s)` | - | `f(s[j])` |
| `insert(A, x)`, `erase(A, x)` | set, element | - | `y == x \|\| y in A`, `!(y == x) && y in A` | - |
| `set_union`, `set_intersection`, `set_difference` | two sets of one type | - | `\|\|`, `&&`, `&& !` | - |
| `filter(A, p)` | set of T, `p : @Fn<T, bool>` or `@Fn<T, @Prop>` | - | `y in A && p(y)` | - |
| `put(m, k, v)` | map, key, value | - | `j == k \|\| j in m` | `v` if `j == k`, else `m[j]` |
| `erase(m, k)` | map, key | - | `!(j == k) && j in m` | `m[j]` |
| `keys(m)` | map | - | `k in m` | - |

`update` is total: with `i` at or beyond the size no read below the size
meets `i`, so the result is `s`.

### Reads

A read `at(c, i)` of a construction `c` needs, as every read of SCHEMA-076,
the lexical witness whose proposition is exactly its bound: `i < size(c)`
with the size from the table, or the membership of the key in `c`. The
witness must enclose the comparison, membership or predicate application
`p` that holds the read. The compiler then writes `p` as

    (c1 ==> p[r1]) && (c2 ==> p[r2])

over the cases of the read, where `ck` is the condition of a case and
`p[rk]` reads the operand in place of the construction. Each condition is a
short-circuit guard (SCHEMA-076), so it witnesses the operand read of its
case; the guard indices of everything that moves below a condition are
shifted. For `concat` the second condition is `!(i < size(s)) &&
i - size(s) < size(t)`: its second conjunct is the bound of the read of
`t`, and under the bound of the whole read it follows from the first.

Soundness: where the bound of the read holds, exactly one case of a
two-case read has a true condition (both for `concat`, by arithmetic; the
two branches of `==` otherwise), so the conjunction is equivalent to `p`
with the read replaced by its value. The bound holds wherever `p` is
evaluated, because its witness is a premise, a case or a guard that
encloses `p`. A witness inside `p` would not, and is refused.

### Reads that hold a read (COLLECTION-001)

The collection or the index of a read may itself read a construction:
`concat(m, n)[i][j]` or `s[concat(a, b)[i]]`. The outer read owes its bound as
it is written, `j < size(concat(m, n)[i])`. The inner read has cases, so that
bound is a conjunction over them and no proposition that one witness could
name. The fact in scope states the whole conjunction, and the outer read
waits for its witness until the cases of the inner read are written. The bound
that it owes in a case joins the condition of that case and is its witness
there:

    (i < size(m) && j < size(m[i]) ==> p[m[i][j]]) &&
    (!(i < size(m)) && k < size(n) && j < size(n[k]) ==> p[n[k][j]])

with `k` for `i - size(m)`. Reads that owe one bound share its guard.

Soundness: the stated fact is `(c1 ==> b1) && (c2 ==> b2)` for the same cases,
and it encloses `p`. Where `p` is evaluated, `ck && bk` and `ck` are therefore
equivalent, so the conjunction stays equivalent to `p` by the argument above.
A read whose bound is not in scope as written, or only inside `p`, is refused.

### Literals (COLLECTION-002, COLLECTION-003)

An observed literal is read like a construction of its elements. Its size is
their number. A read at `i` has the case `i == k` for each position `k`.
Membership in a set literal is the disjunction of the equalities with the
elements, and an empty map has no key. A collection whose size is a numeral `n`
is read at a smaller numeral, or at the value of an `@Fin<n>`, without a fact,
because the bound is evident.

### Equality

`==` with a construction is extensional (CXXTYPE-016):

- sequences: `size(a) == size(b) && forall (@N j) { j < size(a) && j <
  size(b) ==> a[j] == b[j] }`;
- sets: `forall (T y) { y in a <==> y in b }`;
- maps: `forall (K j) { (j in a <==> j in b) && (j in a && j in b ==>
  a[j] == b[j]) }`.

Each read on the right is witnessed by its guard and lifted as above.

### Refusals

Refused by name: a read whose bound is not stated exactly in scope or is
stated inside the comparison that holds it; a read under a binder of that
comparison; the size of a constructed set or map; operands of the wrong
domain or number; more than 32 guards in scope of one read. A parameter,
binder or definition named like a construction is itself.

## Sequence membership and slices (SCHEMA-093)

`contains(s, x)` of a sequence is written as `exists (@N j) { j < size(s)
&& s[j] == x }`, the read witnessed by the conjunct before it and lifted
under the binder when `s` is a construction. The certificate is the one of
the written existential, byte for byte.

`slice(s, b, e)` is partial: it is defined where `b <= e <= size(s)`. The
compiler requires both facts where the slice is written, evident (`b` is
`@N(0)`, or both sides are one term) or stated exactly by a premise, a case
or an enclosing guard, because no read or size of an undefined slice may
enter a proposition. Its size is `natSub(e, b)` and its read at `j` is the
read of `s` at `b + j` under the condition `b + j < size(s)`; with `b` the
literal zero both are written without the arithmetic. Soundness: where the
slice is defined and `j < e - b`, `b + j < e <= size(s)`, so the condition
holds and the single case is equivalent to the read.

## Positions that do not observe

A lambda body, an argument of a Law, of a function or of a definition is a
term the reader receives as such: it instantiates a statement with it. The
compiler writes a construction there as the collection term that it denotes
([RFC 0068](0068-collection-terms.md)), and only there, so the certificate of
an observed construction stays the same. A slice denotes no term and is
refused there by name.

A Law whose parameters have a mathematical domain and which calls a
construction by its unqualified name is a typed Law; no type parameter is
needed to reach the typed reading.

## Limits

The reader's numeric mode treats `size`, `at` and choices as opaque atoms
and stops at "expected a scalar proposition under observation" when a Law
mixes arithmetic with quantified premises over reads of a construction
(for example "every element of `concat(s, t)` is `x`" from the same fact
about `s` and `t`), and associativity of `concat` stops at the quantified
branch limit. Both are limits of the reader's proof search, not of the
encoding; they are recorded for the reader owner.

The cardinality of a set or map, a filtered sequence and `fold_left` need
recursion and are not expressible as observations; they wait for reader
rules derived in the formal model. The membership of a sequence is written
as `exists (@N j) { j < size(s) && s[j] == x }`.

## Alternatives

- Reader nodes per construction with Rocq denotations: more trusted code
  for meanings that the existing observations already determine.
- Choice terms (`i < size(s) ? s[i] : t[...]`) in place of the lifted
  cases: in the reader's numeric mode a choice is an opaque atom, so the
  arithmetic of the cases is lost.
