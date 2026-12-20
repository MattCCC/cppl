# RFC 0048 — Mathematical input grammar and import correspondence

## Status

Superseded by [RFC 0049](0049-parametric-laws.md). The selector
proposal and grammar measurements below describe the earlier draft.

Draft for 1.2.0. [SPEC §10.7](../SPEC.md#107-mathematical-law-schemas)
and [FORALL-003](../SPEC.md#82-implication) define the requirements.
[GRAMMAR §3.1](../GRAMMAR.md#31-mathematical-law-units) and
[§29](../GRAMMAR.md#29-implication) define the concrete syntax.
[STATUS](../STATUS.md) records implementation coverage. This proposal
extends [0045](0045-mathematical-law-schemas.md),
[0046](0046-dependent-schema-specialization.md) and
[0047](0047-mathematical-arithmetic-models.md).

## Summary

Choose the input grammar explicitly. Preserve the typed proposition
through elaboration and replay. Keep a separate check that the source
theorem and the concrete target express the same mathematics. Report
which of these checks succeeded for each source declaration.

## Motivation

The MathComp declarations `mathcomp.boot.ssrnat.contraFleq` and
`mathcomp.boot.ssrnat.contraFltn` produced concrete Laws containing an
implication with a Boolean variable on the right. A reduced illustration
of the second shape is

```text
law demo(bool flag, @N x, @N y)
    expects ((((x <= y) -> flag)) && ((flag == false)))
    proves ((y + @N(1)) <= x);
```

The mathematical premise implies that x ≤ y is impossible. The other
reading tries to access a member named `flag` of the result of `x <= y`.
That reading fails for these scalars. A C++ overload of a comparison
can return an object with pointer semantics, so the same token shape
can also be intentional C++. Spacing, name conventions and observing
which proof succeeds cannot settle the author's intent.

The current schema driver writes a concrete C++L file and goes through
the ordinary driver. The latter sees the grouped member shape. Restoring
the correct interpretation requires keeping the input kind even across
that boundary. The original rejection remains part of the record.

## Goals

- Preserve each operator, argument, binder, premise and evaluation guard
  from its original context to the obligation accepted by the kernel.
- Support replay of an already lowered, proof-only Law on unchanged bytes.
- Define the exact boundary between a checked instance, a target proof,
  a checked correspondence and coverage of an upstream theorem.
- Make failures reproducible without rerunning unrelated successful inputs.

## Non-goals

This RFC adds no runtime mathematical types, native execution paths,
general dependent calculus, unrestricted recursion or trusted imports.
It introduces no assumption that a source model exists in C++L. In
particular, the conditions on infinite sets, analytic structures and
higher-order proofs are requirements for a future implementation.
Their names do not extend the closed list of concrete carriers.

## Proposed syntax

| Request | Grammar and output |
| --- | --- |
| Ordinary C++L invocation | Existing mixed C++ and specification syntax. A complete grouped member expression has its C++ meaning. |
| `cppl --cppl-math FILE` | Schema unit. Check each explicit application and its generated side obligations. |
| `cppl --cppl-math-laws FILE` | Proposed concrete mathematical unit. Check each already specialized Law. No instantiation step. |

The two explicit requests accept a single source and the evidence and
projection output options of math mode. Reject both selectors together,
additional inputs and ordinary compiler options. No file extension,
environment variable or content sniffing selects a grammar. Do not retry
a failed request through another entry point. The proposed selector is
for already concrete inputs. A schema specialization directly retains its
mathematical interpretation without requiring another driver invocation.

### Parsing decisions

| Input at a proposition boundary | Required interpretation |
| --- | --- |
| `proves (a -> b)` | Clause delimiters only. Implication in all three modes. |
| `proves ((a -> b))` | Additional grouping. Member in mixed mode, implication in both math modes. |
| `proves (((x <= y) -> flag))` | Same split, even if a type error follows. |
| `proves ((a -> (b)))` | Implication in all three modes. |
| `proves ((p->get(i)[k]))` | Postfix expression in mixed mode. No mathematical subscript production. |
| `proves ((p->ready) -> q)` | Member in the mixed antecedent, outer implication. |
| `proves (a -> b -> c)` | a implies (b implies c). |
| `proves (a <-> b -> c)` | a is equivalent to (b implies c). |
| `a -> b ? x : y` in math mode | Choice with guard (a implies b). |
| `expects (a == b, h : a < b)` in schema mode | An unnamed premise and a named premise. |
| `@Fin<(p ? a : b)>` | Parenthesized index expression. |
| `@Fin<p ? a : b>` | Reject at the question mark. |
| `@Seq<@Seq<@Z>>` | Two closing delimiters. |
| `P => Q` outside an arm | Reject. |

These are syntax decisions. For instance, a schema Boolean used as a
proposition needs `holds`. The table does not grant typing or evidence.
The two math modes share the connective hierarchy. In mixed mode apply
the complete grouped token test before removing redundant parentheses.
A nested arrow in a C++ argument or subscript cannot select a top-level
split. Clang owns the entire selected C++ subexpression. An error is
final for that request.

### Static semantics and proof obligations

| Rules | Required boundary |
| --- | --- |
| SCHEMA-001–014 | Scope of existing schema constructs, explicit applications, quotient side Laws and guarded arithmetic. |
| SCHEMA-015–017 | Input selection and preservation of the resolved proposition. |
| SCHEMA-018–026 | Ordered substitution, domains, level and type identity, name scope and quantification. |
| SCHEMA-027–036 | Signatures, equality, witness scope, definedness and the concrete value interpretation. |
| SCHEMA-037–040 | Exact division conventions and separate quotient and lift obligations. |
| SCHEMA-041–048 | Scope of an imported claim, provenance, refusal, replay, accounting and invalidation. |
| SCHEMA-049–053 | Representation relation, elaborated applications, coercions and normalization. |
| SCHEMA-054–062 | Requirements on individual mathematical models. |
| SCHEMA-063–065 | Induction, reconstruction of proof steps and independent replay. |

For example, consider this schema.

```text
law select(@Type T, @Seq<T> xs, @N i, @N j)
    expects (hi : i < size(xs), hj : j < size(xs), i == j)
    proves (at(xs,i,hi) == at(xs,j,hj));
@instantiate select(@Z) as select_integer;
```

The concrete obligation quantifies an integer sequence and two naturals,
retains the two bounds followed by equality of the indices, and compares
the two selected values. Dropping either bound or swapping the witnesses
is an error even if a solver could recover the missing bound. This
application proves nothing about an unspecified element type. A
`@Fin<@N(0)>` universal is empty. The corresponding existential cannot
be established by constructing the integer zero.

The proof of a quotient lift needs equivalence of the relation and
invariance of its result. For the relation that relates every two
integers, a constant lift respects it. An identity lift would imply
0 = 1. Even a main Law that never distinguishes those values cannot
waive this separate check.

## Import protocol and diagnostics

Use the formal export from each pinned environment. Preserve the existing
D1 bytes. Put newly available proof material in a separately versioned
side file keyed by the source revision, declaration identity and digest
of the original record. Check the join in both directions. Reject
conflicting duplicates and wrong versions. Record an explicit reason
for an unavailable body. Preserve the upstream notices and the path to
the third-party record with each batch.

| Stage | Required retained data | Example refusal |
| --- | --- | --- |
| Extraction | Environment and tool revisions, declaration identity, elaborated type, universes, binders, dependencies, availability of body | Missing declaration or mismatched environment |
| Classification | Declaration kind, required models, resolved source instances, opacity and assumption dependencies | Unresolved implicit argument |
| Translation | Original declaration and digest, typed substitutions, source to target binder map, preserved obligations and exact target bytes | Unsupported carrier or stronger guard |
| Correspondence | Representation relations, checked bridges at actual arguments, quantified coverage and side conditions | Missing zero case or missing converse |
| Reconstruction | Proof route, original claim, all auxiliary claims and exact dependency edges | Unsupported elimination or cyclic evidence |
| Replay | Input kind, typed claim identity, evidence identity, tool and kernel versions, policy and outcome for each obligation | Different premise or rejected evidence |
| Accounting | Unique root, aliases, coverage class, separate target and correspondence results, immutable attempt records | Incomplete closure or incompatible cache entry |

A failed stage may leave a candidate for another stage to investigate.
It never confers a later success. Keep the first failed stage, reason,
file span or declaration key, and the original input reference. When a
particular witness, argument, operator or obligation fails, show the
expected and actual types or conditions and the related source locations.
For a mixed member error identify the chosen grammar. Do not repair the
source automatically. A new attempt references the old attempt and
retains its own outcome, even when both contain identical source bytes.

Check bound identities and dependency closure before deduplication.
Scheduling may skip unchanged work using SCHEMA-048. The new input
kind invalidates a prior replay decision for the same text. Extraction
and correspondence must be reproducible without a translator from a
third intermediate language. The source proof may be unavailable.
An independent reconstruction on the exact claim then records its own
route. It cannot be described as a translation of the missing term.

## Runtime semantics, erasure and C++ interoperability

Both math requests produce proof material only. They create no code,
storage, initialization, calls or exception paths. No proof input may
be used as a preprocessed native source. Ordinary C++ retains its
language version, contextual words, templates, overload resolution,
standard-library behavior, constant evaluation, RTTI, exceptions, ABI
and FFI. A separately requested mixed rendering must round-trip to the
same typed claim or fail. It may not replace an imported source or use
a truth comparison to force another parse.

## Safety and trust impact

The compiler's obligation includes preserving the statement. A kernel
proof of a different proposition cannot certify that obligation. Retain
the input kind and typed identity in the binding from the compilation
request to the proof artifacts. Check this binding on replay. A missing
binding precludes claiming correspondence for that artifact. Reuse
existing proof checking and assumption reporting. No caller-supplied
tag, digest, declaration, cache, external proof assistant result, solver
or accelerator can grant kernel acceptance. No unsafe C++ path enters
either grammar. Bound parsing, expansion, normalization and replay.
Fail on exhaustion without dropping a proof or reporting partial success
for the whole unit.

## Alternatives considered

- Guessing from names, whitespace, the type of the left operand, C++
  diagnostics or a successful proof makes parsing unstable. In particular
  a grouped comparison may have an overloaded result.
- Giving all grouped arrows logical priority changes valid mixed member
  expressions. Giving all grouped arrows C++ priority loses implications.
- Rewriting imported conclusions, adding hypotheses or simplifying a
  Boolean comparison to influence recognition destroys the original
  regression and can change definedness.
- A new implication token would require migration of existing mathematical
  inputs. Explicit selection preserves their bytes.
- Keeping only the schema selector leaves no entry for previously
  specialized, body-free Law batches.

## Drawbacks and compatibility

The request and cache identity gain a dimension. Tools displaying or
replaying an isolated declaration must retain its context. Older artifacts
can still be evaluated under their existing profile and policy. They lack
the new correspondence claim until rechecked. This proposal reserves
words only in the two explicit math grammars. Check existing schema
sources against the closed syntax before migration. An incompatible
input stays in the queue with its reason. The ordinary driver remains
the default.

## Testing strategy

1. Check both §3.1 entry productions independently with no precedence
   directives or conflict suppression. Split the four grammar blocks
   into declarations, shared expressions, concrete declarations and
   concrete replacements. For the schema start at `unit` in the first
   two. For the concrete input start at `concrete-unit` in the last
   three, replacing `atom` and `product` before reachability. Treat
   `id`, `numeral` and each quoted spelling as distinct terminal kinds.
   Expand a group to its alternatives, an option to empty or the group,
   and repetition to empty or the group followed by that repetition.
   Generate a Bison IELR(1) automaton with `%expect 0` and warnings as
   errors. Reject undefined symbols, unreachable intended forms and
   any conflict. This checks the grammar after lexical classification.
2. Separately test token boundaries, comments, keywords versus longer
   identifiers, `<->` versus separated punctuation, closing angles,
   nested calls, named and unnamed premises, and malformed grouping.
   Check the decision table under each applicable request. Compare
   operator trees, types and binding identities before and after projection.
3. Exercise capture, reversed transport, wrong-branch witnesses, empty
   domains, mismatched levels, quotient lifts, negative dividends and
   zero divisors. Retain negative cases with unprovable side conditions.
4. Replay the two verbatim MathComp declarations under both applicable
   requests. The mixed request must retain its existing diagnostic. The
   new concrete request must produce an implication with the original
   Boolean consequent and reach ordinary verification. Record the actual
   evidence outcome separately. A syntax pass cannot certify either Law.
5. Check native member access, a comparison overload returning a pointer,
   and unchanged erasure. Mutate the grammar selector, claim, premise,
   proof and dependency closure independently. Require rejection of each
   mismatched artifact. Check invalidation of dependent batches and
   retention of unrelated results.
6. Reconcile all source keys to results and aliases. Check reproducibility
   of identities and independent replay with `cppl-recheck`. Keep tests,
   auxiliaries and unchecked candidates out of the reusable count.

### Review observations

Bison 3.8.2 reported two shift/reduce conflicts with an optional
`[ id ":" ]` prefix before the premise expression. The two alternatives
in §3.1 remove both conflicts. The schema and concrete token grammars
then had zero conflicts. The repository grammar coverage table tracks
its registered productions separately. Neither check proves conformance
of the handwritten parser or correctness of the mathematical bridges.

The review also parsed the last local batch as tokens against those
automata. All 750 schema units and all 747 available concrete declarations
were syntactically accepted. Three length refusals preceded concrete
parsing. This is a sample of the import pipeline. No proof count or
full-corpus coverage follows. For comparison, the SHA-256 digests of
the declaration column in batch order, with LF after every entry, are

| Input | SHA-256 |
| --- | --- |
| Schema | `5a2005960c82bc6124958c862ec1ecb549d7b32b636cf6a61026afbb3d19acf7` |
| Concrete | `511a22400f3fab5abb7518136b96fd7ff7398a93378c63a72607af8534fdca64` |

The existing mixed driver reproduced the two member diagnostics. An
ordinary C++20 comparison returning a pointer compiled successfully.
The `select_integer` example reached assumption-free independent replay.
These results do not cover the proposed concrete entry point.

## Unresolved questions

The proposed public spelling is `--cppl-math-laws`. The grammar decision
is independent of the flag spelling. The mechanism binding a typed claim
to existing evidence must be demonstrated end to end before declaring
support. A missing replay check, representation or kernel rule remains
an explicit implementation gap. Any future extension of the core or
its evidence format requires its own review.
