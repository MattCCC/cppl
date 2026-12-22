# Portable VIR, resource certificates and whole-module archives

`cppl-vir` accepts a typed JSON model on standard input. A frontend can
generate the document using its own parser and ordinary JSON tools. It
needs no Clang cursor, C++L syntax tree, compiler ID or kernel term.
Verification covers **only the submitted model**. Each module result says
`"scope":"submitted-vir-only"` and `"sourceCorrespondence":"UNVERIFIED"`.

The [integration guide](sdk/README.md) covers standalone installation,
C and Rust clients, TypeScript producers, the JSON-RPC session, transport
limits, compatibility checks and reproducible verification bundles.

## Build without a source frontend

Use the project C++ toolchain and CMake with a separate build directory.
The standalone configuration skips LibClang discovery, C++L parsing,
elaboration, erasure and native code generation. It builds the same
obligation generator, automation, proof kernel and resource checker.
The source checkout still supplies the inputs to the version digest.

~~~sh
cmake -S . -B build/vir -G Ninja -DCPPL_VIR_ONLY=ON -DCPPL_BUILD_TESTS=ON
cmake --build build/vir --target cppl-vir cppl-recheck
ctest --test-dir build/vir -R '^vir_standalone' --output-on-failure
build/vir/bin/cppl-vir capabilities
build/vir/bin/cppl-vir verify < tools/cppl-vir/examples/countdown.json
~~~

The [capability document](schema/capabilities.json) lists the versions,
module features, exact semantics, size limits and available source adapters.
With `CPPL_VIR_ONLY=ON`, `sourceAdapters` is empty. Source commands are
rejected. All other operations work in either build. A producer can use
the compiler build for lowering and send the resulting bytes to a
standalone verifier built from the same semantic sources.

## Run the examples

From the repository root with the usual development dependencies installed,
build the tools and run the focused integration and corpus tests.

~~~sh
cmake --preset dev
cmake --build --preset dev --target cppl cppl-vir cppl-recheck fuzz_vir_wire fuzz_vir_archive unit_vir_test unit_vir_archive_test
ctest --test-dir build/dev -R '^(unit_vir_test|unit_vir_archive_test|e2e_vir_interchange|fuzz_vir_archive_replay|fuzz_vir_wire_replay)$' --output-on-failure
~~~

The following Bash session uses `jq` to read a package pin and a Node
runtime with TypeScript type stripping for the billing example. Both are
optional for the verifier. Use matching verifier digests across builds.

~~~sh
set -euo pipefail
bin=build/dev/bin
vir=$bin/cppl-vir
examples=tools/cppl-vir/examples
mkdir -p tmp
work=$(mktemp -d tmp/portable.XXXXXX)
"$vir" semantics

# Compile the original Law normally and export its typed statement.
"$bin/cppl" -std=c++20 -fsyntax-only "$examples/algebra.cpp" \
    --cppl-emit-evidence="$work/original"
"$vir" lower-cppl algebra.cpp algebra < "$examples/algebra.cpp" > "$work/algebra.json"
"$vir" pack --evidence "$work/original" < "$work/algebra.json" > "$work/algebra.pack"
pin=$(jq -er .digest "$work/algebra.pack")

# Instantiate the same Law on gross minus fee and tax.
sed "s/PACKAGE_DIGEST/$pin/" "$examples/discount.json" |
    "$vir" verify --import "$work/algebra.pack"

# Prove a C17 minimum contract and reuse the integer Law in a separate goal.
sed "s/PACKAGE_DIGEST/$pin/" "$examples/minimum.json" > "$work/contracts.json"
"$vir" lower-c --import "$work/algebra.pack" minimum.c "$work/contracts.json" \
    < "$examples/minimum.c" > "$work/native.json"
"$vir" verify --import "$work/algebra.pack" < "$work/native.json"

# Export just the C function and its contract as an independent provider.
jq '.imports = {} | .obligations = []' "$examples/minimum.json" > "$work/standalone.json"
"$vir" lower-c minimum.c "$work/standalone.json" < "$examples/minimum.c" \
    | "$vir" pack > "$work/native.pack"
native=$(jq -er .digest "$work/native.pack")

# Use the C contract and the C++L Law in a single TypeScript submission.
node "$examples/billing.ts" "$pin" "$native" > "$work/billing.json"
imports=(--import "$work/algebra.pack" --import "$work/native.pack")
"$vir" verify "${imports[@]}" < "$work/billing.json" > "$work/report.json"
jq '.obligations[] | {name, statement, status, strategy, at}' "$work/report.json"
"$vir" evidence "${imports[@]}" < "$work/billing.json" > "$work/proofs"
"$bin/cppl-recheck" "$work/proofs"

# Inspect the two foreign declarations without claiming their implementations.
"$vir" lower-cpp decl.cpp "$examples/decl.json" < "$examples/decl.cpp" | "$vir" verify

# A false bound fails with a diagnostic at origin.ts line 14, column 6.
if "$vir" verify < "$examples/rejected.json" > "$work/error.json"; then exit 1; fi
jq '.diagnostics, .obligations[].counterexample' "$work/error.json"
~~~

The [billing producer](examples/billing.ts) constructs terms for exact
integer cents, proves that net is between zero and gross when the fee is in
range, and requests `algebra/sum_commutes`. An optional second pin adds
`cap_fee`, which calls the imported `native/minimum` with two `u32` values
and proves that the fee is within the limit. The producer models a small
expression language. It makes no claim about JavaScript `number`, parsing
arbitrary TypeScript, external input conversion or the event loop.

## CLI contract

Use one process per submission. Read a complete document and check the exit
code. Zero indicates success for the selected operation. A rejected request
normally writes a [result](schema/result.json) with `success: false` on
stdout and exits nonzero. Treat a failed process, missing output, a version
mismatch or truncation as rejection. Never publish a failed artifact.

| Operation | Input | Successful stdout |
| --- | --- | --- |
| `capabilities` | none | [Machine-readable interface description](schema/capabilities.json) |
| `semantics` | none | The entire required semantic profile |
| `canonical` | [module](schema/module.json) | Normalized JSON after structural, type, scope and import checks |
| `verify` | module | [Result](schema/result.json) with claims, premises, foreign inventory, diagnostics and obligations |
| `evidence` | module | Existing canonical CPPL evidence for independent `cppl-recheck` |
| `resources --evidence FILE` | canonical resource certificate | [Resource judgment](schema/resources.json) and its assumptions |
| `resource-exports --evidence FILE` | canonical resource certificate | [Imported summaries and effect counts](schema/resource-exports.json) |
| `link-resources --unit CERT EVIDENCE ...` | [Pinned graph](schema/resource-link.json) | [Replayed units and checked edges](schema/resource-graph.json) |
| `export-goals NAMESPACE` | closed Law evidence | [Portable kernel questions](schema/goals.json) |
| `prove-goals [--proof FILE]...` | [Questions](schema/goals.json) | [Closed proofs](schema/proven-goals.json) |
| `bind-c`, `bind-cpp`, `bind-cppl` | source and explicit files described below | [Source and object replay report](schema/binding.json) |
| `ffi-c`, `ffi-cpp` | native prototypes and contract sidecar | [FFI contract request](schema/ffi.json) for `bind-c` or `bind-cpp` |
| `pack [--evidence FILE]` | standalone provider module | [Package](schema/package.json) containing statements, bodies and checked Law proofs |
| `lower-cppl LABEL NAMESPACE` | C++L text | A module of supported elaborated Laws and verified functions |
| `lower-c LABEL SIDECAR`, `lower-cpp LABEL SIDECAR` | C17 or C++20 text | A module constructed from Clang and [sidecar contracts](schema/contracts.json) |
| `archive` | standalone JSON provider or local Laws | Canonical archive of the decoded VIR |
| `archive-cppl LABEL` | standalone C++L text | Canonical archive of the elaborator's whole VIR module |
| `inspect-archive` | complete archive | [Structural summary](schema/archive-info.json) and full module digest |

For a consumer, put one `--import FILE` per dependency immediately after
the command and before any positional arguments. Only explicit CLI paths
are opened. Model labels never select a library. The `lower-*` commands
and `canonical` do not check proofs. Always follow them with verification.
The installed schemas are under `share/cppl/vir/schema`. Keep them
together for relative references. Schema validation checks shape. The
decoder also checks cross-field constraints, limits and semantics.

A successful verification can contain trusted declarations, relative
claims, vacuous claims or just a foreign inventory. Match the requested
qualified name and expected statement, inspect `claims[].assumptions`,
`total`, `vacuous`, `floatingEnvironment` and `dependencies`, and apply
your policy to `foreign` and `assumptions`. The `declarationKind` on each
claim preserves the distinction between an explicit obligation, a reusable
Law and a function. The `providers` list maps every import to its frontend,
package pin, module digest and optional compiler evidence fingerprint.
An explicit trusted Law is
`TRUSTED`. A `PROVEN` claim with premises depends on each listed assumption,
including transitive ones. On failure no partial `PROVEN` claim is
published. An `UNRESOLVED` result can mean that proof search was incomplete.
The optional counterexample reports assignments when the existing search
supplies them. A diagnostic with no location uses an empty label and zero
coordinates. Diagnostic prose and strategy names are explanatory.

## Implement a producer

1. Resolve the source program's types, promotions, evaluation rules, control
   flow and external dependencies. Reject any construct you cannot represent.
   Start with the [provider](../../tests/fuzz/corpus/vir_wire/valid) and
   [consumer](../../tests/fixtures/vir/consumer.json) documents.
2. Emit `format` equal to `cppl-vir-1`, a unique `module` namespace, a
   `frontend` identifier and the exact `semantics` object. Declare the
   capabilities used. List unsupported source features separately in
   `unsupported`. The two sets must be disjoint. Each entry in `types`
   names a scalar alias or a sum description. Aliases add no refinements
   or currency guarantees.
3. Preserve declaration order, provide `params` as ordered name/type pairs
   and use `at` triples such as `["account.rs","8","3"]`. Coordinates are
   positive uint32 decimal strings. Wrap an expression as
   `["at",location,term]` for more precise attribution. Treat labels as
   untrusted data in a diagnostic UI.
4. Pin dependencies by namespace and digest in `imports`. Use a bare name
   for an earlier local declaration or `module/name` for an import. Emit
   explicit obligations for facts your frontend relies on. Check your
   expected inventory against the response, including unused declarations.
5. Exercise invalid translations as well as successful cases. The
   [integration test](../../tests/e2e/vir_interchange.sh) includes a
   forged proof with a recomputed package pin, swapped arithmetic, failed
   preconditions, stale versions and a changed implementation.

### Types and semantics

| Domain | Encoding and obligations |
| --- | --- |
| `Z`, `N` | Mathematical integers and naturals. Literal payloads fit signed 64 bits, with nonnegative naturals. Computation uses the existing mathematical domain. |
| `i8` through `i64`, `u8` through `u64` | Widths 8, 16, 32, 64. Signed overflow must be ruled out. Unsigned operations wrap modulo the width. Definedness obligations include division. |
| `f32`, `f64` | IEEE binary formats and round-to-nearest ties-to-even. Literals carry unsigned decimal raw bits, preserving signed zero and NaN payloads. The floating environment remains a correspondence condition. |
| `bool` | Literal strings `"0"` and `"1"`. Comparisons produce Booleans. Propositions are specification terms and cannot be returned as scalar values. |

All integers are canonical decimal strings with no leading plus, extra
zeros or negative zero. Use `["literal","u64","18446744073709551615"]`.
A string term is a bound variable. Operators use prefix arrays with fixed
arity. The [term schema](schema/module.json) enumerates the spellings.
Operands must already agree in type. Use `convert` for supported explicit
integer conversions. A mathematical value cannot be narrowed to machine
arithmetic in this profile. Use `all`, `any`, `iff`, `implies`, `forall`
and `exists` in specifications. An executable `if` selects one of two
same-typed continuations. Boolean `and` and `or` short circuit. Resolve all
implementation-defined choices before submission. Only pure value
expressions are admitted. This profile has no memory, ownership, nullable
values, references, lifetime effects, resource tokens, exceptional exits,
concurrency, recursion or unknown calls. Never omit those effects
to make a program fit.

### Sum values

Declare `sums` and the capabilities of the payload types. The
[sum example](examples/sums.json) exercises these three models.

| Declaration in `types` | Complete case set |
| --- | --- |
| `"Maybe":{"kind":"optional","value":"u32"}` | `some` with a payload, `none` without one |
| `"Reply":{"kind":"expected","value":"u32","error":"i32"}` | `value` and `error`, each with a payload |
| `"Choice":{"kind":"variant","alternatives":["u32","u32"]}` | `alternative<0>`, `alternative<1>` and the payload-free `valueless` |

Use built-in scalar names in descriptions. A variant has one to eight
ordered alternatives. Equal payload types still have distinct indices.
The portable type identity covers the kind and ordered payload signature.
It survives renaming the type in another frontend. Public operations are
on abstract values. No storage layout or native library identity is implied.

~~~json
["make","Maybe","some","amount"]
~~~

`make` constructs a value in a function body. Pass null for a payload-free
case. Use `["is","item","some"]` to test a named value. In a clause,
`["when","item","some","v",["eq","result","v"]]` requires the equality
only in that state. Add an explicit state assertion when presence matters.
An inactive payload cannot be extracted.

~~~json
["match","item",[["some","v","v"],["none",null,"fallback"]]]
~~~

Declare `branches` to use `match` in function result position. The
subject is a bound name. Every case needs exactly one arm. The binder
is a fresh name scoped to that arm or null for a payload-free case.
The existing case engine checks the continuation for every state.
The verifier rejects raw sum literals, numeric operations on sums,
implicit default arms and comparison of inactive observations.

### Loop bodies

With `loops` and `branches`, a function body can be one
[tail loop](examples/countdown.json). Each state tuple lists a fresh name,
value type, initializer and update. Initializers see only function
parameters. The Boolean `while` guard, invariants, measure, return expression
and all updates see the same current tuple. On a true guard every update
is evaluated before the next iteration, including updates whose values
the result ignores. A false guard selects `return`.

Supply one to eight state values and one to eight invariants. The generator
checks each invariant initially and after a step. An unsigned integer or
`N` expression in `decreases` requests a proof of descent. With
`decreases: null`, callers must allow partial correctness. Inspect
`claims[].total` for the status including callees. Place identities, versions
and back edges are internal. No tuple member denotes a pointer or a
caller-owned location.

Add `loopControl` for [structured loops](examples/nested.json).
Each state entry is now `[name,type,initializer]`. Use `body` and
`after` instead of an implicit update and `return` expression.
Every control node has its own `at` coordinate. A control node can be
another loop, an `if` with `condition`, `then` and `else`, a `return`
with `value`, a `break` or a `continue`.

~~~json
{"kind":"continue","at":["counter.rs","7","5"],"values":[["sub","i",["literal","u32","1"]]]}
~~~

Jumps target the innermost active loop. An optional `values` tuple
replaces its whole state simultaneously. Omitting it preserves the state.
A continuing path rechecks membership, invariant preservation and any
requested descent. A break runs `after` with the actual exit values and
the facts on the break path. Only the ordinary false edge implies a false
guard. The inner `after` can read its final local values and pass them
to a jump targeting the outer loop. Inner names cannot escape into the
outer loop's own `after`. A return exits the function directly.

The decoder bounds active loops to four and expanded control nodes to 64.
Each loop guard and control branch consumes the function's branch budget.
The ordinary expression and archive limits also apply.

### Declarations and trust

- A `law` or `obligation` states a universally quantified `claim` with
  optional `requires` predicate or null. Use `by: null` for ordinary
  verification. A local `by` requests an exact earlier unconditional Law
  with the same parameter types. An `assumption` has no proof. Local reuse
  goes through the compiler's ordinary proof and trust closure machinery.
- A `function` names a scalar or sum type in `returns`. It has a list of
  `requires`, an `ensures` predicate with the reserved `result` binder
  and an expression or loop `body`. A `call` inside the body may target
  only an earlier defined function. Each call must establish the
  callee's preconditions.
- An `external` has a declared ABI and `trust` of `trusted` or `unverified`.
  Even a trusted contract leaves the implementation `UNVERIFIED`. These
  records cannot be called or used as logical premises.
- The [C sidecar](examples/minimum.json) lists one contract per Clang
  declaration in order. For `lower-c` and `lower-cpp`, only prototypes
  have `trust`. The [FFI request commands](#check-an-ffi-contract) take
  prototypes without a trust designation. The native adapter
  admits plain value parameters, Boolean and 32/64-bit native integer
  types, a single return, selected binary operators and a conditional.
  Clang resolves the host widths. Unsupported conversions, effects and
  attribute-bearing declarations are refused. The C++L adapter projects
  recognized scalar declarations from the existing elaborator. Supply
  standalone ASCII without preprocessing. Neither adapter replaces the
  full compiler or certifies that a model describes the executable.

## Proof portability and identities

A provider contains Laws and defined functions. It can reuse previously
verified packages through pinned imports. It cannot export assumptions,
foreign declarations or proofs that depend on trusted premises.
Pass the entire dependency closure with one `--import FILE` per package.
The decoder checks direct pins at each level, rejects extra packages,
cycles and conflicting namespaces, and resolves providers before callers.
`graph` prints the verified closure with declaration references and
provider pins. Plain `pack` verifies the provider. Add repeated
`--select NAME` options to export selected declarations and their required
local dependencies. The tool checks the original and the projection.
For a Law-only document without imports, `pack
--evidence FILE` accepts existing compiler evidence with one closed proof
per Law and no definitions. It rechecks the input, resolves each subject
and checks its portable proof against the newly generated statement. The
SHA-256 of that file is recorded as `inputEvidence`, otherwise null.

A package binds the kernel and core versions, verifier semantics digest,
canonical provider, proof inventory and input evidence fingerprint. Its
pin is SHA-256 over compact canonical JSON excluding the outer `digest`
field and trailing newline. Keys are sorted by ASCII bytes, arrays retain
their order, duplicate keys and JSON numbers are refused. Use the tool's
canonical bytes when computing pins. The module digest includes labels,
coordinates, capabilities and imports. Neither digest authenticates an
author. Obtain expected pins through your own trusted distribution channel.

The `verifier` field combines the compiler's semantic source digest with
the interchange and JSON sources, schemas and tool build definition.
Relative paths are sorted and CRLF is normalized to LF. Both build modes
use the same inputs. A change to this identity requires a fresh package
and consumer pin. It does not change the native compiler interface format.

The stable Law name selects a candidate. The `statement` digest covers the
existing portable core question and its reachable definitions. Equivalent
binder renaming across producers preserves that question. A string-valued
`by` must match the provider's ordered parameter types. The portable reader
and kernel check the proof against both independently generated goals.
Failed imports cannot fall back to search. Every linked function body and
contract is verified again. Versions, namespaces, signatures, inventory
and pins must match exactly. Regenerate packages after incompatible changes.

For an instance of a closed universal Law, declare `lawArguments` and
provide an object in `by`. The [discount example](examples/discount.json)
uses three consumer parameters to instantiate a two-parameter Law.

~~~json
{"law":"algebra/sum_commutes","arguments":[["sub","gross","fee"],"tax"]}
~~~

For a conditional provider and an unconditional target, the existing
`apply` rule creates a premise subgoal. The default witness is reflexivity.
To discharge the premise with an earlier unconditional Law at the caller's
binders, add `"premise":"witness"` to the argument object. Conditional
targets require a proof of the complete implication.
Each term must match its provider
parameter's type and be defined wherever the proof uses it. The ordinary
`exact` proof path checks the instantiated conclusion against the consumer
claim. A wrong substitution fails even for an independently provable claim.
Each instance names its imported Law in `dependencies`. Use a single
provider for any one universal statement in the argument form. Requesting
multiple indistinguishable candidates is rejected.

## Submit a kernel proposition

The [product example](examples/kernel-goals.cmake) creates a question
about a pair of integers. A producer can use any closed proposition and
reachable definitions supported by the installed kernel and evidence
codec. This includes propositions over products and indexed values.
Supply the current verifier digest, a namespace, a frontend label and
one to 64 named goals with source coordinates. A `question` accepts
a [JSON tree](schema/goals.json) with definitions and a proposition.
Arrays are tagged terms, decimal integers are strings and `{"bytes":"pair"}`
denotes a counted name. The artifact codec decides which terms are valid.
The product example compares the evidence for both representations.

~~~json
{"definitions":[],"proposition":["forall",["indexed","4",["int","8","u"]],["eq",["indexed","4",["int","8","u"]],["var","0"],["var","0"]]]}
~~~

Alternatively, supply canonical text for one
[portable question](../../compiler/artifact/include/cppl/artifact/portable.hpp).
Use empty display fields, zero coordinates, no premises and the writer's
empty proof slot `(trusted)`. This marker supplies no fact to proof search.
The verifier checks formation and reconstructs the exact question before
search. `export-goals` projects questions from checked Law-only compiler
evidence or a single portable answer under its original namespace. It drops
the proof after checking it. When portable evidence has erased coordinates,
the returned location refers to the artifact digest at line 1, column 1.

~~~sh
vir=build/vir/bin/cppl-vir
work=$(mktemp -d)
cmake "-DVIR=$vir" "-DOUT=$work" -P tools/cppl-vir/examples/kernel-goals.cmake
"$vir" prove-goals < "$work/goals.json"
"$vir" prove-goals --proof "$work/pair.proof" < "$work/reuse.json"
build/vir/bin/cppl-recheck "$work/consumer.proof"
~~~

Use `by: null` for search or supply a qualified `law` and SHA-256 `digest`
of the exact bytes in a previous answer's `proof` field. Preserve its
final newline when extracting it, for example with `jq -jr`. Supply each
proof once. A failed import never falls back to search. Each answer has
its own independently replayable proof and no premises. Each request and
each proof file is bounded to 2 MiB. Up to eight proof files may be
provided. The total proof output budget is 16 MiB. An unsuccessful search
reports `UNRESOLVED` and publishes no partial answers.

## Check an FFI contract

Use the adapter build to check a caller's scalar API against a native
provider. The consumer supplies [prototypes](examples/ffi.h) and a
[contract sidecar](examples/ffi.json). The provider supplies its own
sidecar, source, model, proof and object. This Linux x86-64 example uses
the same sidecar on both sides. Use the Clang configured for this build.
Check `cppl-vir capabilities` for `ffi-c` or `ffi-cpp` in `sourceAdapters`.

~~~sh
vir=build/dev/bin/cppl-vir
examples=tools/cppl-vir/examples
work=$(mktemp -d)
"$vir" ffi-c ffi.h "$examples/ffi.json" < "$examples/ffi.h" > "$work/api.json"
cp "$examples/ffi.c" "$work/input.c"
"$vir" lower-c input.c "$examples/ffi.json" < "$work/input.c" > "$work/model"
"$vir" evidence < "$work/model" > "$work/proof"
clang --no-default-config -x c -std=c17 -nostdinc -Werror -O0 -c "$work/input.c" -o "$work/api.o"
"$vir" bind-c --ffi "$work/api.json" input.c "$examples/ffi.json" \
  "$work/model" "$work/proof" "$work/api.o" < "$work/input.c"
~~~

For C++20 use `ffi-cpp`, `lower-cpp`, `bind-cpp`, `input.cpp` and
`-x c++ -std=c++20`. Supply any `--import FILE` options first. For a
Linux shared library put `--shared LIB` before `--ffi FILE`.

The [version 1 request](schema/ffi.json) describes one complete API of
1 to 64 externally linked, non-inline functions in declaration order.
The [source restrictions](#implement-a-producer) apply to both sides.
Use named, by-value
Boolean or integer parameters, with the same names on both sides.
The consumer's sidecar lists the required preconditions and postcondition
of each function, without a `trust` field, and an empty `obligations`
array. Prototypes alone supply no evidence.

The checker regenerates the entire request from the provider. It requires
exact agreement after canonical JSON encoding, including ordered terms,
module and import pins, frontend, target triple, verifier digest, native
symbols and Clang's canonical signature digests. Two integer types of the
same width can have different native signatures. A mismatch fails before
any successful result is published. A matching request still requires all
the [source and object checks](#reproduce-the-lowering-and-native-object).

Require exit status zero and a `native.ffi` record with the digest of
the canonical request. The digest excludes trailing whitespace. Without
`--ffi` there is no consumer comparison. The report's `verification`
section describes the model's proofs. The caller must meet each
precondition. Its code, source correspondence and the implementation
loaded at runtime stay `UNVERIFIED`. No request or report can be imported
as a proof of an arbitrary foreign call.

## Reproduce the lowering and native object

The [binding example](binding.cmake) exercises all three source adapters.
Use the adapter build and its configured Clang. Use `input.c` or
`input.cpp` as the compilation basename, the default host target and
the flags below. The source label is independent of the basename.

~~~sh
vir=build/dev/bin/cppl-vir
work=$(mktemp -d)
cp tools/cppl-vir/examples/minimum.c "$work/input.c"
jq '.imports = {} | .obligations = []' tools/cppl-vir/examples/minimum.json > "$work/spec"
"$vir" lower-c minimum.c "$work/spec" < "$work/input.c" > "$work/model"
"$vir" evidence < "$work/model" > "$work/proof"
clang --no-default-config -x c -std=c17 -nostdinc -Werror -O0 -c "$work/input.c" -o "$work/input.o"
"$vir" bind-c minimum.c "$work/spec" "$work/model" "$work/proof" "$work/input.o" < "$work/input.c"
~~~

Use `bind-cpp` with `-x c++ -std=c++20` for C++. Put any `--import FILE`
arguments before the label. For C++L use
`bind-cppl LABEL NAMESPACE MODULE EVIDENCE` and supply the source on stdin.
All three commands compare the entire normalized lowering, replay the
fresh proof and require the exact bytes produced by `cppl-vir evidence`.
Claims must be nonvacuous and free of trusted premises. For C and C++
the unit must consist of non-inline external definitions. The verifier
compiles in private storage, compares the full object (up to 2 MiB)
and checks each strong symbol with the driver's configured LLVM tools.
The report pins the source bytes, metadata, evidence and object. A change
to the source that leaves its model and object unchanged still changes
the source digest. Compare the returned digests against your build inputs.

For a Linux single-object shared library, add `--shared LIB` after imports.
The fixed link uses the configured Clang, the same target, `--no-default-config
-nostdlib -shared -Wl,--build-id=none,-z,defs` and the regenerated object.
The complete library and its strong dynamic definitions must match. See
[the integration test](binding.cmake). Runtime loading and absence of
interposition remain explicit assumptions (BIND-007, BIND-008).

The result records reproducibility under the selected tools. It assumes
correct translation by the adapter and compiler. Keep ordinary native
link checks for programs and libraries. Source replay grants no native
interface or erasure authority. C++L replay covers the source lowering only.

## Whole-module archives

Use the [C++ API](../../vir/include/cppl/vir/archive.hpp) with the
`cppl::vir_archive` target. `serialize` returns the bytes and digest,
`deserialize` returns an owning `vir::Module`, and `module_digest` computes
the same digest. All three return errors for invalid data. The ordinary
compiler has no dependency on this library.

~~~sh
"$vir" archive-cppl algebra.cpp < "$examples/algebra.cpp" > "$work/source.vir"
"$vir" inspect-archive < "$work/source.vir"
"$vir" archive < "$work/algebra.json" > "$work/decoded.vir"
"$vir" inspect-archive < "$work/decoded.vir"
"$vir" verify < "$work/algebra.json" | jq .virDigest
~~~

The last two digests agree. Source elaboration can assign different
identities and ranges from a JSON producer. The full digest includes
those fields. Use the portable statement digest to compare Law questions.
Imports, foreign declarations and explicit request metadata live outside
the native module. The JSON archive command rejects such submissions.
Keep the original JSON and pins for verification. The source command
accepts standalone input under the same preprocessing restrictions as
`lower-cppl` and also captures non-scalar elaborated nodes, including loops
and proof steps. The snapshot contains exactly the compiler's VIR module,
without the rest of the elaboration context, compiled objects or verdicts.
Inspection grants no authority to any embedded assumption or symbol.

Archive version 1 starts with the ASCII bytes `cppl-vir-archive-1` and a
space, followed by the fields in [schema order](../../vir/src/archive_fields.hpp).
Modules with explicit trusted memory requests use version 2, starting with
`cppl-vir-archive-2 memory` and a space. Each function includes its ordered
requests before its source range. A request records the capability and
the argument parameter indices. Version 1 omits that vector. A version 2
archive without a request is noncanonical.
Integers are canonical decimal tokens with one trailing ASCII space.
Booleans are 0 or 1. Strings are byte counts followed by exactly two
lowercase hexadecimal digits per byte. Vectors are counts followed by
elements. Optional values start with a presence bit. Variants start with
their zero-based tag. Enum tags use their declared unsigned values.
Refinement indices carry a sign bit and unsigned magnitude. Digest fields
contain 32 byte values in order. The trailer is 64 lowercase hexadecimal
digits of SHA-256 over all preceding bytes, then one LF. Change the
version for any incompatible field layout, tag assignment or meaning.

The archive limit is 16 MiB including the trailer, with at most 1 MiB per
string, 65,536 elements per vector and a shared 64 MiB vector storage
budget. The combined nesting limit is 64 for expressions, types, proof
steps and bound indices. The reader rejects unknown tags, noncanonical
numbers, malformed shapes and trailing data even with a recomputed hash.

## Resource certificates

The [external producer example](examples/resource.cmake) uses CMake and
two program bodies from the resource corpus. It reads version information
from the verifier and binds each certificate to the exact evidence bytes.
The first program returns directly. The second calls an imported function.

~~~sh
bin=build/vir/bin
work=$(mktemp -d)
"$bin/cppl-vir" evidence < tools/cppl-vir/examples/countdown.json > "$work/logical"
cmake "-DVIR=$bin/cppl-vir" "-DEVIDENCE=$work/logical" "-DOUT=$work" -P tools/cppl-vir/examples/resource.cmake
"$bin/cppl-vir" resources --evidence "$work/logical" < "$work/conditional.certificate"
"$bin/cppl-recheck" "$work/logical" --resource "$work/conditional.certificate"
~~~

Submit an existing [certificate](../../compiler/artifact/include/cppl/artifact/certificate.hpp)
with at least one function. Evidence and certificate inputs are each
limited to 64 MiB. Displayed identities and configuration use printable
ASCII. Logical replay and the independent resource checker must both
succeed. A `CHECKED` judgment has no resource assumptions. A `CONDITIONAL`
judgment names each imported or asserted summary, trusted boundary or
relative premise it uses. Reject it if the application requires closure.

This operation covers only the program in the certificate. Binding its
logical evidence identifies the facts available for discharges. It does
not show that the resource program and a separate JSON function describe
the same execution. The examples require no logical discharges. No
certificate grants a permission to a JSON module or verifies native code.

### Transfer ownership contracts across modules

The [ownership example](examples/ownership.cmake) runs as part of the
resource example above. A caller gives another module a pointer with
its provenance, a chunk at generation zero and a release token. It
recovers them on return. Run the following in the same example directory.

~~~sh
"$bin/cppl-vir" resource-exports --evidence "$work/logical" < "$work/keep.cert"
"$bin/cppl-vir" link-resources --unit "$work/caller.cert" "$work/logical" \
    --unit "$work/keep.cert" "$work/logical" < "$work/link.json"
~~~

Copy the exported canonical `(imports ...)` section into the consumer's
certificate. The export envelope has no function bodies and grants no
authority by itself. Counts summarize effects for display. Linking
compares the complete imported summary with the provider's checked
contract after accounting for the difference in origin. This covers
logical and ghost parameters, regions, live places, permissions,
ownership, results and both normal and exceptional outcomes.

Pin the root and every provider by SHA-256 of the certificate bytes.
Each binds its own evidence. Supply one to eight providers within a
combined 16 MiB input budget including evidence. All must use the same
configuration and definition context. Order on the command line does
not affect the result. Unresolved imports, duplicate definitions, cycles,
unreachable providers and changes to effects are rejected. The result
retains each unit's assumptions, including every imported summary.
Linking cannot promote a conditional judgment (MEM-022).

## Implementation boundary and limits

The codec assigns local VIR IDs and uses qualified identifiers as opaque
symbol keys in the existing USR slot. It conveys no C++ spelling, linkage,
AST handle, object layout, place identity or permission through that key.
The compiler still needs those details for its own storage and ABI models.
`vir::check_structure` runs before the existing generator, automation,
kernel, evidence replay, inventory comparison and trust closure. The tool
passes the resolved module and Law map to `obligations::generate_from_vir`.
The native compiler keeps its existing adapter. External producers depend
only on the transport. See [architecture](../../docs/ARCHITECTURE.md)
and [trust](../../docs/TRUST.md). The decoder and reporting layer affect
model correspondence. No artifact authorizes native linkage or erasure.

JSON modules, sidecars and sources are limited to 128 KiB each. Up to eight
packages of 2 MiB each are admitted. The same 2 MiB limit applies to
compiler evidence on input. Identifiers are at most 64 ASCII characters.
Collections have at most 64 entries. The linked module shares budgets of
64 declarations and 2048 expressions. Expression depth is limited to 32,
parameter lists to 16, function preconditions to eight, and executable
branches and calls to eight each per body. The compiler and kernel impose
additional limits. Run untrusted submissions under process time, memory
and filesystem limits, especially when parsing native sources.
