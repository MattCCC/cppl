# Embedding the standalone VIR verifier

## Install and exercise the Linux SDK

Use a C++23 compiler, Ninja and CMake. The SDK test also uses a C compiler,
Rust 2021 and Node with TypeScript stripping. The command line has no Rust
or Node dependency.

~~~sh
cmake --preset vir-standalone
cmake --build --preset vir-standalone
ctest --preset vir-standalone
cmake --install build/vir-standalone --prefix "$PWD/build/vir-dist"
export PATH="$PWD/build/vir-dist/bin:$PATH"
cppl-vir capabilities
~~~

Install paths follow GNUInstallDirs. The prefix contains `cppl-vir`,
`cppl-recheck`, the shared library, `include/cppl_vir.h` and
`share/cppl/vir/{sdk,schema}`. Compile [the C example](c/submit.c)
with the include directory and link against `-lcpplvir`. The [Rust
crate](rust/src/lib.rs) needs the same native library search path. It
holds a reply under an exclusive session borrow. [conformance.sh](conformance.sh)
shows the compiler invocations. Its test sends the same cross-package
obligation through both clients and the CLI, then compares the full results.

## Integrate a frontend

1. Query `capabilities` and compare the kernel, core, verifier, operation
   set and semantics. Preserve the digest you accepted with the release.
2. Resolve and type-check source constructs in the frontend. Reject any
   unsupported operation, conversion, effect or exceptional path. Assign
   source labels and positive coordinates before constructing the model.
3. Build a module in the [module schema](../schema/module.json). Use distinct
   namespaces for incompatible releases. Pin every direct dependency.
4. Submit the full closure. Check success, scope, individual claims,
   assumptions, vacuity and correspondence before using results. A successful
   response may report trusted premises or unverified implementations.
5. For reproducible checking, retain a bundle and a separately authenticated
   expected digest. Keep original input files and source mapping externally.

The [TypeScript SDK](typescript/vir.ts) provides a batched client, exact
domain constructors, indexed and product type builders, compatibility
diagnostics and optional publisher authentication. [libraries.ts](typescript/libraries.ts)
specializes addition at Z and N and reuses the Z proof in a billing contract.
Each specialization requires its own kernel proof. The C, C++, Rust and
TypeScript profiles cover logical declarations in this common subset.
In particular, Rust panic or wrapping behavior and TypeScript Number
arithmetic cannot be represented as exact Z arithmetic by changing a label.
These examples do not translate arbitrary source programs.

Publishers may sign the exact compact package bytes with Ed25519. The
`authenticated` helper accepts a separately pinned public key, module
and digest. It rejects altered bytes and unexpected releases. It neither
establishes source correspondence nor replaces proof replay. Pass the
returned package through the normal verifier. The C API and CLI make
no implicit decision about which publishers to trust.

## Session protocol

`cppl-vir serve` reads one [JSON-RPC request](../schema/request.json)
per LF-terminated line and emits one response in order. The C ABI takes
one request without framing. Sessions have independent caches. Serialize
access within a session. A returned C string belongs to the session until
the next operation or destruction. A null result signals transport failure.
This profile requires a nonempty string ID of at most 128 bytes and a
params object. Notifications and JSON-RPC array batches are unsupported.

~~~sh
printf '%s\n' '{"jsonrpc":"2.0","id":"hello","method":"capabilities","params":{}}' | cppl-vir serve
~~~

| Method | Required params |
| --- | --- |
| `capabilities`, `cache.stats`, `cache.clear` | `{}` |
| `canonical`, `verify`, `pack`, `graph`, `evidence`, `bundle` | `document` and an array of package objects in `imports` |
| `replay` | `bundle` and expected `digest` |
| `prove-goals` | `request` and an array of text `proofs` |
| `resources`, `resource-exports` | text `certificate` and `evidence` |
| `link-resources` | `request` and `units` containing certificate and evidence pairs |
| `verify-unit` | the complete [unit](../schema/unit.json) |

Separate protocol errors from refused verification. The JSON-RPC codes
are -32700 for parsing, -32600 for the envelope, -32601 for an unknown
method and -32602 for rejected parameters. Module diagnostics include
`VIR001` for an interchange refusal and `VIR002` for a compiler diagnostic.
Use `category`, location and message for detail. Never infer proof from a
successful transport call or a cache hit.

One request is limited to 16 MiB including the envelope. CLI file limits
still apply. Use the CLI for larger bundles. Source commands are unavailable
through the service. Run untrusted submissions in a process with resource
limits. The optional per-session search cache holds up to 256 candidates
and 4 MiB of serialized entries. A hit is rechecked in the current kernel
context. Clear removes entries and leaves cumulative hit counters intact.
Run `node bench.ts /path/to/cppl-vir 10` to measure the cost of new sessions,
repeated requests and replay on the same inputs.

## Preserve and replay a context

~~~sh
cppl-vir bundle --import algebra.pack < billing.json > billing.bundle
cppl-vir replay --expect "$EXPECTED_DIGEST" < billing.bundle
cppl-vir unbundle --expect "$EXPECTED_DIGEST" < billing.bundle > recovered.json
~~~

A [v2 bundle](../schema/bundle.json) carries a v1 document, the package
closure, canonical VIR archive, evidence, verifier identity and a digest.
The verifier decodes the complete model, reconstructs the archive and
evidence and compares their bytes. The CLI limit is 64 MiB with at most
16 MiB of evidence. `unbundle` outputs the root v1 module after replay.
Keep its pinned providers. Migrate a v1 submission by running `bundle`
on it and all its providers. For a separate v1 archive, run
`cppl-vir verify-archive --import algebra.pack billing.json < billing.vir`.
A raw archive cannot reconstruct missing provenance or providers. After
a verifier change regenerate incompatible packages from their models,
starting at the leaves, then update pins and verify all consumers.

`verify-unit` takes a bundle, certificate and expected resource configuration.
The certificate must bind the regenerated evidence. Every root function
requires a checked resource body with its qualified name and implementation
identity `sha256:<virDigest>`. The [report](../schema/unit-result.json)
keeps the complete effects, assumptions and logical results separate.
A matching inventory cannot establish that the resource program and scalar
model execute the same operations. Both correspondence fields stay
`UNVERIFIED`. Never promote a conditional resource result (MEM-022).

## Interfaces required for broader claims

- Replaying arbitrary elaborated archives would require the producer to
  export the exact refused definitions, proof refusals, declaration bindings
  and provenance consumed by the compiler's generation inputs.
- A new executable memory frontend needs checked lowering from typed places,
  permissions, storage generations, control-flow edges and exceptional exits
  to both the VIR operations and resource steps. A digest alone cannot
  establish that relation.
- [Structured loops and sum values](../README.md#sum-values) use the
  existing case and control-flow models. TypeScript producers can use
  `StructuredLoop`, `Control`, `Sum`, `make`, `isCase`, `when` and `match`.
  General recursion, labeled jumps, nested sum payloads and native
  payload lifetime transitions remain outside this transport profile.
- Source translation claims require a checked mapping from the frontend's
  typed operations and semantic configuration to each emitted node. General
  native linking requires the driver's validated interface and input
  inventory. Runtime library selection remains an assumption under BIND-007.
