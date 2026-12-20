# cppl-recheck

`cppl-recheck` checks the proofs one compilation of **C++L - C++ with Laws**
produced again, in another process, with the proof kernel alone.

The compiler accepts an obligation only when its kernel accepts the evidence
for it. `cppl --cppl-emit-evidence=<file>` writes that evidence out: the
definitions the kernel admitted, and for every obligation its proposition, the
trusted premises it was proven relative to and the proof term the kernel
accepted, arithmetic certificates included. A proof of one law instance, which
the kernel checks although it has no obligation of its own, is listed as one,
under the id `proof:<name>`. `cppl-recheck <file>` reads it,
rebuilds the definitions through the kernel, and puts every proof to
`kernel::check` again.

```sh
cppl -std=c++20 -c tests/fixtures/trust_closure.cpp -o trust_closure.o --cppl-emit-evidence=trust_closure.evidence
cppl-recheck trust_closure.evidence
```

```text
TRUSTED obligation 1433267528d6f5c8: law proposition 'device_bound' at tests/fixtures/trust_closure.cpp:24:13
...
RELATIVE obligation ca04846424aa9f62: law proposition 'bound_after_identity' at tests/fixtures/trust_closure.cpp:74:5, proven relative to trusted 'sensor_identity', 'device_bound'
...
RELATIVE obligation proof:identity_at_three: proof of a law instance 'identity_at_three' at tests/fixtures/trust_closure.cpp:173:7, proven relative to trusted 'sensor_identity'
cppl-recheck: 6 proven assumption-free, 18 proven relative to trusted premises, 4 trusted, 0 rejected of 28 obligations, by cppl-kernel-0.17.0 (cppl-core-0.17.0)
```

It exits 0 only when the kernel accepts every proof; 1 when the file is not
evidence it reads, was written for another kernel or core, or holds a proof
or definition the kernel refuses; and 2 when it is used wrongly or the file
cannot be read.

---

## What it trusts

The kernel, and nothing else of the compiler. It links the kernel and the
evidence format (`compiler/artifact`), and not the front end, the Clang bridge,
elaboration, obligations or automation that produced the evidence;
`tests/architecture/recheck_boundary.sh` holds it to that.

The file is untrusted input. The reader refuses anything that is not, byte for
byte, a document this format version writes, within its bounds on size,
nesting, strings and counts. Reading only ever refuses: whether an obligation
is PROVEN is the kernel's answer. The proposition put to the kernel is built by
the rechecker from the obligation's goal and its listed premises, so a premise
cannot be hidden, and an explicit assumption is reported TRUSTED, never
PROVEN. A proof resting on premises is reported RELATIVE with their names,
never PROVEN, and counted apart: the file may list any premise, even the
obligation's own goal, so such a proof holds only where its premises do. A
premise with no name is refused, since the verdict could not name it.

What it establishes is that every obligation the file lists is proven, or
proven relative to the premises it names, by this kernel, from the
definitions the file lists. It does not establish that
those are the obligations and definitions of a given program: that the file
was written by a compile of that source is what the compile, and the trust
report beside it, say (`docs/TRUST.md`, "Independent rechecking").

---

## The format

`compiler/artifact/include/cppl/artifact/evidence.hpp` describes it: a
canonical S-expression, versioned (`cppl-evidence 1` for ordinary documents,
`cppl-evidence 2` for documents containing typed Laws), with one definition or
obligation per line, so a given compile writes the same bytes every time.

A typed entry binds an ordered telescope, hypotheses and conclusion to a
structural proof. An application records its earlier theorem and slot map.
The rechecker verifies the substitution and reconstructs the required
proposition before checking the proof. [RFC 0050](../../docs/rfcs/0050-typed-law-replay.md)
describes the correspondence boundary.
