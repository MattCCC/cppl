# M7 from native entries to mathematical acceptance

The universal native refinement is proven for a host that runs the text of
the pinned kernel sources one operation at a time. It has no premise, and
`Print Assumptions` finds it closed under the global context:

```coq
NativeUnrClosed.kernel_refined : NativeUnrScope.m7 NativeUnrHost.source_host
```

What this host takes for granted is listed [below](#what-stays-trusted). In
particular the compiled kernel is not part of the theorem. The closure of M7
is governed by the [roadmap](../../docs/ROADMAP.md#release-criteria),
[kernel §17.1](../../docs/KERNEL.md#171-native-execution-refinement-m7),
[trust §5.5](../../docs/TRUST.md#55-native-kernel-correspondence-m7)
and [status](../../docs/STATUS.md#native-kernel-refinement-m7).
All module names below refer to [formal/rocq](../../formal/rocq).

## The statement

`NativeUnrTarget` fixes the interface of a host before any invariant is chosen,
and `m7 H` is `universal_native_refinement H /\ every_callable H`.

`universal_native_refinement` requires nonempty starts at both public
symbols on `source_octets`, successful observation of every start, and
accessibility under the reverse step relation. Every prefix is defined.
Every nonterminal state has a successor. Every observed exit is terminal.
No missing observation, fuel cutoff, fault or abnormal termination counts
as a rejection. A storage exception needs a failing request in that trace.

The `check` postcondition includes `ends_exactly`, caller image and lifetime
preservation, and the original goal, evidence and revision on publication.
The normal depth is the successor of the actual configured depth. Linear
fuel has an independent threshold. Truth holds in every model of every
context with the same tables. Admitted definitions have a model and exclude
publication of falsity. `Context::define` must satisfy `extends_well`, including
the moved argument, updated subobject and fresh revision. These predicates
come from [NativeObligations.v](audit/NativeObligations.v).
The second conjunct, `every_callable`, also derives exact exits and soundness
for projected callable checks without using admission, construction history,
stack ordering or existence of a model. Its consistency result takes a model.

## The host

The definition of `NativeUnrHost.source_host` mentions neither a depth nor an
outcome of the interpreter whose runs the bottom-up proofs are about.

| Part | Definition |
| --- | --- |
| Program | `load_dispatch` applied to the bytes given to `start`. They are lexed, parsed and resolved, and `check` and `Context::define` are found by name. |
| Starts | `begins`: every platform, store and argument that meets `owed`, with a Context that `made` accounts for. `owed` asks for arguments that are alive, have not been moved from and lie in memory as an image says. `made` is the default Context, or what a call of `define` left behind, whether it returned or threw. |
| Steps | `NativeUnrMachine.step`: one access, creation or end of an object, request for storage, choice of an order, call, turn of a loop, throw or step of unwinding. The first operation without a meaning is a `Fault`. |
| Text | `NativeUnrSource` gives each form of the C++ subset its operations and `NativeUnrLibrary` those of each library operation. A function is entered when it is called. A loop is stepped for as long as it goes on, so one without an end would be an infinite path. |
| Exits | The value returned or the exception, with the store after all cleanup. |

The answers of the allocator and the order of each group of operands belong to
the platform of a start. Every platform has its starts.

Four results say that the starts and steps leave nothing out:

* `NativeUnrAdequacy.reached_calls_begin`: a program that begins with nothing
  and does to its objects what C++ lets it do, calls of the two functions
  included, makes each call within the contract from a start.
  `every_check_begins` and `every_define_begins` find the memory image and the
  logical context for such a call.
* `NativeUnrAdequacy.chosen_on_the_way`: a run in which each order and each
  answer of the allocator is chosen when it is asked for is the run of a start,
  so it is defined and meets the postcondition.
* `NativeUnrMachine.progress` and `NativeUnrChoices.undefined_faults`: only an
  exit has no next step, and undefined behavior is always preceded by a `Fault`.
* `NativeUnrScenarios` computes complete runs from starts: a publication, a
  refusal, an exhausted allocator, and a `define` whose Context a `check` then
  publishes under.

## The proof

| Result | Rests on |
| --- | --- |
| `NativeUnrClosed.kernel_refined` | `m7_from_local_rules` with the two theorems below |
| `NativeUnrClosed.entered_from_callers` | The entry contract. `made_history` reads the ancestry of a Context off how it was made. |
| `NativeUnrClosed.simulated` | The transition simulation. Given its platform the machine is deterministic. The complete run of a call is the invariant and the length of its rest the rank. |
| `NativeUnrCalls.check_ends`, `define_ends` | The complete run of each call, from `NativeUnrRun.call_runs` and the bottom-up proofs `check_replayable`, `type_of_ok`, `describe_kind_holds`, `check_under_holds`, `source_definition_terminates` and `source_definition_refinement` |
| `NativeUnrRun.call_runs` | Where the interpreter ends at some depth, the machine ends in the same way. `NativeUnrRealize` proves it for the library and `NativeUnrProgram` for the text, by induction over the syntax. |
| `NativeUnrContexts.contexts_after` | After `define` every Context in the store is the one written or was there before. |
| `NativeUnrScope.m7_from_local_rules` | `NativeUnrHistory.refinement_from_history` and `NativeUnrScope.all_starts`. `from_ancestry` recovers `define_builds` by induction over the earlier calls. |
| `NativeUnrKernel.refinement_from_steps` | `NativeUnrCompose.compose` with `built_admitted` and `source_definition_refinement` |
| `NativeUnrProgress.run_to_boundary` | Well-founded descent and preservation on every machine edge. `continuation_exists` gives a finite completion after any prefix. `any_fault_blocks` excludes hiding a bad choice. |
| `NativeUnrOutcomes.replay_result`, `NativeUnrScope.any_context` | `checked_in_context`, `admitted_models` where applicable, `kernel_check_at_normal_sound` and `check_certificate_sound` |

`NativeUnrCheck.check_cut` is a second way to reach the boundary of a check, from
three separate component runs (`cut_reaches_boundary`). `component_publication`
exercises it on 8-bit reflexivity.

### Changes to the intermediate rules

The target, `m7` and the two contracts of `NativeUnrHistory` are as first
stated. The boundary between a host and the mathematics now asks less of a host:

* `boundary (Define x)` accepts an execution of the interpreter at any depth and
  with any numbering of the operand orders (`with_choice`, formerly
  `with_depth`). A host cannot know either.
* `boundary (Check c im)` is `check_facts`: the caller's store is back, and the
  result replays or its exception was paid for. The former boundary `check_cut`
  implies it.

## What stays trusted

The [trust inventory](audit/residual_trust.tsv) applies to this theorem as it
does to the registered obligations. For the host this means:

* The meaning of the text is the one `NativeUnrSource`, `NativeUnrLibrary` and
  `NativeUnrMachine` give it (`parser-adequacy`, `semantics-adequacy`). Names,
  static types and the roles of operands are decided by the functions of
  `NativeCxxSemantics`, as in the interpreter.
* An operation of the standard library, `FrameBuffer` or `OrderedTable` is a
  short program over whole objects, not a sequence of accesses to their
  representation (`library-primitives`, `standard-library`, `special-members`,
  `frame-length`, `sorted-merge`).
* The operands of a group from which an object is moved run in source order, and
  parameters are initialized after all arguments (`evaluation-order`). The
  order of every other group is the platform's.
* Compiler, ABI, stack depth, exception storage, single thread and data model
  (`host-compiler`, `limits`, `exception-storage`, `single-thread`,
  `data-model`) lie below the machine.

## Object-code evidence

Run `bash tools/formal/verify_native_unr_arm.sh` from the repository root
on the matching Apple arm64 toolchain. The capture used Apple Clang 21.0.0
(`clang-2100.5.3.3`), C++23, `-O2 -DNDEBUG` and libc++. The script compares
source pins, symbols, offsets, three relocations, 92 code bytes and the
51-byte literal including its terminator. It leaves the object in `tmp/`.
This optional comparison is specific to the relocatable Mach-O layout.

* `NativeUnrLimits` checks the live generation, address bounds and alignment
  for the 32-byte, 8-aligned CoreLimits layout. Its six loads omit padding.
  `NativeUnrArmGuard` decodes the three instructions at 0x21c and proves
  the two successor offsets 0x228 and 0x2b0 from the four depth bytes.
* `NativeUnrArmDiagnostic` reaches the unrelocated allocator call with 56
  bytes. `request_policy` makes the string growth assumptions explicit.
  `diagnostic_failure` proves a modeled refusal and balanced unwind.
* `NativeUnrArmStores` replays the success stores from 0x2b8 to 0x614,
  checks both destination ranges and reuses `NativeKernelDiagnosticText.message_bytes`.
  `NativeUnrArmRejection.diagnostic_return` relates the constructed
  long string, error kind and discriminator to the rejection cut. The
  return object occupies 416 bytes with the discriminator at offset 401.

The partial decoders use the A64 encodings for
[load](https://www.scs.stanford.edu/~zyedidia/arm64/ldr_imm_gen.html),
[compare by addition](https://www.scs.stanford.edu/~zyedidia/arm64/adds_addsub_imm.html),
[branch](https://www.scs.stanford.edu/~zyedidia/arm64/b_cond.html),
[MOVZ](https://www.scs.stanford.edu/~zyedidia/arm64/movz.html),
[BL](https://www.scs.stanford.edu/~zyedidia/arm64/bl.html),
[MOVK](https://www.scs.stanford.edu/~zyedidia/arm64/movk.html)
and [paired stores](https://www.scs.stanford.edu/~zyedidia/arm64/stp_gen.html).
Register setup, object provenance, exclusion of overlap with caller storage,
literal relocation, actual allocator behavior, unwinding, the stack guard
and return remain outside these blocks. The success and refusal traces
are constructed projections. No continuous native execution is inferred, and
the theorem above does not rest on them.

## Audit

The three relations between a host and the model are recorded as discharged in
[relations.tsv](audit/relations.tsv). For a focused check run
`make rocq-module MODULE=AuditUnrClosed COQ_DOCKER=1 JOBS=1` and likewise for
`AuditUnrAdequacy`, `AuditUnrMachine`, `AuditUnr`, `AuditUnrScope`,
`AuditUnrHistory`, `AuditUnrDiagnostic` and `AuditUnrArmStores`. New statements
are reviewed through the ordinary lock process. The full formal, native, replay
and completion gates on a recorded release commit are still required.
