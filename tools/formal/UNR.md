# M7 from native entries to mathematical acceptance

**Open.** [Roadmap](../../docs/ROADMAP.md#release-criteria),
[kernel §17.1](../../docs/KERNEL.md#171-native-execution-refinement-m7),
[trust §5.5](../../docs/TRUST.md#55-native-kernel-correspondence-m7)
and [status](../../docs/STATUS.md#native-kernel-refinement-m7) govern closure.
All module names below refer to [formal/rocq](../../formal/rocq).

## Result to establish

The goal is `NativeUnrScope.m7 H` for the actual host semantics of the
pinned sources across the admitted environments. There is no such concrete
`H` in the development yet. The proved rule is

```coq
NativeUnrScope.m7_from_local_rules :
  forall H, native_entry_contract H -> native_transition_simulation H -> m7 H
```

`NativeUnrTarget` fixes the interface before any invariant is chosen.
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

## Dependency graph

| Result | Immediate work and reused proofs |
| --- | --- |
| `NativeUnrScope.m7_from_local_rules` | `NativeUnrHistory.refinement_from_history` and `NativeUnrScope.all_starts` |
| `NativeUnrHistory.images_and_steps` | Open entry decoding and local transition rules. `from_ancestry` recovers `define_builds` by induction over prior observed calls, including a failed call that leaves its context unchanged. `observed_revision` reuses `new_revision_is_new` given `tokens_below`. |
| `NativeUnrKernel.refinement_from_steps` | `NativeUnrCompose.compose` with `built_admitted`, `source_definition_refinement`, `type_of_ok`, `describe_kind_holds` and `check_under_holds`. The combined host premise remains conditional. |
| `NativeUnrProgress.run_to_boundary` | Well-founded descent and preservation on **every** machine edge. `continuation_exists` gives a finite completion after any prefix. `any_fault_blocks` excludes hiding a bad choice. |
| `NativeUnrCompose.boundary_sound` | For define, recover one captured execution at an independent translation depth. For check use `NativeUnrCheck.check_cut_sound`. The host owes these cuts. |
| `NativeUnrCheck.check_effects` | `NativeUnrEntry` binds and retires references and temporaries using the argument start state from `NativeCxxOrderBridge`. `NativeUnrGates.calls_replay` combines separate validation, evidence and Acceptance constructor executions and derives the intermediate stores. `NativeUnrCleanup` derives restoration from balanced effects for refusals and unwinds. |
| `NativeUnrOutcomes.replay_result` and `NativeUnrScope.any_context` | `checked_in_context`, `admitted_models` where applicable, `kernel_check_at_normal_sound` and `check_certificate_sound`. The larger callable domain uses the same effects proof. |

`NativeUnrKernel.component_publication` exercises the accepting cut on
8-bit reflexivity using a concrete limits block, instruction guard and three
captured calls. The probe for unequal operands and the zero-depth probe
fail to produce an accepting cut. Neither failure proves native rejection.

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
are constructed projections. No continuous native execution is inferred.

## Blocker and audit

The [trust inventory](audit/residual_trust.tsv) still applies, including
the Rocq kernel, text transport, parser and semantics adequacy, primitive and
standard library contracts, compiler, data model, single thread, stack and
exception storage, plus OS and hardware. No additional axiom discharges the
following work.

The concrete gap begins before checker soundness. For example,
[`NativeKernelProgram.kernel_function`](../../formal/rocq/NativeKernelProgram.v#L42)
excludes heap-level container classes from ordinary function dispatch.
An execution of the interpreter's primitive does not provide a host
sequence of pointer accesses, reallocations or destructor calls to
which `NativeUnrProgress.preserve` could be applied.

1. Supply independent host configurations, starts for **all** admitted
   callers and platforms, transitions and observations of actual objects
   and faults. Prove coverage and fidelity. A host whose starts omit calls
   or whose decoder supplies invented values could satisfy this interface.
   The nonemptiness check alone cannot establish adequacy.
2. Derive the entry images and Context provenance from physical allocations,
   tokens, overlapping subobjects, moves and copies. Relate the clocks and
   the lifetime of every referenced object to the host store.
3. Give local invariants and descent for all reachable operations and orders.
   Derive each access, construction, destruction, container mutation,
   integer and floating operation, certificate step, call, throw and
   cleanup from host semantics, including the first undefined operation.
   Action tags alone prove none of those facts. Connect the actual
   arguments, outcomes and resource schedules to the cuts above.

New container, layout and order proofs can supply these facts through the
new modules without changing interpreter interfaces. The shared integration
file is [relations.tsv](audit/relations.tsv). Its open host simulation is split
into the open entry contract and transition simulation. The discharged
definition relation covers only the captured program. Review new statements
through the ordinary lock process. For focused checks run
`make rocq-module MODULE=AuditUnr COQ_DOCKER=1 JOBS=1` and likewise for
`AuditUnrScope`, `AuditUnrHistory`, `AuditUnrDiagnostic` and `AuditUnrArmStores`.
At `9abef0d6`, the five focused modules issued 53 assumption queries, all
closed under the global context with Rocq 9.3.0. The focused premise audit
identified the three open records above. A closed conditional proof still
requires proofs of its hypotheses.
The full formal, native, replay and completion gates on a recorded release
commit are still required.
