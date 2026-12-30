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
and `m7 H` is `universal_native_refinement H /\ every_callable H /\ every_gap H`.
A start shows one of four calls. In `Check` and `Define` the goal, the evidence
and the Definition are whole. In `CheckGap` and `DefineGap` one of them has a gap:
an empty Box, or a variant that an exception left without a value. Together they
are all objects of the declared types.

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
A call with a gap publishes nothing: `check` answers with a Rejection
(`refuses_gap`) and `define` with a `CoreError` (`refuses_definition`), or either
raises the exception of a request for storage that failed. The Context is as it
was, and so is every other object of the caller but a Definition that was moved
from.
The second conjunct, `every_callable`, also derives exact exits and soundness
for projected callable checks without using admission, construction history,
stack ordering or existence of a model. Its consistency result takes a model.
The third, `every_gap`, does the same for a `check` with a gap.

## The host

The definition of `NativeUnrHost.source_host` mentions neither a depth nor an
outcome of the interpreter whose runs the bottom-up proofs are about.

| Part | Definition |
| --- | --- |
| Program | `load_dispatch` applied to the bytes given to `start`. They are lexed, parsed and resolved, and `check` and `Context::define` are found by name. |
| Starts | `begins`: every platform, store and argument that meets `owed`, with a Context that `made` accounts for. `owed` asks for arguments that are alive, are objects of the declared types and lie in memory as an image says. Whether an object is whole decides only which of the four calls the start is of. `made` is the default Context, or what a call of `define` left behind, whether it returned or threw and whether or not its Definition had a gap. |
| Steps | `NativeUnrMachine.step`: one access, creation or end of an object, request for storage, choice of an order, call, turn of a loop, throw or step of unwinding. The first operation without a meaning is a `Fault`. A step takes a number, the pick, and only the arrangement of a group with a moved operand reads it. |
| Text | `NativeUnrSource` gives each form of the C++ subset its operations and `NativeUnrLibrary` those of each library operation. A function is entered when it is called. Where the text makes an object of a marked class (`NativeUnrMarks.marked_classes`, today `FrameBuffer`), lets it end or calls a member of it, the machine calls the member by its number, and that number enters the operation of `NativeUnrLibrary` on the object ([the marks](#where-the-text-meets-a-class-a-host-runs)). The members of the kernel's `OrderedTable` and of its iterator are called by their numbers too. A loop is stepped for as long as it goes on, so one without an end would be an infinite path. |
| Exits | The value returned or the exception, with the store after all cleanup. |

The answers of the allocator and the order of each group of operands without
a moved operand belong to the platform of a start. A group with a moved
operand is taken in the order its step picks where at most one of its operands
takes a step, which holds of every such group of the kernel
([the groups](#the-groups-with-a-moved-operand)), and a start fixes the picks
of all its steps as a sequence. Every platform has its starts with every
sequence.

Six results say that the starts and steps leave nothing out:

* `NativeUnrClosed.every_object_enters`: whatever objects of the declared types a
  caller hands over, whole or not, passed in any of the ways there are, some
  start has exactly these arguments on this store and platform, with every
  sequence of picks. What a caller owes besides is that the store and the
  arguments lie in memory, that the Context is one that was made, and that the
  Definition is not moved out of the Context it goes into. An object that was
  moved from is one of these objects: the defaulted moves leave a null Box and an
  empty vector or string. `VMoved` is only the model's word for a place that has
  no value here, and a caller inside the semantics that passes one has no run.
  `NativeUnrAdequacy.every_object_begins` says the same of the Contexts a program
  gets hold of.
* `NativeUnrAdequacy.reached_calls_begin`: a program that begins with nothing
  and does to its objects what C++ lets it do, calls of the two functions
  included, makes each call within the contract from a start.
  `every_check_begins` and `every_define_begins` find the memory image and the
  logical context for such a call.
* `NativeUnrAdequacy.chosen_on_the_way`: a run in which each order, each pick
  and each answer of the allocator is chosen when it is asked for is the run of
  a start, so it is defined and meets the postcondition.
* `NativeUnrOrder.orders_are_picks` and `NativeUnrAdequacy.every_order_taken`:
  every order of a group that is arranged is the order of some pick, and where
  the run of a start comes to such a group, a start with the same picks up to
  there takes it in that order. By `ends_alike` the runs of a call end in the
  same way whatever is picked.
* `NativeUnrMachine.progress` and `NativeUnrChoices.undefined_faults`: only an
  exit has no next step, and undefined behavior is always preceded by a `Fault`.
* `NativeUnrScenarios` computes complete runs from starts: a publication, a
  refusal, an exhausted allocator, a `define` whose Context a `check` then
  publishes under, and a `check` whose run arranges a group (`pick_occurs`). It
  computes a `check` of a goal and one with an evidence that has an empty Box
  (`gap_in_goal_refused`, `gap_in_evidence_refused`), and a history in which
  `define` refuses a Definition whose body has no kind and then appends a whole
  one to the same Context (`refused_then_defined`).

## The proof

| Result | Rests on |
| --- | --- |
| `NativeUnrClosed.kernel_refined` | `m7_from_local_rules` with the two theorems below |
| `NativeUnrClosed.entered_from_callers` | The entry contract. `made_history` reads the ancestry of a Context off how it was made. |
| `NativeUnrClosed.simulated` | The transition simulation. Given its platform and the picks of its start the machine is deterministic (`moves_once`). The complete run of a start is the invariant and the length of its rest the rank. |
| `NativeUnrCalls.check_ends`, `define_ends` | Every run of each call ends as the boundary asks, whatever is picked (`NativeUnrMachine.leads`), from `NativeUnrRun.call_runs` and the bottom-up proofs `check_replayable`, `type_of_ok`, `describe_kind_holds`, `check_under_holds`, `source_definition_terminates` and `source_definition_refinement` |
| `NativeUnrRun.call_runs` | Where the interpreter ends at some depth, every run of the machine ends in the same way. `NativeUnrRealize` proves it for the library, `NativeUnrOrder` for a group that is arranged and `NativeUnrProgram` for the text, by induction over the syntax. |
| `NativeUnrCalls.check_gap_ends`, `define_gap_ends` | The same for the calls with a gap, from `NativeKernelOpenRefusal.gap_refused` and `NativeKernelOpenDefinitionRefusal.definition_gap_refused`. The guard of the kernel (RFC 0069) visits every node of what it was given before anything else reads one. |
| `NativeUnrContexts.contexts_after`, `contexts_after_gap` | After `define` every Context in the store is the one written or was there before. After a call with a gap each was there before, in the same place. |
| `NativeUnrScope.m7_from_local_rules` | `NativeUnrHistory.refinement_from_history`, `NativeUnrScope.all_starts` and `all_gaps`. `from_ancestry` recovers `define_builds` by induction over the earlier calls. |
| `NativeUnrKernel.refinement_from_steps` | `NativeUnrCompose.compose` with `built_admitted` and `source_definition_refinement` |
| `NativeUnrProgress.run_to_boundary` | Well-founded descent and preservation on every machine edge. `continuation_exists` gives a finite completion after any prefix. `any_fault_blocks` excludes hiding a bad choice. |
| `NativeUnrOutcomes.replay_result`, `NativeUnrScope.any_context` | `checked_in_context`, `admitted_models` where applicable, `kernel_check_at_normal_sound` and `check_certificate_sound` |

`NativeUnrCheck.check_cut` is a second way to reach the boundary of a check, from
the run of the guard's block and three separate component runs
(`cut_reaches_boundary`). `component_publication` exercises it on 8-bit
reflexivity.

### Changes to the intermediate rules

The target asks more than it first did: with the guard of RFC 0069 in the
kernel's text it has the two calls with a gap, and `m7` its third part. What it
said of whole objects, and the two contracts of `NativeUnrHistory`, are as first
stated. The boundary between a host and the mathematics now asks less of a host:

* `boundary (Define x)` accepts an execution of the interpreter at any depth and
  with any numbering of the operand orders (`with_choice`, formerly
  `with_depth`). A host cannot know either.
* `boundary (Check c im)` is `check_facts`: the caller's store is back, and the
  result replays or its exception was paid for. The former boundary `check_cut`
  implies it. `boundary (CheckGap c im)` is `gap_facts`: the caller's store is
  back, and the result is a Rejection or its exception was paid for.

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
* Parameters are initialized after all arguments (`evaluation-order`). The
  arguments themselves are evaluated in every order: that of a group without a
  moved operand is the platform's, and a group with one runs in the order its
  step picks, because at most one of its operands takes a step. The machine
  would run a group with two such operands in source order. The kernel has
  none.
* Compiler, ABI, stack depth, exception storage, single thread and data model
  (`host-compiler`, `limits`, `exception-storage`, `single-thread`,
  `data-model`) lie below the machine.

## Open obligations

`kernel_refined` is a theorem about `source_host`. The rows of the trust
inventory that are about the kernel's own text or about the machine can be
closed by proofs. They are listed here with what closes each, and M7 is not
closed while one of them is open. The other rows (`rocq-kernel`,
`rocq-printer`, `text-transport`, `parser-adequacy`, `semantics-adequacy`,
`standard-library`, `reference`, `sanitizers`, `host-compiler`,
`single-thread`, `data-model`, `exception-storage`) are about the toolchain and
remain assumptions. One of them, `standard-library`, assumes more than the
standard says for the one `std::map` of the kernel; the table has that part.

| Row | What closes it | State |
| --- | --- | --- |
| `evaluation-order` | A step of the machine that initializes each by-value parameter with its own argument, as one unit, and takes the units of a call in every order C++ permits, and `kernel_refined` for that machine | the order of the argument expressions is closed: at most one operand takes a step in each group of the kernel with a moved operand (`NativeUnrOrderSurvey.counted`, `as_written`), `source_host` takes such a group in the order its step picks (`NativeUnrOrder.realizes_any_order`, `orders_are_picks`), and `kernel_refined` is proved for it ([below](#the-groups-with-a-moved-operand)). |
| `library-primitives`, FrameBuffer | A host that runs `frame_buffer.hpp` from its text on the header and the blocks of each buffer ([design](#the-host-of-a-containers-text)), the premises of `NativeUnrAnswering` for it, among them that the kernel's client text does to a buffer only what its class offers ([below](#the-theorem-for-a-host-that-answers-itself)), and so `m7` for that host | the lemma is proved, and its premise about A for the machine of `source_host` (`NativeUnrPlatforms`); `m7` is proved for the host of every machine that meets the premises (`NativeUnrAnswering.answering_refined`, `every_start_labelled`); the member functions run from their text, each with a contract and with its agreement with the library operation ([what is proved](#what-is-proved-of-framebuffer)); the text of `source_host` calls each member by its number ([the marks](#where-the-text-meets-a-class-a-host-runs)); the `join` that hands these calls to the machine of `NativeUnrBufferHost` is not written, and none of the premises is proved of that machine |
| `library-primitives`, OrderedTable | The host that runs `ordered_table.hpp` from its text by the same lemma, over the map `source_host` has now: it issues the comparisons the platform names, hands the comparison the keys where they are, and takes the key and the mapped value only into a new row ([below](#why-the-table-needs-another-library-map)) | `source_host` searches as the platform names and `kernel_refined` is proved for it; the member functions run from their text on a machine of their own, each with a contract, and every call the kernel makes of a table is proved to agree with the library's operation ([what is proved](#what-is-proved-of-orderedtable)). Open: no host runs that machine yet |
| `standard-library`, the map of `Work` | `source_host` searches the one `std::map` of the kernel (`arithmetic.cpp`) as the platform names, and asks for the storage of a new row after the search and before it takes the key and the mapped value, as libstdc++ does in `try_emplace`, the one operation with which the kernel adds a row. What is assumed of libstdc++ is what the standard says of the comparisons, and that `try_emplace` asks for storage after its search | closed for the kernel's text: the search and the order of `try_emplace` are in `source_host`, and `kernel_refined` is proved for it. The one call that was written `emplace` is `try_emplace` now ([why nothing else changed](#why-the-table-needs-another-library-map)) |
| `special-members` | Box members and implicit moves of Acceptance and Context | Closed for the represented Context and Acceptance operations, including named returns and publication across calls (`NativeUnrReturnMoves.source_returns`, `NativeUnrRepeatedPublication.matching_history_reads`). Box, container default construction and callers outside these semantics remain open. |
| `frame-length` | The premise `NativeCxxAddressSpace.addressable` (no block of 2^62 bytes or more is granted) in the statement for the host of FrameBuffer, with the bound on a count as its consequence, and the premise recorded in `docs/TRUST.md` in place of this row. The owner chose it over the two changes `NativeKernelFramesEndpoint` describes | the premise and what follows from it for an append are proved ([below](#the-host-of-a-containers-text)); no host takes it yet. The count of the one `reserve` is open: it needs a second premise, `NativeCxxMembers.nested` (a class is no smaller than a member), which is stated and proved to be needed, and no theorem uses it yet |
| `sorted-merge` | A step of the machine at which a merge of ranges that are not sorted is undefined, as it is in the interpreter, and `kernel_refined` for that machine | closed for the registered statements: the interpreter's `merge` tests every pair of each range, an element with itself included, by the comparison it is given, and a merge whose range fails neither returns nor throws (`NativeCxxSortedMerge.sorted_range_all_pairs`, `merge_requires`). `unsorted_undefined`, `distant_pair_undefined` and `reflexive_pair_undefined` are merges it refuses; on ranges that pass it is the merge it was (`merge_sorted`), and the test changes neither the store nor a counter (`sorted_range_leaves`). A comparison that finds no storage leaves its pair unexamined (`refused_comparison_unexamined`). `NativeKernelProduct.product_spec` takes the sorted factors of both polynomials as premises, and `NativeKernelReading.read_spec` gives them from `NativeKernelSortedFactors.read_sorted_keys`. The merge of `source_host` (`NativeUnrLibrary.merge`) makes no test: `NativeUnrRealize.merge_pairs_tested` says that in a run which ends in the interpreter the comparison says no, or finds no storage, at every pair |
| `empty-box` | RFC 0069 in `kernel/`, and starts for the calls on objects with a gap, so that `m7` speaks of every object of the declared types | closed. The kernel's text visits every node before it reads one, and `kernel_refined` covers `CheckGap` and `DefineGap` (`NativeUnrScope.every_gap`, `NativeUnrCalls.check_gap_ends`, `define_gap_ends`). `NativeUnrClosed.every_object_enters`: whatever objects a caller hands over, whole or not, some start has exactly these. An object that was moved from is one of them, because the defaulted moves leave a null Box and an empty vector or string; `VMoved` is only the model's word for a place that has no value here, and a caller inside the semantics that passes one has no run. What the moves leave is the row `special-members`. The row stays in the trust inventory for a caller the semantics does not run |
| `context-place` | A place of a Context reached through an element, an optional or an owning pointer that stays valid when its definitions grow, and `define_refines` for such places | closed at the checked entry (`NativeUnrInPlace.define_refines`, `versioned_commit`, `NativeUnrInPlaceHost.versioned_source`). The bare evaluator still faults if a caller bypasses the entry at a versioned place (`NativeUnrContextBoundary.raw_growth_ends_receiver`). |
| `revision-tokens` | That the store a function is on in the middle of its run, where a caller that is itself a program calls `define`, is one of those `NativeKernelReachedTokens.reached` names: a theorem over the evaluator beside `NativeCxxProgramTokens.run_function_keeps` that changes no definition | closed. `NativeKernelCallPoints.caller_calls_reached`: each call in the run of a caller whose tables carry no token, of one of its own functions or of one outside, at any depth and whatever the run does afterwards, is on a reached store, with arguments that carry only tokens below the counter. `middle_reached` says it of a call of `define`; `middle_extendable` and `middle_revision_is_new` say of that call what is said of one between two runs. A run makes a call where what it ends in depends on the answer (`NativeCxxCallPoints.makes_call`), so a call that ends the run counts. `reached` has no new step: its stores are exactly those whose tokens are below the counter and whose objects lie in the order of their age (`reached_iff`). `NativeKernelCallPointWitnesses` runs a caller, read from C++ text, that calls `define` between two copies of its Context. The row stays in the trust inventory for a caller the semantics does not run |
| `limits` | That the stack a run needs is a stated demand on the platform, and that a platform which does not meet it changes no answer. The limits alone do not bound the nesting (`NativeUnrNestingReached.limit_is_no_depth`), and a bound by the limits and the arguments together says little ([below](#how-deep-the-calls-of-a-run-nest)) | closed. The demand is room for `D * S lambdas + turns` calls that wait, for any depth `D` at which the interpreter ends the call: every start has such a `D`, and the refinement holds of that start on a platform with that room (`NativeUnrStopped.enough_room`). Where the platform stops the thread, at a call or within a copy, an end or a comparison (each is one step here, and compiled it recurses as deep as the object is nested), the run ends, no operation before the stop is undefined, and at an exit that is reached holds what `kernel_refined` says of it (`any_stop`, `any_stop_callable`). The row stays in the trust inventory for one sentence: a used-up stack stops the thread |

### The groups that stay as written

An operand rests if it takes no step: a literal, `this`, the name of an
object, a member that is no reference, such a name given to `std::move` or
`std::forward`, or a braced value of one value. `NativeUnrSource.resting`
decides it from the names in scope, and what such an operand hands on no store
decides (`NativeUnrOrder.rests_settled`). `NativeUnrLibrary.operands` arranges
a group with a moved operand in which at most one operand does not rest: the
step takes the order from its pick, every permutation is the order of some
pick (`picks_are_orders`, `orders_are_picks`), and in each of them the machine
ends as the interpreter ends in source order (`realizes_any_order`).

`NativeUnrOrderSurvey` counts the groups of the kernel by the form of their
operands, with a name taken for an object. The 457 functions that run from
their text have 81 groups with a moved operand. In 65 of them at most one
operand does not rest (`counted`). The 16 others run as written
(`as_written`):

| Functions | Group | Times |
| --- | --- | --- |
| `Reader::read`, `normalize_primitive` | `sum(std::move(*lhs), *rhs, ...)` | 3 |
| `normalize_primitive` | `less(type, std::move(operands[i]), std::move(operands[j]))` | 4 |
| `f1`, `f2` | `Term::float_primitive(op, Type::floating(f), {std::move(a), ...})` | 2 |
| `all2`, `all3`, `induction_step` | `Proposition::for_all(Type{t}, ...)` over a call with a moved argument | 3 |
| `strip_natural_guard` | `Proposition::for_all(all->binder, std::move(*rest))`, `Proposition::implication(*implication->premise, std::move(*rest))` | 2 |
| `shift`, `instantiate` | `Term::primitive(primitive->op, primitive->type, std::move(arguments))` | 2 |

`realizes_any_order` is false of such a group as it stands. The interpreter has
an outcome for the source order alone, and that does not fix the outcome of
another order where two operands take steps: the first may throw in a store in
which the second, taken first, has no meaning. Two changes would close these
groups:

* The interpreter takes the order of such a group from the platform, as
  `NativeCxxOperands.among` does where nothing is moved from. The bottom-up
  proofs then have to hold in every order of the sixteen groups, and the
  machine asks the platform as it does for the other groups.
* The text names all operands but one before the call. That is a change in
  `kernel/`.

Parameters are still initialized after all arguments. `NativeCxxUnits` has the
rule for arguments as units, and no host runs them so.

### How deep the calls of a run nest

The nesting of a configuration is the number of calls that wait for their end,
the `Caller` frames of its stack (`NativeUnrNesting.nesting`). One step raises
it by one at most, and only a call does (`step_nesting`, `step_raises`).

| Result | What it says |
| --- | --- |
| `NativeUnrRunWithin.kernel_realized_within`, `call_nests` | For every platform, every function below the heap level, all arguments and every store: a call that `kernel_at` ends at depth `D` nests at most `D * S lambdas + turns` calls, whatever is picked |
| `NativeUnrHostWithin.start_nests` | For every start of `source_host`, of `check` and of `Context::define`: the interpreter ends its call at some depth, and at whatever depth `D` it does, every situation on every path from the start nests at most `D * S lambdas + turns` calls. It has no premise but the start |
| `NativeUnrHostWithin.call_bounded` | One number bounds a call for all sequences of picks |

Both counts are computed from the text, and no statement writes them down.
`lambdas` [3] is the largest count of a function: the lambdas and the members of
a marked class that may be open at once in one run of its body
(`NativeUnrTextWithin.function_calls`). A lambda counts one more than its body,
and one that has a name counts where that name is called, so two lambdas that do
not call each other take turns. `D` does not count those calls. `turns`
[66] belongs to `valid` of `is_supported(const Type&)`, the one lambda of the
kernel that is given to itself. A turn of it uses up the interpreter's loop
depth and not `D`; the literal in its guard bounds the turns
(`NativeUnrValid.valid_turns`). They are added once and not for each level of
`D`: the list of the functions with such a lambda is computed and has one entry
(`one_turning`; a second one makes the proof fail), and the run of that function
is its run on a kernel without it (`valid_turns`), so what it calls is bounded
without `turns` (`without_within`).

Neither part can be left out, and `D` cannot be read as `max_term_depth`
(`NativeUnrNestingReached`, computed runs; `D` is the least at which the
interpreter ends the call):

| Call | `D` | nests | bound |
| --- | --- | --- | --- |
| `is_supported` on a type nested 66 deep (`turns_reached`) | 2 | 67 | 74 |
| `check` on `1 + 2 = 3` by reflexivity (`ordinary_nests`) | 10 | 13 | 106 |
| `check`, a projection from such a type five levels down in a term (`both_parts_needed`) | 13 | 82 | 118 |
| `check` with `max_term_depth` 3, evidence that states a premise with a term nested 30 deep (`limit_is_no_depth`) | 66 | 97 | 330, and 78 with 3 for `D` |

No run is known that reaches the factor `S lambdas` [4], and none is shown to be
impossible. Where a term is typed each level of `D` nests two calls, a function
and the lambda it gives to `std::visit`.

So the stack is a demand on the platform, stated in calls. What it comes to
where the platform meets the demand, and where it does not, is
`NativeUnrStopped`. `stopping allows` is `source_host` where the platform takes
a step only if `allows`, any relation at all, holds of it; `with_room room`
allows the steps after which at most `room` calls wait.

| Result | What it says |
| --- | --- |
| `NativeUnrStopped.enough_room` | For every start of `check` and of `Context::define` there is a depth at which the interpreter ends the call. For every such `D` and every platform with room for `D * S lambdas + turns` calls or more, the refinement holds of that start as it does on `source_host`: no run is stopped, and each comes to its exit |
| `NativeUnrStopped.any_room` | With less room, a run that stands still without an exit stopped at a call for which there was no room |
| `NativeUnrStopped.any_stop`, `any_stop_callable`, `any_stop_gap` | The platform may stop the thread at any step, in the middle of a copy too: a run ends, no operation of it is undefined, and at an exit that it reaches holds what `kernel_refined` says of that exit. A call whose goal or evidence has a gap still refuses where it answers |

A stack that is too small takes an answer away and makes none wrong. What is
left to the platform is that a used-up stack stops the thread, by the guard page
behind it and by the probes of functions with a large frame, which the build
asks for where the compiler has them (`cmake/Hardening.cmake`).

`D` is not bounded by the arguments and the limits. That needs the call graph of
the text, for each of the 21 groups of functions that call themselves what
descends with each call, and the heights of the goals and normal forms that rules
derive. A normal form can be many times as high as its term, so at the declared
limits such a bound is estimated at more than a million calls. It would not say
what a given call needs, and it would leave the size of a frame and the recursion
inside a copy, an end or a comparison to the platform as before.

### One platform for a host that answers itself

`source_host` leaves to the platform what a library sequence finds when it
grows: its spare capacity, the capacity it asks for and each answer of the
allocator. A host that runs the container's text has all three as facts of its
state. What it answers at one time depends on the run up to then, so no
platform is given with it. `NativeUnrAdaptive.adaptive` supplies the platform,
for any two machines:

* A has a platform and reads it only at the time of its configuration. A step
  that depends on the answer moves the time on.
* P has a step function and no platform. Each of its steps shows in A as no
  step, and then P gets smaller in a well-founded order, or as a run of one or
  more steps of A under answers that P reads off its own configuration. One
  step of P may so stand for a whole operation of A, the step with which P
  leaves a member function it ran from its text for instance.
* If A ends on every platform and reaches nothing bad on any, then there is one
  platform on which every step of P is no step or that run of A. P ends too.

The machine of `source_host` is such an A. `NativeUnrPlatforms` splits a
platform into its ABI and library limits and what it says at each count of the
clock (`reply`, `replying`), and every platform is that split
(`replying_same`). A step reads the platform at the count of its store and
nowhere else (`step_now`). Only a request for storage and a question about an
order read it, and both move the count on (`pace_local`, the lemma's premise
about A). The picks come from a sequence of which only a step that arranges
takes one, so two hosts that arrange at the same commands use the same picks
however many other steps each takes. Where every run of a call ends, the
machine with its picks ends on that platform and reaches nothing bad
(`paces_end`, `paces_safe`).

What a caller owes names its platform only through the ABI, so a call that
may be made on one platform may be made on every platform with that ABI,
whatever it says at any count (`NativeUnrEveryPlatform.supplied_every`,
`extendable_every`). Every run of `check` and of `Context::define` ends there
as the boundary asks (`check_every`, `define_every`), which gives the lemma's
premises `ends` and `safe` for both calls and every sequence of picks
(`call_paces`).

`adaptive_shadow` puts the events of the two runs side by side. A may be
stricter than P: where the run of A would end badly, nothing is asked of P's
step, and since A reaches nothing bad P never stands there.
`Example.premises_met` is an instance in which the platform has to follow what P
says.

How P is seen is a relation, `seen_as`, and one configuration of P may be seen
as several of A. A function would not do: a configuration holds the rest of the
run as a function of Rocq, and two machines whose values differ have no function
between such configurations. A host that runs a container from its text differs
in this way, since a reference to an element is a place in a block there and a
place in the owner's object in `source_host`. A relation between such rests
would say that the same text does the same to related values, which is a
statement about all of `NativeUnrSource`. The host of a container's text is
designed so that this statement is not needed
([below](#the-host-of-a-containers-text)).

The time A is at and the answers are functions of P's configuration alone.
Where they need more than the machine holds, such as the answers an operation
was given so far, P is taken with that record added to its configurations.

A platform for each beginning of P's run is easy to write down and proves
nothing, because the platforms differ and so do the runs of A on them. The
answer at a time is known only once P has left that time, and P leaves it
because A ends on a platform that already has every earlier answer. The proof
therefore goes time by time and defines the platform afterwards, by a search for
the step at which P leaves a time. It uses no axiom.

### The theorem for a host that answers itself

`NativeUnrAnswering` proves `m7` for the host of a machine P, as a section
over P and the premises below. It names no container.

`m7` speaks of the platform of the invocation that a start shows. An exception
has to be one that this platform gives at a request of the run, and
`Context::define` has to end as the model ends on it. For P that platform is
the one `adaptive` finds, and it is known when the run is over. A start of the
host therefore carries it as a label. `Calling i sigma pi` is the call `i`
with the picks `sigma`, and what it shows is the call on the platform that has
the ABI of `i` and says `pi` (`NativeUnrEveryPlatform.answered`). No
transition reads the label. A start exists for the labels that match the run
(`matching`): P ends, and the run of A under `pi` goes beside all of it.

No call is left out by that. A call that owes what a caller of `source_host`
owes, on a Context that any runs of P made, has a label for every sequence of
picks (`every_start_labelled`). `every_call_refined` is the theorem read
without labels: every such call is the call on one platform with the caller's
ABI, and there it is represented and completes. The machine of `source_host`,
answering itself what its platform says, meets every premise
(`Plainly.plain_refined`), so the premises can be met.

| Premise | What it asks of P |
| --- | --- |
| `simulated`, `timed`, `below_ends`, `first` | the premises of the lemma, with A the machine of the call |
| `kept` | A reaches no configuration in `strays`. P may be stricter than A where client code does to a container what its class does not offer: a write to its cell or into an element, a library operation the class lacks. The steps of P say nothing there, and `source_host` lets all of it through. That the kernel's text does none of it is a fact about that text, to be proved by an induction over it. The machine names the operation and the class of its object for that: each is a call of a member of the class ([the marks](#where-the-text-meets-a-class-a-host-runs)) |
| `fit` | what a platform must meet for P to be seen as A. It is a premise of every start and of nothing else, so it is in the statement. For FrameBuffer it is the question of row `frame-length` |
| `exit_last`, `stops_exit`, `exits_seen` | an outcome P shows is the one A stopped with, and P stops nowhere else |
| `sound` | a step of P whose event is a Fault shows as a lost configuration of A |
| `traced_first`, `traced_step`, `cause_seen` | a request that the platform of A refuses is one that P made, with the same answer. A member function makes its request some steps before the step that shows, so P keeps what its events so far hold (`traced`) |
| `fits_check`, `fits_define` | the platform of the two witnesses of `source_host` fits |

### What client code never does to an object

`NativeUnrOpaque` is the first half of the induction that `kept` asks for. It
is about any machine of `NativeUnrMachine` and any class whose constructor and
member functions are calls of the machine.

* A cell is held from the call of a constructor on its whole place, straight
  after the cell begins. A member called on the whole place of a cell is
  granted that cell for the time of its body.
* `ok_cmd` judges the text of a command. It may read the whole place of a held
  cell and write inside one only under the grant, and may pass the whole place
  on. A value says which places it keeps: a cell that may keep a pointer, a
  reference or an iterator into a held cell is lax, and what is read through
  a place of any other cell keeps none. A span is not counted: its base may
  be the whole place of a held cell in any cell, because the base is only
  followed to an element, and a write through an element needs the grant of
  the cell like every other write (`part_write_refused`). Arguments and
  results have one of four modes for that.
* `clean_step` proves that every step keeps a configuration that meets the
  judgement. `clean_sane` proves that such a configuration is none the host of
  the class cannot follow (`astray`). `clean_good` proves that every cell holds
  what a chosen predicate allows, and `clean_admits` that every call is one
  its function admits, with arguments in its modes.

The hypotheses are about the bodies of the functions and lambdas of a program.
No theorem meets them for the kernel's text yet. The translation makes the
constructor and the members of a marked class calls
([below](#where-the-text-meets-a-class-a-host-runs)). A check of the translated
text has to prove the hypotheses. `Instance` meets them for a
class with a constructor and a member, and a caller that keeps a pointer into
its object and reads through it. `Builder` meets them for an object of a
second class that keeps such a span beside a count its member writes, in a
cell that is not lax: the shape of the one object of the kernel that keeps a
span over a buffer (`linear.cpp`). A class that is copied or moved as a whole
has no rule yet.

### Where the text meets a class a host runs

The machine keeps a `FrameBuffer` as a value of its library and runs the
operations of the library on it. A host that runs the class's own text has to
see where an object of the class begins, where it ends and where a member of it
is called. `NativeUnrSource` makes each of these a call of the machine, and
`NativeUnrMarks` reads off the program what it needs for that: the members of
the marked classes with what each is to the library (`role`), the names a
function declares of a marked class (`declared_class`), and the functions that
take a `std::span` by value. A second class is one more name in
`marked_classes`.

| Where | What the machine does |
| --- | --- |
| A declaration without an initializer, or with `{}` | The cell begins, and the default constructor is called on its whole place |
| The end of the scope, and unwinding through it | The destructor is called on the whole place before the cell ends: in a `Noexcept` frame on the way out, and as the command of the `Destructor` frame that unwinding runs |
| `x.m(args)` and `x[i]` on a name declared of the class | The member is called, the object first. Of two members of one name the arguments choose (`chosen`): an rvalue reference binds no lvalue, and where it binds it is the better of two references. So an lvalue takes `push_back(const T&)` and an rvalue `push_back(T&&)` (`chosen_by_category`, `kernel_push_back`) |
| A parameter that takes a `std::span` by value and is given such an object | The callee calls the conversion of the object's class where it binds the parameter, after all arguments, and binds the span that comes back. This is the reading the row `evaluation-order` records for parameters, not a new one. The caller says which parameters are concerned by the number it enters, `i + limit * code` (`variant`); the interpreter knows only the function `i` |
| A reference bound to such an object, a parameter or a name | The machine asks that the object is there (`Anchor`: its cell is live and the place is current) and binds the place. A reference to an object that is gone is `Fault Access`, as everywhere (`reference_gone`). The value is not looked at. The interpreter looks at it there to compare its type; the machine leaves the comparison out, because the type of a marked object is the one C++ gives the name (`kernel_types_plain`, `kernel_uniform`) |

What the number of a member enters is the program of the library for that member
and then the return (`NativeUnrSource.member_program`): nothing for the
constructor and the destructor, `library_method` for a member function,
`index_any` for `operator[]` and `into RSpan` for the conversion. A member
function refuses arguments that would choose another member of its name. So the
machine of `source_host` is still the library machine, and the interpreter is as
it was.

Realization is carried over a mark by `NativeUnrProgram.realizes_invoke`, as over
any call. The lemmas set each mark against the operation the interpreter runs in
place:

* a member function and `operator[]`: `realizes_marked_method`,
  `realizes_marked_index`;
* the constructor and the destructor, which the interpreter does not have:
  `realizes_nothing`, `realizes_ahead` and `realizes_undestroyed`, together
  `realizes_with_object`;
* the conversion at a parameter: `realizes_declare_handed`, and
  `realizes_bind_entry` for the parameters of an entry. `realizes_run_function`
  holds for every code, and by `NativeUnrRun.kernel_entered` every entry of a
  function of the kernel is realized as the function is;
* the reference bound to an object that is there: `realizes_unseen`, an `Anchor`
  and then the rest. The look of the interpreter leaves the store as it was.
  Where it finds a value, the object is there, which is all the `Anchor` asks
  (`realizes_behind_look`); where it finds none, or one of another type, the
  interpreter has no meaning.

They hold for every table of marks in which the number of a member enters that
member (`marked`, for the kernel `NativeUnrRun.kernel_marked`) and every entry of
a function is realized as the function is (`calls`, for the kernel
`NativeUnrRun.kernel_entered`). So the tables are not trusted: a wrong one would
give a host of the class's text the wrong member and changes nothing
`kernel_refined` says.

The limit of the entries is computed from the functions of the program, one above
the highest number (`marks_of`). `function_below` and `member_below` put every
function and every member under it, `variant_unmarked` and `variant_no_function`
say that an entry other than the first is the number of no member and of no
function, and `NativeUnrRun.kernel_function_entry` finds the function and the
code again from the number (`entry_variant`). A kernel that grows moves the limit
with it. `kernel_unmarked` is computed and fails the build if a function below
the heap level ever has the number of a member.

Realization does not ask whether a member is called at all: a text that ran the
operations of the library in place would be realized as well, and
`kernel_refined` holds for a machine that leaves the destructor out on unwinding.
So the calls are stated of the text itself.

* `NativeUnrMarksSurvey` states them for every program. `declaration_text`,
  `reference_text`, `method_text`, `index_text` and `call_text` say what the
  translation makes of a declaration, a reference, a member function, a
  subscript and a call of a function, and `declared_shape`, `method_shape`,
  `index_shape` and `handed_shape` give the commands.
* Realization speaks of the runs in which the interpreter has an outcome. That
  the marks take no undefined step away but one, the comparison of the type at a
  reference (the table above), is stated of the text too. The number of a member
  enters the operation that the text would run in place, with every step of it
  (`method_entered`, `index_entered`, `handed_entered`). A reference to an object
  that is gone is `Fault Access` (`reference_gone`). On the place of a whole cell
  the `Anchor` asks all that a look at the object asks (`whole_there`), and the
  kernel puts no object of the class into another (`kernel_types_plain`). The
  number of a member, of a marked class or of the ordered table (below), and a
  number past the functions of the program enter something only with the marks;
  every other number enters what it enters without them (`number_text`). The
  kernel calls none of these by itself: not in its text (`kernel_types_plain`,
  `numbers_untabled`) and not by an operator, a conversion or a destructor of its
  classes (`kernel_operators_plain`, `operators_untabled`).
* The survey then repeats the decisions of the translation over the syntax of
  every function of the kernel, with its parameters, its default arguments and
  the initializers of a constructor, and lists each place (`kernel_sites`,
  computed from the program). At this text there are 3 declarations, 23 calls of a
  member, 70 references bound and 6 objects handed over as a `std::span`, to
  `type_of` and to `arithmetic_system` (`kernel_census`), which take one by value
  there (`kernel_handed`). The calls are 7 of `size`, one of `operator[]`, one of
  `reserve`, 6 of `push_back(const T&)`, one of `push_back(T&&)`, 6 of `pop_back`
  and one of `clear` (`kernel_calls`). No name of a marked object occurs anywhere
  else, and a parameter of the class is given nothing but such a name
  (`kernel_all_marked`). The class is named only as the type of a declared name or
  of a reference to one (`kernel_types_plain`), a name has the same class wherever
  a function binds it (`kernel_uniform`), and to the interpreter the type of each
  is a sequence (`kernel_typed`), so none has a destructor of the program's own
  (`kernel_undestroyed`). A change of the kernel's text that moves a count stops
  the build there.
* `NativeUnrMarksRuns` follows the runs of `NativeUnrScenarios` step by step and
  takes down each member called with its place. In each run the constructor is
  called on a fresh place, every other member on a live object and the
  destructor once, and no object is left at the end (`runs_keep_marks`).
  `runs_meet_marks` lists what each run meets: the same 7 calls in each of the
  five runs of `check`, of the member functions only `clear`, and none in the run
  of `define`. In the run that the refusal of the allocator ends, the destructors
  are called while the machine unwinds (`unwinding_destroys`). Its allocator
  grants what the guard of the entry asks for and nothing after, since the guard
  makes no object of a marked class: a run that ends in it meets none
  (`guard_meets_no_marks`).

The kernel's `OrderedTable` is used in more ways than a marked class: it is a
member of other objects and is moved with them, its members are templates, and a
loop goes through it by its iterator. What `NativeUnrMarks` reads off the program
for it stands in lists of its own (`table_marks`): the members a client enters,
each with what the text does to enter it (`table_use`) and which arguments it
takes; where a function names a table, as `x`, `x.f` or `x->f`; the names it
gives to iterators of a table; and the names of the objects with a table in them
that it returns.

| Where | What the machine does |
| --- | --- |
| `t.m(args)` and `t[k]` on a table | The member is called, the table first (`table_method`, `table_call`) |
| `it->f` on an iterator of a table | `operator->` of the iterator is called, and `f` is taken of what it gives |
| A range-based `for` over a table | `begin` and `end` are called, once each. A turn calls `operator*` of the iterator before its body and `operator++` after it (`range_from`, `turns_over`) |
| `return x;` where `x` has a table in it | The object leaves by the move of its members, so the table in it by its move constructor, which is called on the place of `x` (`leaving`) |

Each of these numbers enters what the machine did in place before
(`NativeUnrSource.table_program`): `library_method`, `index_any`, the look of
`->`, the row the iterator stands at, the next row, and for the move constructor
the value of the object, which stays in its cell, since the cell ends next. The
lemmas are `realizes_table_call`, `realizes_table_method`,
`realizes_table_index`, `realizes_table_arrow`, `realizes_range_from` and
`realizes_leaving`. They hold for every table of marks in which the number of a
member enters that member (`tabled`, for the kernel `NativeUnrRun.kernel_tabled`),
so these lists are not trusted either.

The translation knows names here and no types. `NativeUnrTableSurvey` compares
what it finds with the typed text of the kernel (`NativeUnrTableUses`), every
expression of it, in both directions:

* An expression is found to be a table exactly where its type is `OrderedTable`
  (`tables_marked`). `x` of `x->f` is found to be an iterator of one exactly where
  its type is that, and no member function is called through one
  (`iterators_marked`, `iterators_called`). A returned name is found to leave by
  the move of a table exactly where its type has one in it (`returns_marked`).
* Every call of a member of a table and every subscript of one enters one member,
  that with the name in the text, whichever arguments are rvalues (`calls_enter`,
  `subscripts_enter`). A loop, a `->` and such a return enter the members named
  above (`loops_enter`, `iterators_enter`, `returns_enter`).
* There are 43 places, written out with their functions and their tables
  (`table_sites_are`, `table_sites_counted`): 6 loops, 4 times `->`, 3 returns and
  30 calls. The calls are 14 of `emplace`, 4 of `end`, 3 each of `find`, `empty`
  and `try_emplace`, 2 of `operator[]` and one of `erase`.

A copy of an object with a table in it has no mark. The kernel takes only an
`Expression` as a whole (`NativeUnrTableUses.holders_taken`), and a host sees its
copy in the commands: the object is read, then the storage for the copy is asked
for.

What is not proved:

* That the survey lists for every call what the translation does there. The
  translation chooses a member by the value of the argument (`forms`), the
  survey by its text (`written_rvalue`). The arguments that occur are a member of
  a named object or of what a pointer points to, which is a place, or a call of
  `size()`, an arithmetic result or a braced temporary, which is a value
  (`kernel_arguments_plain`). The entry of a function is the one the survey lists
  where the names among the arguments are bound to objects or references
  (`handed_listed`).
* That every run keeps to the marks. The runs above are six; for all runs this is
  the induction of the section before.
* Anything of the class's own text. The programs `operator[]` enters
  (`index_any`, which loads the object once more to see what it is) and the
  entries of a function, which belong to client code, are for the `join` of the
  host to meet.

### The host of a container's text

This is the design for the two `library-primitives` rows. The member functions
of both classes are proved ([FrameBuffer](#what-is-proved-of-framebuffer),
[OrderedTable](#what-is-proved-of-orderedtable)). The host is not, and no host
runs the text of `OrderedTable` yet. The host P runs `frame_buffer.hpp` or
`ordered_table.hpp` from its text and everything else as `source_host` does.

* Client code is the same commands in both hosts. For that the text of
  `NativeUnrSource` does not write an operation on a marked object out into the
  commands of a run. It gives one command, the call of the member by its number
  with the object first
  ([above](#where-the-text-meets-a-class-a-host-runs)). `source_host` enters the
  operation of its library by that number: its runs have the steps of the call
  besides and end as they did. P looks at the object and starts the member
  function's text when it is a container of the kernel. Both classes are marked.
* P keeps three kinds of names apart: the cells of client code, the automatic
  objects of a member function, and the storage an allocator hands out. A
  member function takes no name and no time of client code, except where the
  library operation of `source_host` takes one. So a cell of client code has
  the same name in both hosts.
* Client code sees a container as `source_host` holds it. A read through the
  place of a buffer gives the sequence its header and storage stand for. A
  reference or a span that a member function returns into the storage is
  handed over as the place of the element in the buffer, after P has checked
  that it points into the storage the buffer owns and at a live element; if
  not, the run is a Fault. Such a place ends when a member function that can
  change the buffer returns. C++ ends it no earlier.
* `seen_as` is then equality of the command and the frames, with the store of
  `source_host` the one client code sees in P. Inside a member function
  `source_host` waits at the command of the call. The last step of the member
  function shows as the run of the library operation, under the answers P
  reads off its header: the spare capacity, the count it asks for, and what
  its allocator said.

What this leaves to trust is a convention of naming and nothing about the
kernel's text: that a run does not depend on which names the host gives to
cells and to the elements of a container. The text of every member function
runs, on storage in which a use after free, a second free, a read of a slot
without an object and a pointer outside its storage are Faults.

### What is proved of FrameBuffer

The member functions of `FrameBuffer` run from their parsed text, one
operation a step. `AuditUnrBuffer` and `AuditUnrBufferRuns` print the
assumptions of what follows, and all are closed.

| Module | What it holds | Rests on |
| --- | --- | --- |
| `NativeUnrBufferMachine` | The store with its three kinds of names, the step function `bstep`, the Faults of storage, and `view`, the store client code sees | The values, the store and the platform of the bottom-up proofs (`NativeCxxValue`, `NativeCxxHeap`, `NativeCxxPlatform`) and the events of `NativeUnrTarget` |
| `NativeUnrBufferLibrary` | The constructs `frame_buffer.hpp` is written in, as programs of that machine | `NativeUnrBufferMachine` |
| `NativeUnrBufferSource` | The parsed member functions turned into those programs (`member_body`, `member_call`), and what the kernel's text does with a buffer (`kernel_uses`) | `NativeUnrBufferLibrary`, `NativeCxxParser`, `NativeKernelProgram` |
| `NativeUnrBufferCode` | Each member function reduced once to its operations and proved equal to its translation, and the inventory of members and uses by computation | `NativeUnrBufferSource` |
| `NativeUnrBufferLogic` | `reach` and `bwp`: the run from a configuration ends, without a Fault, in a state the postcondition holds of | `NativeUnrBufferLibrary`, `NativeCxxHeapLogic` |
| `NativeUnrBufferContracts` | `buffer_at`, one contract for each member function client code reaches, and the agreement of the allocator's questions with the library operation | `NativeUnrBufferCode`, `NativeUnrBufferLogic`, `NativeKernelFrameBuffer` |
| `NativeUnrBufferAgreement` | Each contract as a statement about the library operation of `source_host` on the store client code sees, `kept`, the host's invariant about the cells it holds as buffers, and `handed`, what client code is given for a result that points into the storage | `NativeUnrBufferContracts`, `NativeCxxMachine` |
| `NativeUnrBufferRuns` | The same as runs of the machine of `source_host`: from the program of the library operation to what follows it | `NativeUnrBufferAgreement`, `NativeUnrMachine`, `NativeUnrLibrary`, `NativeUnrRealize` |
| `NativeUnrBufferBound` | `ends_in`, the number of steps to the end of a run, `nearer`, the well-founded order in which each step of a run that stops goes down, and `below`, that order on the configurations of a host | `NativeUnrBufferLogic` |
| `NativeUnrBufferGetters` | The contracts of `capacity` and `data`, the two member functions the kernel's text never calls | `NativeUnrBufferContracts` |
| `NativeUnrBufferAnswers` | A platform that answers as a buffer's state says, for every platform of the text, every operation and every room, the new buffer as a represented one, and the two limits of a count: that of the platform and that of the text | `NativeUnrBufferAgreement` |
| `NativeUnrBufferClient` | The host's store under a step of client code: a read, a write (also into an element of a buffer), the clock, the beginning and the end of a cell, each against the store client code sees, and each keeping `kept` | `NativeUnrBufferAgreement`, `NativeUnrBufferAnswers` |
| `NativeUnrBufferReply` | `member_pol`, what the host says to the machine of `source_host` for a member call: the reply read off the header at the count of the call | `NativeUnrBufferAnswers`, `NativeUnrPlatforms` |
| `NativeUnrBufferHost` | The host as a machine P beside the machine of `source_host`: its steps, how it is seen, where `source_host` strays, and that every step but the first and the last of a member call is doomed, silent or shown | `NativeUnrBufferClient`, `NativeUnrBufferBound`, `NativeUnrBufferReply`, `NativeUnrMachine`, `NativeUnrAdaptive` |

The third column is the order in which the modules are built: each rests on the
modules named there and on what those rest on. Only `NativeUnrBufferRuns`,
`NativeUnrBufferReply` and `NativeUnrBufferHost` rest on the machine of
`source_host`. A change to `NativeUnrMachine`, `NativeUnrLibrary`,
`NativeUnrRealize`, `NativeUnrPlatforms` or `NativeUnrAdaptive` reaches no
other module of the table.

A contract holds for every platform and every store in which the buffer is
represented. `buffer_at` says what that is: the header is the content of the
buffer's cell, its elements are the first slots of the storage `data_` names,
and the other slots hold no object. The contract says that the run of the
member function ends and has no Fault. It lists the questions the run asks
the allocator, in source order. It gives the store at the end, in which every
other cell of client code is as it was and the buffer is represented again.
The generation of the buffer's cell advances at the normal return of
`push_back`, `pop_back`, `clear` and `reserve`, which is where the library
operation stores the sequence, and nowhere else. An exception leaves the
sequence, the capacity and the generation as they were.

The contracts cover the default constructor, the destructor, `size`,
`operator[]`, the conversion to a span, `push_back` of an lvalue and of a
temporary, `pop_back`, `clear` and `reserve`. `kernel_uses_covered` proves by
computation that the kernel's text does nothing else with a buffer.

The class has six more member functions with a body. `kernel_members_covered`
lists all sixteen; the operations that copy or move a buffer are deleted.
`max_size`, `allocate`, `relocate` and `append` are called by the
member functions above and are proved as parts of them. Nothing in the
kernel's text calls `capacity` or `data`, and the library of `source_host` has
no operation for them, so the host owes nothing for them. Each has a contract
all the same: it returns what the header holds and changes nothing.

The allocator is asked what the library operation asks. Take a platform that
answers at the operation as the buffer's state says: its spare capacity is
`capacity_ - size_` and it grows to the count asked for. `append_asks_alike`
and `reserve_asks_alike` prove the same request with the same answer while the
count is at most `max_size`. `append_room_alike` and `reserve_room_alike`
prove that neither side asks when there is room.

Such a platform exists, so the premise excludes nothing. `answering` in
`NativeUnrBufferAnswers` is the platform of the text with the spare capacity
and the growth of one operation set. `answers_as_met` proves that it answers
as the state says, and `answering_elsewhere` that it answers every request of
every other operation as the platform of the text does. It serves one
operation. The platform of the theorem has to serve every operation of a run,
and the lemma makes that one.

The lemma makes it from what the host says at each count of the clock
(`NativeUnrPlatforms.replying`). `NativeUnrBufferReply` gives what the host
says for a member call that begins at the count `n` on a buffer with `room`
spare slots. It is `member_pol E n room`. At `n` it is the reply read off the
header: the spare capacity is `room`, the capacity asked for is the count
needed, and the allocator and the choice are those of the platform `E` of the
text. At every other count it is what `E` says. Every platform that says so at
`n` answers there as the buffer's state says (`member_pol_answers`). At the
next count, where `push_back(const T&)` copies its argument, it serves as `E`
does (`member_pol_serves`). The request the text makes itself, the one of
`allocator<T>::allocate`, is answered by such a platform as by `E`
(`member_pol_slots`). So a request of the host that the one refuses, the other
refuses.

The premise about the buffer excludes nothing either. A cell that holds what
the default constructor returns is an empty buffer without storage, under
every platform and whatever else the store holds (`buffer_at_fresh`). From
there the contract of each member function that changes the buffer gives the
representation back, and the others leave the buffer's cell and its storage as
they were. A step of client code keeps every buffer represented too. That is
`kept` under the operations of `NativeUnrBufferClient`, described below.

The text and the library operation differ in three places.

* `pop_back` on an empty buffer and `operator[]` past the end throw
  `InvalidFrameAccess`. The library operation is undefined there. The
  contracts state the exception.
* A count above `max_size` is the `frame-length` row. Let `max_frame` be the
  largest count whose bytes the text accepts. Up to `max_frame` both sides end
  in a length failure, with different numbers in it. Above `max_frame` the
  text throws without asking the allocator, and the target does not count
  that as a resource failure. `reserve` reaches this on a platform with large
  objects. `push_back` reaches its own refusal only with `max_frame` elements,
  which storage of objects of two bytes or more cannot hold
  (`append_refusal_unreached`).
* Growth reads every element to move it. A buffer with an element that is
  moved from or not initialized has no contract for `push_back` or `reserve`.

The store client code sees is `view F owned h`. `owned` is the set of client
cells the host holds as buffers. A cell of that set shows the sequence of the
buffer's live elements, and every other cell shows the value that lies in it.
The set is not read off the values. Client code can store a value shaped like
a header in a cell of its own. `source_host` then holds that same value, and
a view that turned it into a sequence would differ from the store of
`source_host`.

Each contract is also proved as a statement about `source_host`. These are
the theorems named `_agrees` in `NativeUnrBufferAgreement`. Client code sees a
represented buffer in a cell of `owned` as the sequence of its elements, at
the generation of its cell (`view_buffer`). On that store the library operation
`NativeCxxMachine.call_method` ends as the text ends, for every amount of fuel
and under every platform that answers as the buffer's state says. It returns
in the store client code sees after the text has returned. Or it throws the
same exception at the same clock, with what client code sees unchanged.
Where the library operation is undefined, the theorem says so and states the
exception of the text.

`NativeUnrBufferRuns` joins these theorems with
`NativeUnrRealize.realizes_call_method`. Where the text of a member function
ends, the machine of `source_host` comes from the library program to what
follows it, with the result client code is handed and in the store client code
sees then. Or it is unwinding the same exception in that store. These are the
theorems named `_runs`. They are what the host shows for the last step of a
member call.

`reserve` takes its count as C++ converts it. An argument of another integer
type becomes a `std::size_t` where the call is made, and the member function
is entered with the converted count, `count_of`. The library operation of
`source_host` reads its argument and converts it the same way. So
`reserve_count_agrees` and `reserve_count_runs` state the agreement for the
argument as `source_host` has it, a value or a place that holds an integer of
any type. For an argument that is no integer the library operation is
undefined, and nothing is stated.

The steps before the last are steps client code does not see, and the lemma
asks for a well-founded order in which each of them goes down.
`NativeUnrBufferBound` gives it. `ends` turns a contract into the complete run
of a call, which stops with the result and the store of the contract.
`ends_in` counts the steps a run has left, and a step takes one off
(`nearer_step`). `nearer_ends` proves the order well-founded on every
configuration. It assumes of no run that it ends: a configuration whose run
does not stop has nothing below it.

A host has configurations of its own, and one of them inside a member call
holds a configuration of this machine. `below` is `nearer` between two such
configurations on the same platform. It is well-founded on all configurations
of the host, whatever the host is (`below_ends`), and a step inside a call
that stops goes down and leaves a call that stops (`below_step`). Nothing is
below a configuration outside a call (`below_outside`), so a host can take no
step there that client code does not see.

A reference or a span into the storage is no value of client code. `handed`
is what client code is given for it: the place of the element in the buffer,
or a span over the buffer. It gives nothing unless the result lies in the
storage the header names and below its size.

These theorems have three premises beyond the representation of the buffer.

* The platform is addressable, and the count of a `reserve` is within the
  capacity or at most `max_size`. For a represented buffer the bound on the
  count says exactly that the library operation does not ask for a length
  beyond the limit of its platform (`reserve_count_valid`). A host takes it in
  that form, as a premise about the configuration of `source_host` at a call
  of `reserve`. Such a count is within `max_frame` too, so the text does not
  throw by itself (`valid_count_frame`). The bound holds for every count whose
  bytes lie within the greatest distance in an object
  (`NativeCxxPlatform.existing_length`). So a bound on the lengths of the
  buffers of a run and on the size of their elements gives it. For the count
  of a `reserve` that is the open part of the `frame-length` row. It is not
  proved here; what it needs is stated below (`NativeCxxMembers.nested`).

  A `push_back` has the same bound on its count (`append_count_valid`) and no
  premise for it. `kept` holds every capacity at zero or below `max_size`, so
  a buffer that is full takes one more element within the limit
  (`kept_within`, `kept_push_fits`). A capacity is zero where a buffer begins
  and is otherwise a count the allocator granted, which is below the limit on
  an addressable platform (`granted_below`, below). `reserve_agrees` and
  `pushed_back_agrees` use the premise on the platform there and nowhere else.
  Without the clause the theorems are false. A buffer of `max_size` elements
  is then represented, and an append there ends the text and the library
  operation with different exceptions, whatever the platforms answer
  (`full_differs`).

  The premise is not a contract of the platform. `fit` says that the limit of
  the platform for a sequence is `max_frame`. libc++ has that limit: its
  `max_size` is the allocator's limit, capped by the greatest distance taken
  as a count. libstdc++ does not: its limit is the greatest distance divided
  by the size of an element, about half of `max_frame` for every element of
  two bytes or more (`library_unfit`). The
  platform of the witnesses of M7 is such a one (`plain_unfit`). `fit` is kept
  to show what the bound is needed for. `unfit_differs` proves that on a
  platform that is not fit, a count between the two limits ends the text and
  the library operation with different exceptions, whatever the platform
  answers. `fit_met` gives a fit platform for every ABI and every allocator,
  and says nothing of a real one: the limit is the one constant a library
  fixes.

  What gives the bound for every library is a fact about the machine, stated
  as `NativeCxxAddressSpace.addressable`: the allocator grants no block of
  2^62 bytes or more. The address space of a 64-bit target has at most 2^57
  bytes (x86-64 with five levels of paging; AArch64 has 52 bits), and a block
  lies within it. The record of a platform leaves the allocator free, so its
  laws do not give the bound: the platform of the witnesses grants the block
  of a full sequence (`never_full_not_a_law`). From `addressable` a count that
  was granted is below the limit of the platform (`granted_below`), so a
  buffer whose storage was granted takes one more element within that limit
  (`push_fits`) and asks for it with a block within the greatest distance
  (`append_request_fits`). No allocator grants the block of a full sequence
  (`addressable_never_full`). `bounded E` is E with an allocator that also
  refuses every block of 2^62 bytes or more. It is addressable and answers
  every smaller request as E does (`bounded_addressable`, `bounded_same`), so
  the premise excludes no layout, library or allocation policy. The theorems
  about the member functions that are granted storage take the premise, as
  the hypothesis `Space` of `NativeUnrBufferAgreement` and
  `NativeUnrBufferRuns`: `reserve_runs`, `reserve_count_runs`,
  `push_back_copy_runs`, `push_back_copy_any` and `push_back_move_runs`.
  `NativeUnrKernelMembers.allocator` is `bounded` of a platform and meets it
  (`allocator_space`). A host asks that allocator, so it takes no premise about
  the size of a block. `kernel_platform_premises_test` reads the limits of the
  host's library and of the buffer and asks the host's allocator for such a
  block, except under a sanitizer, whose allocator ends the process there. A
  pass is evidence about the machine that runs the test and discharges
  nothing.

  The count of a `reserve` needs a second fact. The kernel has one `reserve`
  of a FrameBuffer: a buffer of `Proposition` is asked for as many elements as
  a sequence of `ArithmeticFact` holds (`check.cpp`). That sequence exists, so
  its bytes lie within the greatest distance in an object, and the count is
  within the limit for a sequence of `Proposition` when a `Proposition` is no
  larger than an `ArithmeticFact` (`NativeCxxPlatform.existing_length_of`,
  `existing_reserve`). An `ArithmeticFact` has a member of type `Proposition`,
  and the storage of a member that is not a reference lies within the storage
  of its object ([intro.object]), so every implementation of C++ gives that.
  The record of a platform does not: it gives each type a size of its own and
  relates two sizes only for a row of a map (`row_holds`). So the fact is
  stated as the premise `NativeCxxMembers.nested`: for a table of the member
  types of each class, a class is no smaller than such a member. From it the
  count is within the limit and room for it is not refused for the length
  (`nested_count`, `nested_reserve`). The premise is needed: `lopsided` meets
  every law of a platform, a class there is smaller than a member, and room
  for as many of the member as a sequence of the class may hold is refused for
  the length (`lopsided_not_nested`, `lopsided_reserve`,
  `nested_reserve_not_a_law`). A platform with one size for every type meets
  the premise for every table (`plain_nested`), and `bounded` keeps it
  (`bounded_nested`). `NativeUnrKernelMembers.kernel_parts` is the table for the
  kernel, read off the declarations of its classes. The member of
  `ArithmeticFact` is in it (`fact_has_proposition`), and
  `NativeUnrKernelMembers.fit` is the premise for that table. On a platform
  that meets it, a sequence of `Proposition` may be as long as a sequence of
  `ArithmeticFact` (`roomy_by`, `roomy_within`). The same test compares the two
  sizes on the host when it is compiled.
* The cell is one the host holds as a buffer, and the host's invariant `kept`
  holds. `kept` says that the cells of client code have names below the
  counter, that every cell of `owned` is the only one of its name and a
  represented buffer, that no two of them name the same storage, and that the
  capacity of each is zero or below `max_size`. It does not ask for distinct
  names of all cells: a caller of `define` owes a store whose names lie below
  the counter, and there is a start of `define` whose store has a name twice
  (`NativeUnrBufferStarts.names_may_repeat`). `kept_apart` derives that what the other
  cells show does not depend on the storage of this buffer. Each `_agrees` and
  `_runs` theorem of a member function that changes the store gives `kept`
  back for the store the call ends in, so the host owes it at its start and
  across the steps of client code only. Without the clause on the storage the
  theorems are false: a `clear` would change what client code sees in the
  other cell, and the library operation changes one cell.
* For `push_back(const T&)`, the library reads at the place of the argument
  the value the text reads. `resolve_argument` proves it where the host
  resolves the place, for every place but the one of a whole buffer.

  Nothing else is asked of the object pushed. It need not be settled. Both
  sides copy it and convert what the copy returns, and the element stored is
  what the conversion gives. For every element type but an integer, a
  `std::unique_ptr`, a `std::span` and the type of any value, that is a
  settled value (`coerce_elemental`, `initialize_elemental`). The kernel's
  element types are classes. The four are real exceptions: an uninitialized
  integer converts to itself, and a `std::unique_ptr` may own a node.

  The text looks at the object only where it makes the element, which is with
  room, or once the allocator has granted the storage for one more (`makes`).
  Where the request is refused, both sides throw and neither has read the
  object. Where the element is made, `push_back_copy_runs` asks that the
  object can be read and copied, and that it converts if its copy returns.
  Where the element is made and the object fails that, the library operation
  is undefined at every depth (`push_back_copy_wrong`), and the text faults.
  `push_back_copy_any` joins the two for an element type that is none of the
  four and neither a string nor a vector, which a braced list or a pair of
  iterators initializes by more than a conversion. There the library operation
  is undefined, or the text ends as it does and `kept` holds again. So the
  host owes no fact about the object.

Between two member calls client code runs. The machine of `source_host` then
reads its store (a place, the generation of a cell, or all of it), writes a
place, moves the clock, begins a cell and ends the newest one.
`NativeUnrBufferClient` gives the host an operation for each that changes the
store, and a read is a read of the view. Two things are proved of every
operation. The view of the store after it is what the operation of
`source_host` makes of the view before it, and it fails exactly where that one
fails. And it keeps `kept`, with one premise for a write into an element of a
buffer, given below. So from a store with `kept`, every step of client code
that leaves the elements of the buffers settled and every member call that
ends lead to a store with `kept`, which client code sees as `source_host`
holds it.

* A read is a read of the view. Every cell is seen at its own generation
  (`view_current`), and a cell outside `owned` as it lies (`view_plain`).
  `resolve` finds where the value lies in the host's own store, which a
  member function needs for an argument it takes by reference. The value at
  that spot is the value client code reads at the place (`resolve_reads`). A
  place without a spot reads as nothing
  (`resolve_none`): its cell is gone, its generation has passed, or it is past
  the size of the buffer. At the place of a whole buffer the cell holds the
  header and client code reads the sequence (`resolve_whole`).
* A write is `assigned`. It goes to the spot `resolve` finds. Outside the
  buffers that is the cell, and the write is the write of `source_host`
  (`assigned_view`, `assigned_kept`).
  Inside an element of a buffer the spot is in the storage. The host writes
  there, and where the write of `source_host` is structural it writes the
  cell of the header again, so that the cell gets its next generation
  (`renewed`). Client code then sees the write `source_host` makes into its
  sequence, and the host has no write exactly where `source_host` has none: a
  generation that has passed, an index at or past the size, a path the
  element does not have (`assigned_inside`, `assigned_shows`).
  `kept` says that every element is settled, because growth moves every
  element and the contracts of the member functions are stated for settled
  ones. So a write into an element keeps `kept` if the elements the cell
  then shows are settled (`assigned_inside`), and only then
  (`kept_settled`). The class reaches an element as `const`, so the kernel's
  text has no such write, and the host as a machine does not follow one:
  there a write at any place of a buffer's cell is a stray.
  At the place of a whole buffer the host has no write (`assigned_whole`).
  `source_host` would replace its sequence there, and the class gives client
  code no such operation: copy and move are deleted. That the kernel's text
  never writes into a buffer's cell is not proved here. The inventory
  `kernel_uses_covered` says so of the syntax and of no run.
* The clock moves with `ticked`.
* A cell begins with `declared`. A buffer's cell begins with the header the
  default constructor returns and joins `owned`; client code sees the empty
  sequence begin (`buffer_declared_view`, `buffer_declared_kept`).
* The newest cell ends with `retired`. A buffer's cell ends after its
  destructor has run. `destructor_ends` joins the two: where `source_host`
  ends the cell, the host ends it too, the other cells show what they showed
  although the storage is gone, and `kept` holds of what is left. Where
  `source_host` cannot end the cell, neither can the host.

`owned` may change where no cell is (`view_owned`, `kept_owned`), so the host
can take the set from its frames. A store without a buffer has `kept` when its
cells have names below the counter (`kept_none`).

These are statements about one operation on a store. `NativeUnrBufferHost`
puts the operations into a machine.

### The host as a machine

`NativeUnrBufferHost` is the machine P of the lemma for FrameBuffer. Its
commands, frames and events are those of `NativeUnrMachine`, so client code is
the same program in P and in A. A configuration is one of three kinds.

| Configuration | What it holds |
| --- | --- |
| `PRunning`, `PUnwound` | Client code runs: the command or the exception, the frames, the set `own` of cells that hold a buffer, and the host's store |
| `PInside` | A member function runs: the call that is pending, and a configuration of `NativeUnrBufferMachine` |
| `PStopped` | An outcome, in the store client code sees |

A step of client code is the step of `NativeUnrMachine.perform` or `unwind`
with the host's operation of `NativeUnrBufferClient` on the store. A call
`Invoke i args` is one of three things, and `join own i args` says which.

* `JOutside`: a function of client code, or a library function on a cell the
  host does not hold. The host enters it as A does.
* `JMember`: a member function of the class on a buffer the host holds. The
  host runs the text `j_text (member own h i args)` on its own store. When the
  text returns, client code goes on with what `j_back` makes of the result:
  the result as client code names it, the cells that hold a buffer then, and
  the store. A result that client code cannot name is a Fault. When the text
  throws, client code unwinds.
* `JLacking`: on a buffer the host holds, nothing the class gives client code.

`join` and `member` are parameters of the module, and `NativeUnrBufferJoin`
fixes them for the kernel. Which calls the machine of `source_host` makes for a
member function, and with which arguments, is fixed by the marks of its text
([above](#where-the-text-meets-a-class-a-host-runs)): `NativeUnrMarks.mark_at`
says which member a number is, and the object is the first argument. No number
of a function stands in the module, so a kernel with other numbers has its own
`join`.

`NativeUnrBufferCalls` says what A does in such a call. From the library
program under the frame of the call A comes to what follows the call, with the
value or the exception of the evaluator's operation, or it is lost where that
operation has no meaning (`deed_back`, `constructor_back`). On the way it
leaves the ghost of `NativeUnrOpaque` as it was, and the one request it may be
refused is the one that made the exception.

`seen_as` relates P to A. While client code runs, A has the same command and
frames in the store `view own h`, and `tidy own h` holds: `kept`, and every
name in `own` is below the counter of the cells. Inside a member call A has
taken the `Invoke` and waits at its library program in the store the call
began in, and the text ends well from where it is (`ends_well`): it returns or
throws, with no Fault.

P cannot follow A everywhere. `strayb own x` is true of a configuration x of A
in which client code does what the class does not give it:

* a `Load` or a `Peek` at the place of a whole buffer;
* a `Write` at any place of a cell that holds a buffer;
* an `Invoke` that `join` calls `JLacking`.

A `Part` and an `Anchor` are never strays. They read the generation of a cell,
and that is the generation of the cell the header lies in (`view_current`).
That no run of the kernel's text strays is a fact about A and is not proved
here.

| Theorem | Statement |
| --- | --- |
| `client_follows` | Seen as a configuration of A that does not stray, a step of client code is the step of A on the platform of the text, with the same event, and what follows is seen as what follows in A. Every command is covered but an `Invoke` that is `JMember` |
| `inside_silent` | A step of the text inside a member call that ends well leaves A where it is, goes down in the well-founded order `under`, and is no Fault |
| `host_simulated` | Every step of P but the first and the last of a member call is doomed, silent or shown, in the form `NativeUnrAdaptive` asks for, over the picks. It is doomed where A strays |
| `pstep_stops`, `pfault_stops` | P has a step unless it stopped with an outcome, and a Fault ends it as undefined |
| `timed`, `stopped_seen`, `bare_sees` | P knows the count of A, a stopped P is seen as A stopped with the same outcome, and a store without a buffer begins the relation |

What P says the platform of A says is `pol`: `reply_at E` while client code
runs and `member_pol` during a member call.

Two steps are not proved, the first and the last of a member call. At the
first, A takes its `Invoke` and P enters the text. It needs that the text ends
well, which the contract of the member function gives. At the last, A comes
through its library program to what `j_back` returns. That is the theorem of
`NativeUnrBufferRuns` for the member function. Both need the `join` of the
kernel.

### What is proved of OrderedTable

The member functions of `OrderedTable` run from their parsed text too, one
operation a step, on a machine of their own. `AuditUnrTable` and
`AuditUnrTableRuns` print the assumptions of what is proved of any table,
`AuditUnrTableKernel` those of what is proved of the tables the kernel
declares, and all are closed. No host runs this machine yet. Nothing here
speaks of a step of client code, and the row `library-primitives` stays open
for the table.

| Module | What it holds | Rests on |
| --- | --- | --- |
| `NativeUnrTableMachine` | The step function `tstep` over the store of the machine of `FrameBuffer`, with what a table needs beyond it: the storage of a node, a comparison the program answers, and the end of what a value owns | `NativeUnrBufferMachine` |
| `NativeUnrTableLibrary` | The constructs `ordered_table.hpp` is written in, as programs of that machine, and a value that holds a table as the owner of its root (`planted`) | `NativeUnrTableMachine` |
| `NativeUnrTableSource` | The parsed member functions turned into those programs (`member_body`, `kernel_table`) | `NativeUnrTableLibrary`, `NativeCxxParser`, `NativeKernelProgram` |
| `NativeUnrTableCode` | Each member function reduced once to its operations, proved equal to its translation and to be what a call of it runs, and the inventory of the members by computation | `NativeUnrTableSource` |
| `NativeUnrTableLogic` | `reach` and `twp`, as for `FrameBuffer`, and `opens` and `otwp` for a member that compares keys | `NativeUnrTableLibrary`, `NativeCxxHeapLogic` |
| `NativeUnrTableTree` | The tree in the storage, the record of a search, the program that makes a row, and the contracts of `empty`, `end`, the constructor of an iterator, `*` and `->` | `NativeUnrTableCode`, `NativeUnrTableLogic`, `NativeKernelOrderedTable` |
| `NativeUnrTableGoals`, `NativeUnrTableGoals2` | The statements of the contracts of the members that change or copy the tree | `NativeUnrTableTree` and the functions on trees of the heap proofs |
| `NativeUnrTableHeights`, `NativeUnrTableRotate`, `NativeUnrTableRebalance` | `height`, `refresh`, `balance`, the two rotations and `rebalance` | `NativeUnrTableGoals`, and each on the one before it |
| `NativeUnrTableDelete` | The end of the owner of a tree | `NativeUnrTableGoals` |
| `NativeUnrTableDetach`, `NativeUnrTableRemove` | `detach_first` and `remove` | `NativeUnrTableRebalance`, `NativeUnrTableDelete` |
| `NativeUnrTableClone` | The constructor of a node in a copy, `clone`, and the copy constructor of a table | `NativeUnrTableGoals2`, `NativeUnrTableHeights`, `NativeUnrTableDelete` |
| `NativeUnrTableRead` | `==` of iterators, `begin`, `++` and `find` | `NativeUnrTableTree` |
| `NativeUnrTableInsert` | `insert`, with the constructor of a node | `NativeUnrTableRead`, `NativeUnrTableRebalance` |
| `NativeUnrTableMembers` | `try_emplace`, `emplace`, `operator[]` and `erase` | `NativeUnrTableInsert`, `NativeUnrTableRemove` |
| `NativeUnrTableNames` | The names of the storage are apart in every run of this machine and of the machine of `FrameBuffer` | `NativeUnrTableLogic`, `NativeUnrBufferLogic` |
| `NativeUnrTableBound` | The height of a table whose keys are distinct integers of at most 32 bits | `NativeOrderedBalance` |
| `NativeUnrTableRank` | The rank at which a search under `std::less` ends | `NativeUnrTableInsert` |
| `NativeUnrTablePosition` | That this is the position the library of `source_host` finds | `NativeUnrTableRank`, `NativeUnrLibrary` |
| `NativeUnrTableValues` | Keys and mapped values that hold no table: what a copy asks for, what a move leaves, and that their end frees no node | `NativeUnrTableTree` |
| `NativeUnrTableStored` | The tables of the kernel: their types, the premises of the contracts on their rows, and the copy of an `Expression` | `NativeUnrTableValues`, `NativeUnrTableBound`, `NativeUnrTableRank`, `NativeUnrTableClone` |
| `NativeUnrTableEnds` | The end of each of them | `NativeUnrTableStored`, `NativeUnrTableDelete` |
| `NativeUnrTableSites` | Each call of the kernel on a table under `std::less`, from the text to its end | `NativeUnrTableStored`, `NativeUnrTableMembers`, `NativeUnrTableNames` |
| `NativeUnrTableParked` | The rows of the calls under `TypedTermOrder`, from the point where the member hands the run over | `NativeUnrTableSites` |
| `NativeUnrTableSearch` | The walk of the text as a search of `source_host`, and a platform that directs it | `NativeUnrTableTree`, `NativeUnrLibrary`, `NativeCxxDirected` |
| `NativeUnrTableAgreement` | The uses under `std::less` and the uses that only read, against the operations of the library | `NativeUnrTableSites`, `NativeUnrTablePosition`, `NativeUnrTableSearch` |
| `NativeUnrTableCompared` | The uses under `TypedTermOrder` against the operations of the library | `NativeUnrTableParked`, `NativeUnrTableEnds`, `NativeUnrTableAgreement` |
| `NativeCxxTyping` | Every expression of an elaborated program with its type and its place, as a list | `NativeCxxElaboration` |
| `NativeUnrTableUses` | What the text of the kernel does with its tables, by computation | `NativeCxxTyping`, `NativeUnrTableCompared` |
| `NativeUnrTableSurvey` | [Where the text enters a member](#where-the-text-meets-a-class-a-host-runs) of the table, against its types | `NativeUnrTableUses`, `NativeUnrRun` |

The third column is again the order in which the modules are built.
`NativeUnrTablePosition` and `NativeUnrTableSearch` rest on the library of
`source_host`, and with them `NativeUnrTableAgreement`,
`NativeUnrTableCompared` and `NativeUnrTableUses`; `NativeUnrTableSurvey` rests on
its text. A change to `NativeUnrMachine` or `NativeUnrLibrary` reaches no other
module of the table.

There is one store and one allocator. A node of a table is a cell of the
storage the elements of a buffer lie in, and both texts take the names of new
cells from one counter. The node is the object the heap proofs write
(`NativeKernelOrderedTable.node`), a `std::unique_ptr` to it names its cell,
and the tree is `nodes_in` read over that storage. So the facts the heap proofs
have about trees serve here as they are.

A contract holds for every platform and every store in which the table is
represented: its root owns a balanced tree, each node lies in a cell of its
own, and the heights and the parents recorded in the nodes are right. The
contract says that the run of the member function ends and has no Fault. It
gives the record of the run and the store at the end, in which everything the
member function does not name is as it was.

* `empty`, `begin`, `end`, `find`, `++`, `*`, `->` and `==` of iterators write
  nothing outside their own objects and ask the allocator for nothing.
* `erase` leaves the rows without the one it found, on a tree that is balanced
  again and has one cell less. Where it finds none, or where a comparison
  throws, the storage is as it was.
* The copy of a table asks for one row for each node, in the order in which the
  nodes are made, and is the same tree on new cells. Where a request is
  refused, every node made before it is gone again.
* `try_emplace`, `emplace` and `operator[]` ask for one row, after the search
  and only where the key is not there.

A member that compares keys is stated for every answer. Where a class of the
program orders the table, the comparison is client code and the machine waits
at it. `opens` then says that the statement holds after every answer, whatever
client code did to its own part of the store in the meantime, and where the
comparison throws (`opens_next`). Under `std::less` the comparison reads two
integers and is no step of client code, and the run goes to its end with the
answers of the integers (`opens_natural`). In both cases each comparison is on
record with what the two keys were. `descent` is the record of a search that
came to its end: it names the rank it reached and the node it found, or none.
On rows in the order of their keys the rank is where the key belongs
(`descent_natural`), and it is the position `NativeUnrLibrary.position` finds,
with the same answer (`descent_position`).

A member that may put a row into the table goes on in one of four ways
(`puts`): the key is there, a comparison threw, the storage of the row was
refused, or the row is about to be made. In the last the run stands at the
program that makes the row from the arguments (`row_of`), and the caller is
given the way from every end of that program to the end of the member
(`ascends`). At that end the table has the row at the rank of the search, on a
tree that is balanced again, or making the row threw and the table is as it
was. The run is handed over there because the row is made from objects of
client code: a copy may ask for storage, a move changes its source, and either
may throw. `ascends_row` is the rule that takes the way, and
`subscript_natural` closes one member with it, `operator[]` under `std::less`.

The members that change or copy a table have premises beyond its
representation.

* The names of the storage are apart and below the next name (`numbered`).
  The machine gives back the first cell of a name, so a second cell of that
  name would still be there after the node has gone (`remove_goal_holds`).
  Every step of this machine and of the machine of `FrameBuffer` keeps the
  premise (`numbered_step`, `numbered_bstep`), because the two share the
  storage, and so do a comparison and a write through a reference
  (`numbered_client`, `numbered_assign`). It holds before the first request
  (`numbered_none`).
* The tree is lower than 2^28, which keeps every height within `int`. That is
  proved for keys that are distinct integers of at most 32 bits
  (`natural_depth`). For a table that the program orders it is a premise about
  the run.
* Under `std::less` the keys are integers of one kind.
* The end of a key or of a mapped value frees no node (`inert`). For a copy of
  the table, the copies of its keys and mapped values ask for nothing
  (`plain_rows`).

The kernel declares six tables. `coefficients` in `certificate.cpp`, the
`terms` of an `Expression` and `ranges_` are under `std::less`; `variables_`,
`divisions_` and `values_` are under `TypedTermOrder`. `NativeUnrTableStored`
proves these premises of the rows that the proofs about `linear.cpp` write the
state of the `Builder` with.

* Under `std::less` the keys are 32-bit integers, so they are of one kind
  (`indexed_kinded`) and bound the height (`indexed_depth`). Under
  `TypedTermOrder` the bound follows from a count of at most 2^62 rows
  (`compared_depth`). Nothing in the text bounds that count, so it stays a
  premise about the run.
* The rows are `inert` in every table but `values_` (`terms_inert`,
  `ranges_inert`, `variables_inert`, `divisions_inert`), and `plain_rows` holds
  of `terms` (`terms_plain`), the one table the kernel copies.
* A row of `values_` holds an `Expression`, and with it a table. `inert` is
  false of it (`value_row_owns`), so the contracts that ask for `inert` say
  nothing about `values_`. The kernel erases no row of it and does not copy it.
  Its end has a theorem of its own: `values_end` frees the nodes of the table
  and of the tables in its rows, where no cell belongs to two of them. The
  empty table has that, and every put keeps it (`owned_empty`, `owned_put`).

Every call the kernel makes of a table has a theorem that takes it to its end,
with nothing left for a host to say of the row. Under `std::less` it is one
contract (`put_holds`, `find_natural`, `erase_natural`). Under
`TypedTermOrder` it starts where the member hands the run over, with the row
that the call makes: `variables_parked` moves the key and copies the index,
`divisions_parked` moves the key out of the temporary, and `values_parked`
copies the key and the `Expression`. The copy of an `Expression` runs the copy
constructor of its table and leaves no node where a request is refused
(`expression_copied`). After the table an `Expression` has one member, an
integer, so no later part of the copy can fail.

Each use is compared with the operation `source_host` runs for it. The library
keeps a table as the rows of a map in a place of client code. Where the map has
the rows of the tree in their order, the text and the library come to such a
state again, with the same outcome, the same requests at the same times, and
answers that stand for the element of the same rank (`agrees`, `handed`).

* `NativeUnrTableAgreement` proves it under `std::less`, for the uses that only
  read, whatever orders the table, and for the assignment through the reference
  that `operator[]` returns (`mapped_write_agrees`). The two differ there in
  two places, and neither shows in the kernel. `map_emplace` makes the key and
  the mapped value before it asks for the storage of the row, and the text asks
  first; making a row of these tables asks for nothing and cannot throw.
  `map_erase` returns the number of the rows it took out, where the text
  returns a `bool`; no use in the kernel reads the answer (`erase_unread`).
* `NativeUnrTableCompared` proves it under `TypedTermOrder`. The comparisons of
  the text are questions of the library's search (`descent_walks`). A library
  that hears them with the same answers ends its search at the same rank, or by
  the same exception (`compared_find_agrees`, `compared_put_follows`,
  `compared_put_fails`). Where no comparison itself depends on the numbers that
  name the questions, some platform lets it hear them all, and no more once the
  row is made (`heard_somewhere`). From the storage of the row on the two put
  the same row (`variables_put_agrees`, `divisions_put_agrees`,
  `values_put_agrees`). `expression_copy_agrees` is the copy of an
  `Expression`, one in a row of `values_` included. The library asks for the
  storage of a copy at once and the text for one need after the other, with the
  same answer.

The search of the library moves the clock with each digit it reads, and the
text reads none. A host that runs the text has to move its clock with the
library's at a comparison, where the contracts leave the part of client code
open.

That the kernel uses its tables in no other way is computed over its elaborated
text (`NativeUnrTableUses`). `NativeCxxTyping` types every expression outside
the two containers once more, with the rules of the elaboration, and lists it;
the list leaves none out (`text_complete`).

* A table is the object of one of the eight members or the range of a `for`,
  and nothing else (`tables_used`). Each of these uses has the form a theorem
  above is about (`calls_agree`).
* Of the classes of the kernel, `Expression` and `Builder` have a table in them
  (`holders_closed`). Of all objects with one in them, and a `std::expected` of
  an `Expression` is one, only an `Expression` is taken as a whole
  (`holders_taken`), no range hands one out by value (`elements_plain`), and a
  `Builder` is a local object (`builder_local`).
* The functions that `TypedTermOrder` reaches write only to objects they
  declare, and have no table among their values (`order_closed`,
  `order_writes`, `order_plain`). So a comparison leaves the key, the mapped
  value and the table of the call as they are.
* No `std::map` of the kernel has the order, the key type and the mapped type
  of a table (`maps_apart`), and no `std::unique_ptr` and no `Box` owns a
  pointer (`owners_plain`). By these a value shows whether it is a table or the
  owner of a node.

A change of the kernel that adds another use stops the build at one of these
theorems.

What is not proved:

* A host that runs this machine beside client code and the function of the
  program at a comparison, with the premises of `NativeUnrAnswering` for it.
  What the theorems above ask of the store at a use, that the map has the rows
  of the tree and that no cell belongs to two tables, is an invariant of that
  host.
* The move constructor and the two assignments of a table do not run from their
  text. A table is moved and assigned here as a value is. The kernel moves one
  only with its `Expression` and assigns none (`tables_used`, `holders_taken`).

`valid`, `tree_height` and `invariant` have no program here. The tests of the
header use them, and the kernel does not call them.

### Why the table needs another library map

The lemma asks that A can end as P ends. A library map that finds a key by
reading the rows from the smallest one, as `NativeUnrLibrary.position` does and
as the map of `source_host` did under every order, cannot, for two reasons that
are facts of the two texts.

* `OrderedTable` descends a tree, so it compares the key with rows the scan
  never reads: the root, when the key is in its left subtree.
* A comparison can fail. `TypedTermOrder` calls `compare` (`arithmetic.cpp`),
  which builds two `std::string` values to order two projections, two elements
  or two float operations by their domain or type. Each may ask for storage
  and be refused.

So `find` of the text can end in `std::bad_alloc` at a comparison with the
root, in a state in which a scan compares with other rows only and has no
request to refuse. That run of the text is a permitted resource failure. No
run of a host that scans shows it, and a statement about all platforms of such
a host says nothing about it.

The comparisons also move the time, because the order runs as kernel code. A
map that makes other comparisons is therefore at another time after every
operation, even where both succeed.

The same holds of the one `std::map` of the kernel, `Work::terms` in
`arithmetic.cpp`. Its order, `FactorOrder`, runs `compare` on each pair of
factors. The standard does not say which comparisons a member issues.
libstdc++ asks `comp(row, key)` down its tree and `comp(key, row)` once, and
`try_emplace` then takes the storage of the new row and compares twice more. A
refusal at a comparison the scan does not make is a run a scanning map does
not have, so the assumption that libstdc++ meets the standard does not carry a
theorem about a scanning map to that one.

What closes both is a map that keeps its rows as `source_host` keeps them and
leaves the comparisons to the platform. `NativeCxxMachine.directed` is that
search:

* The platform names the row to compare with the key, which way round, and
  when to stop.
* The search keeps what the answers say of sorted rows as two intervals. It
  returns only when they decide the row, and asks a question of its own when
  the platform names none that is open.
* It hears a bounded number of questions whose answer the earlier ones
  determine, which libstdc++ asks after it has taken storage.

`NativeCxxDirected.wp_find_row` and `wp_again_row` prove the rule of the scan
for it on every platform. On rows sorted by a strict weak order that the
comparison computes it ends at the row the scan ends at, with the store as it
was and no exception but a failed allocation. `NativeKernelMapDirected` states
that rule for each map of the kernel that a comparison of the program orders.
`unsorted_rows_part` shows that sorted rows are needed.

The walk of the table's text is the search of the platform that names the row
of the node the walk stands at (`walk_asks`, `walk_left`, `walk_right`,
`walk_here`, `walk_ends`). `NativeUnrTableSearch.descent_walks` and
`refused_walks` prove it for every walk. The host of the text answers that from
its own tree, which is what `adaptive` is for. A `std::map` that meets the
standard is the search of some platform; that is not proved. The examples of
`NativeCxxDirected` follow both on three rows.

`source_host` searches so where the order of a map is a comparison of the
program (`TypedTermOrder` in `linear.cpp`, `FactorOrder` in `arithmetic.cpp`),
and `kernel_refined` is proved for it:

* `find` and `try_emplace` run the search (`NativeCxxMachine.compared_find`,
  `compared_emplace`; `NativeUnrLibrary` has the same two for the host). The
  proofs about `linear.cpp` and `arithmetic.cpp` that took a run of `position`
  as given take the rule above.
* The comparison gets the two keys where they are: the key of the row as an
  lvalue of the row, the caller's key as it was given. A key given as a
  prvalue is in a cell for the time of the operation.
* `find` copies nothing. `try_emplace` searches first. When the key is there
  it returns the iterator and false, and has neither copied nor moved from the
  key nor obtained the mapped value. When it is not, it asks for the storage
  of the row, takes the key into it, obtains the mapped value, hears the
  comparisons the platform names after that, and stores the map. A failure at
  any of these leaves the map as it was. `refused_at_the_root`,
  `hit_takes_nothing`, `row_refused` and `row_made` show each on three rows.
* The search reads the number of a comparison in binary, one digit at a
  counter (`consult`). `kernel_refined` runs the evaluator on the platform of
  the machine with every turn moved by a factorial, which keeps whether a turn
  is odd and not the turn (`NativeUnrProgram.bits_alike`).

Every question about a row of the map has such a number, and the platforms
that spell it at the counters the search reads next name it (`consult_names`,
`consult_names_none`). A search reads each digit at a counter of its own. So
where no comparison itself depends on the digits, some platform names every
comparison of a whole search and answers the allocator as before
(`NativeUnrTableSearch.search_named`). For the whole run of a host each digit
is a choice of the machine, and a run in which the choices are made on the way
is the run of some platform (`NativeUnrChoices.free_covered`,
`NativeUnrAdequacy.chosen_on_the_way`).

Maps under the natural order of their keys keep `position`; the kernel's are
tables from `std::uint32_t`, whose comparison has no effect and cannot fail.
Two things are not modelled. `operator[]` and erasure by key of a map that a
comparison of the program orders are undefined in the interpreter and a library
fault in `source_host`; the kernel has neither. The machine runs `emplace` of
`std::map` as `try_emplace`, and the kernel has no `emplace` of a map.

The one call that was written `emplace`, in `Reader::read`, says `try_emplace`
now, and nothing else changed with it. The map is empty there, because the
function declares it empty and no path from the declaration to the call fills
it. Up to the call the two forms are one text, so the list's array, the
vector's buffer, the copy of the term and the mapped value are made alike. In
an empty map neither form compares anything: libc++ 22 runs both through
`__emplace_unique`, libstdc++ 13 writes `emplace` of a key and a value as it
writes `try_emplace`, and each asks for one row, moves the key into it, which
cannot throw, and links it. A probe that logged each request, release and
comparison, undisturbed and with each request refused, found the same events in
28 pairs of runs with clang and libc++ and with g++ 13.3 and libstdc++.

### What is proved of the special members

The abstract machine copies, moves and ends a whole value in one step, and a
Box holds its object there. `NativeUnrSpecialLibrary` writes the same as C++
says it, member by member in the order of declaration, over objects in cells: a
Box holds the address of the cell where its object lies.
`NativeUnrSpecialSource` reads the special members that Box, Acceptance,
Context and OrderedTable write themselves from `box.hpp`, `check.hpp`,
`context.hpp` and `ordered_table.hpp`, and `kernel_special` runs them.

`NativeUnrSpecialGoals.stands` relates a value of the abstract machine to an
object in cells and the cells that object owns, and `NativeUnrSpecialValues.lies`
is the same relation with the induction the proofs go by (`stands_lies`,
`lies_stands`). On every platform:

| Operation | Theorem | What it says |
| --- | --- | --- |
| `get`, `*`, `->` and `get_if` of a Box | `NativeUnrSpecialCopy.access_goal_holds` | The object, or the exception of an empty Box. Nothing is asked and nothing changes. |
| Copy | `NativeUnrSpecialCopy.clone_goal_holds`, `copy_goal_holds` | The copy asks for what the abstract copy asks for, in the same order. It has cells of its own, and where a request is refused the storage is as it was. |
| Move into a new object | `NativeUnrSpecialMove.take_goal_holds` | The new object is the old one, and the source keeps what the text of its class leaves, or the standard and libstdc++ for a type of the library. |
| What a move leaves | `NativeUnrSpecialValues.left_goal_holds` | It stands for what the abstract machine leaves, and owns no cell. |
| Move assignment | `NativeUnrSpecialGive.give_goal_holds`, `settle_goal_holds` | From a temporary, and from an object that is not in the target nor the target in it: the target holds the source, and the cells the target owned are given back. |
| Assignment to itself | `NativeUnrSpecialGive.self_goal_holds` | Nothing is asked and nothing changes, for a copy and for a move. |
| End | `NativeUnrSpecialEnd.end_goal_holds` | The cells the object owns are given back, and no others. |
| Comparison of two values | `NativeUnrSpecialValues.compared_goal_holds` | The comparison of the abstract machine is the comparison member by member that says why it stops. |

`NativeUnrSpecialCode.table_called` carries the contracts of the members of a
table over to this machine.

### What is proved of a Context inside a container

A caller can extend a Context in a vector, an optional or an owning pointer.
`NativeUnrInPlace.define_at` checks the generation before opening the private
field at the same cell and path. On growth only the vector gets a fresh name.
`versioned_commit` gives both writes through the original receiver.
`NativeUnrInPlaceHost.versioned_source` covers the orders and failures of
`source_host`. An incomplete Definition keeps its refusal priority
(`NativeUnrInPlaceGap.define_gap_refines`).

`NativeKernelLent.lent` uses an automatic object instead. Both routes
participate in `NativeUnrCallerHistory.fresh_after_calls`. The proofs for
the automatic object also cover calls of `check`.

* `NativeKernelLentDefine.lent_define_refines` and `lent_define_terminates`:
  `define` ends, and it leaves the extended Context at the caller's place and
  the rest of the store as it was, or the Context as it was.
  `lent_define_builds`: what it leaves was built by `define`, so the next call
  has its premises.
* `NativeKernelLentCheck.lent_check_exact`, `lent_check_sound` and
  `lent_check_terminates`: `check` ends as it does for a Context of its own, and
  what it publishes holds in every model of the definitions.
* `NativeKernelLentPlaces.definitions_end`: every place into the definitions
  that was found before the call reads nothing after it, as the references and
  iterators of a vector that has grown are invalid in C++.
  `apart_reads_as_before` and `holders_stay` say what stays.
* `NativeKernelLentCallers.lent_middle_lendable` and
  `lent_middle_revision_is_new`: a call in the middle of a caller's run has the
  premises of these theorems, and the revision it issues is new.
* `NativeUnrLent.loan_begins` and `check_loan_begins`: the call inside is a
  start of the host, so `kernel_refined` speaks of it.

`NativeKernelLentWitnesses.callers_run` computes twelve callers written in C++.
Those that extend a Context in a container have no run without `lent` and the
one of C++ with it, and the two that read what C++ has ended have none either
way.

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
  the two successor offsets 0x228 and 0x36c from the four depth bytes.
* `NativeUnrArmDiagnostic` reaches the unrelocated allocator call with 56
  bytes. `request_policy` makes the string growth assumptions explicit.
  `diagnostic_failure` proves a modeled refusal and balanced unwind.
* `NativeUnrArmStores` replays the success stores from 0x374 to 0x838,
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
`AuditUnrHistory`, `AuditUnrDiagnostic`, `AuditUnrArmStores`,
`AuditUnrAdaptive`, `AuditUnrAnswering`, `AuditDirected`, `AuditUnrBuffer`,
`AuditUnrBufferRuns`, `AuditUnrBufferEndpoint`, `AuditUnrTable`,
`AuditUnrTableRuns`,
`AuditUnrTableKernel`, `AuditUnrSpecial`, `AuditLent`, `AuditUnrOpaque`,
`AuditUnrMarks`, `AuditUnrNesting`, `AuditUnrStopped`,
`AuditAddressSpace` and `AuditMembers`. New statements are reviewed through the
ordinary lock process. The full formal, native, replay and completion gates on a
recorded release commit are still required.
