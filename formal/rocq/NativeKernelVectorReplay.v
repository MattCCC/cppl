From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition vector_context env s (p : site) :=
  if calling (fst compare_input) p then vector_slot env s else
  if calling (fst type_input) p then primitive_slot env s else
  exists a, cell_named env "top" a.

Theorem vector_replay : forall id f p, In (id,f) kernel_functions ->
  In p (vector_calls id f) ->
  forall E env s, vector_context env s p -> call_replayed E f env (snd p) s.
Proof.
  intros * Owner Site E env s.
  destruct (vector_alternatives id f p Owner Site) as [-> | [-> | ->]].
  - exact (representability_reads E f env s).
  - exact (conversion_reads E f env s).
  - intros [a A]. exact (bound_replay E f env s a A).
Qed.

Definition vector_ready id f p env s :=
  division_ready id f p env s \/ (In p (vector_calls id f) /\ vector_context env s p).
Definition vector_body id f := division_body_sites id f ++ vector_calls id f.

Lemma vector_in_body : forall id f p env s, vector_ready id f p env s ->
  In p (vector_body id f).
Proof.
  intros * [H|[H _]]; apply in_or_app; [left;exact (division_member _ _ _ _ _ H)|now right].
Qed.

Theorem vector_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> vector_ready id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) (Returned t v).
Proof.
  intros * Owner E env M n t v B [X|[Site Ctx]] Src.
  - exact (magnitude_result id f i es Owner E env M n t v B X Src).
  - exact (replay_exits E f env es (State M n)
      (vector_replay id f (i,es) Owner Site E env _ Ctx) i t v Src).
Qed.

Lemma vector_split : forall id f, Permutation (body_sites f)
  (vector_body id f ++ class_body id f ++ after_vectors id f).
Proof.
  intros id f. transitivity (division_body_sites id f ++ class_body id f ++ after_division id f).
  - exact (split_magnitudes id f).
  - unfold vector_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (class_body id f ++ vector_calls id f ++ after_vectors id f).
    + apply Permutation_app_head. exact (split_vector_calls id f).
    + apply Permutation_app_swap_app.
Qed.
