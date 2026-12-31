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
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations
  NativeKernelHalfSpacing NativeKernelStickyBit NativeKernelRecursiveExits.
From CppL Require Import NativeKernelRneOrders NativeKernelPairReplay
  NativeKernelSubscriptOperands NativeKernelRneExact.
From CppL Require FloatCell FloatRound.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition rne_body id f := vector_body id f ++ rounding_site id f.
Definition rne_ready id f p env st :=
  vector_ready id f p env st \/ (In p (rounding_site id f) /\
    exists n k s, rounding_locals env (memory st) n k s).

Lemma rne_member : forall id f p env st, rne_ready id f p env st -> In p (rne_body id f).
Proof.
  intros * [R|[R _]];apply in_or_app;[left;exact (vector_in_body _ _ _ _ _ R)|now right].
Qed.

Lemma rne_split : forall id f, Permutation (body_sites f)
  (rne_body id f ++ class_body id f ++ after_rounding id f).
Proof.
  intros id f. transitivity (vector_body id f ++ class_body id f ++ after_vectors id f).
  - exact (vector_split id f).
  - unfold rne_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (class_body id f ++ rounding_site id f ++ after_rounding id f).
    + apply Permutation_app_head. exact (split_rounding id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem rne_partition : Permutation direct_calls
    (by_function (fun id f => rne_body id f ++ class_body id f) ++ by_function after_rounding).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (rne_split id f). Qed.

Theorem rne_totals :
  (length direct_calls,length (by_function rne_body),length (by_function class_body),
    length (by_function after_rounding)) = (965,850,99,16).
Proof. vm_compute. reflexivity. Qed.

Theorem rne_sites_return : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> rne_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[Site (n & k & s & Locals)]] Src.
  - exact (vector_result id f i es Owner E env M j t v B X Src).
  - destruct (rounding_match id f i es Owner Site) as [-> [-> Scope]].
    exact (rne_replay E (scope_of f) env M j n k s B Scope Locals t v
      (proj2 (same_tail_ends _ _ _ _ (rne_agreement E (scope_of f) env M j n k s B Scope Locals) _) Src)).
Qed.
