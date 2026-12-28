From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
From CppL Require Import NativeKernelQuantifierAction NativeKernelSpendingOrders NativeKernelSpendingTrials.
From CppL Require Import NativeKernelQuantifierReplay.
From CppL Require Import NativeKernelQuantifierFinish NativeKernelPredicateRuns.
From CppL Require Import NativeKernelQuantifierFrame.
From CppL Require Import NativeKernelQuantifierScope NativeKernelQuantifierPartition NativeKernelMaskedExact NativeKernelInnerReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma quant_inner_raw : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  forall order run, arranged rv (fact_args E sc env (quant_tail triple)) order run ->
  forall d, let st := State (quant_heap M i g P) j in
    run (kernel E (quant_inner triple)) d st =
      call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
        (kernel E) sc env None (quant_inner triple) (quant_tail triple) d st.
Proof.
  intros * Resolve Local order run Plan d st.
  destruct (inner_exact_now E sc env M j a i g w s P triple Resolve Local order run Plan
    (kernel E (quant_inner triple)) d) as [Same _].
  symmetry. exact Same.
Qed.

Lemma quant_inner_exact : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  forall order run, arranged rv (quant_units "p" E sc env triple) order run ->
  forall d, run (kernel E (quant_inner triple)) d (State (quant_heap M i g P) (S j)) =
      act (fact_arg E sc env (quant_action triple)) d (State (quant_heap M i g P) j).
Proof.
  intros * Resolve Local order run Plan d.
  rewrite (quant_prepared "p" ltac:(discriminate) E sc env M (S j) a i g w s P triple
    Resolve Local order run Plan).
  symmetry. exact (quant_source_unit "p" ltac:(discriminate) E sc env M j a i g w s P
    triple Resolve Local d).
Qed.

(* The outer call has two operands, so an order of them is one of two. *)
Definition outer_order E sc env (swapped : bool) :=
  if swapped then [fact_arg E sc env moved_inner;fact_arg E sc env quant_type]
  else [fact_arg E sc env quant_type;fact_arg E sc env moved_inner].

Lemma outer_orders : forall E sc env order,
  Permutation order (fact_args E sc env quant_args) <->
  exists swapped, order = outer_order E sc env swapped.
Proof.
  intros. change (fact_args E sc env quant_args) with
    [fact_arg E sc env quant_type;fact_arg E sc env moved_inner]. split.
  - intros Perm. destruct (Permutation_length_2_inv (Permutation_sym Perm)) as [->| ->];
      [now exists false|now exists true].
  - intros [[] ->];[apply perm_swap|apply Permutation_refl].
Qed.

Definition outer_run E sc env (swapped : bool) : evaluation rv :=
  if swapped then fun k => (y <- act (fact_arg E sc env moved_inner) ;
    x <- act (fact_arg E sc env quant_type) ; k [x;y])
  else in_turn false (fact_args E sc env quant_args).

Lemma swapped_pair : forall u v,
  arranged rv [u;v] [v;u] (fun k => y <- act v ; x <- act u ; k [x;y]).
Proof. intros u v. exact (choose_argument rv [u] v [] _ _ (source_order rv [u])). Qed.

Lemma outer_arranged : forall E sc env swapped,
  arranged rv (fact_args E sc env quant_args) (outer_order E sc env swapped) (outer_run E sc env swapped).
Proof.
  intros E sc env []; unfold outer_run,outer_order.
  - exact (swapped_pair (fact_arg E sc env quant_type) (fact_arg E sc env moved_inner)).
  - exact (source_order rv (fact_args E sc env quant_args)).
Qed.

(* The block of all2 or all3 with the operands of its first call in one order
   and those of its second in another, which may depend on the place that the
   object of `inner` got. *)
Definition quant_nested E sc env triple (m : exec rv) :=
  exists first inner rest,
    arranged rv (fact_args E sc env (quant_tail triple)) first inner /\
    (forall c, let names := named_env c env in
      exists second outer, arranged rv (fact_args E sc names quant_args) second outer /\
        rest names = outer (kernel E universal_id)) /\
    m = named_statement E env (inner (kernel E (quant_inner triple))) rest.

(* Every order of the first call with every choice of the second is such a
   run. *)
Theorem nested_available : forall E sc env triple first,
  Permutation first (fact_args E sc env (quant_tail triple)) ->
  exists inner, arranged rv (fact_args E sc env (quant_tail triple)) first inner /\
    forall swapped : place -> bool, exists rest,
      (forall c, let names := named_env c env in
        rest names = outer_run E sc names (swapped c) (kernel E universal_id)) /\
      quant_nested E sc env triple (named_statement E env (inner (kernel E (quant_inner triple))) rest).
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [inner A].
  exists inner. split;[exact A|]. intros swapped.
  exists (fun names => match names with
    | (_,BObj _ c) :: _ => outer_run E sc names (swapped c) (kernel E universal_id)
    | _ => undefined end).
  split;[intros c;reflexivity|].
  eexists;eexists;eexists. split;[exact A|]. split;[|reflexivity].
  intros c names. exists (outer_order E sc names (swapped c)),(outer_run E sc names (swapped c)).
  split;[exact (outer_arranged E sc names (swapped c))|reflexivity].
Qed.
