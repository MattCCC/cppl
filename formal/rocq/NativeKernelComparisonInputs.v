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
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_value T x y := RVal (enc_of_prop (PEq T x y)).
Definition pred_inputs E sc env M j es T x y :=
  exists a b c, gives M a (enc_ty T) /\ gives M b (enc_of_term x) /\
    gives M c (enc_of_term y) /\ ty_fits T /\ term_fits x /\ term_fits y /\
    supplies E sc env M j es [a;b;c].

Theorem comparison_later : forall E sc env M j es T x y,
  below j M -> pred_inputs E sc env M j es T x y ->
  let us := fact_args E sc env es in
  let Q := eq (comparison_value T x y) in
  forall n, j <= n ->
  pure (recursive_source E sc env comparison_id es) M n Q only_allocation /\
  all_orders us (kernel E comparison_id) (returns M n Q)
    (returns M n only_allocation) (State M n).
Proof.
  intros * B (a & b & c & A & X & Y & Fit & Left & Right & Args) us Q n Le.
  assert (Body : factory_units E M j comparison_id [a;b;c] (comparison_value T x y)).
  { factory_body.
    all: apply yields_factory; [exact B|]; intros m Fresh;
      apply proposition_equality_spec; auto; reflexivity. }
  split.
  - exact (proj2 (proj2 (factory_supplies _ _ _ _ _ _ _ _ _ Args Body)) n Le).
  - exact (proj2 (factory_orders E sc env M j es [a;b;c] comparison_id _ Args (proj1 Body) n Le)).
Qed.

Theorem comparison_orders : forall E sc env M j es T x y,
  below j M -> pred_inputs E sc env M j es T x y ->
  let us := fact_args E sc env es in
  let Q := eq (comparison_value T x y) in
  pure (recursive_source E sc env comparison_id es) M j Q only_allocation /\
  all_orders us (kernel E comparison_id) (returns M j Q)
    (returns M j only_allocation) (State M j).
Proof.
  intros * B Args us Q. exact (comparison_later E sc env M j es T x y B Args j (le_n j)).
Qed.

Definition comparison_frame env M p op w s x y :=
  primitive_pair env M p op w s x y /\ fits_width w /\ term_fits x /\ term_fits y.

Lemma direct_inputs : forall E sc env M j p op w s x y,
  predicate_scope sc -> comparison_frame env M p op w s x y ->
  pred_inputs E sc env M j pred_direct (TInt w s) x y.
Proof.
  intros * Scope [Obj [Width [X Y]]].
  pose proof (proj2 (primitive_fields env M p op w s x y Obj)) as Vec.
  pose proof (proj2 (primitive_names_read E sc env M p op w s x y Obj)) as Name.
  destruct (pair_place E sc env M _ _ _ _ _ Name Vec false) as [a [Left [_ ReadLeft]]].
  destruct (pair_place E sc env M _ _ _ _ _ Name Vec true) as [b [Right [_ ReadRight]]].
  exists (RVal (enc_ty (TInt w s))),(RLoc a),(RLoc b).
  split;[reflexivity|]. split;[exact Left|]. split;[exact Right|].
  split;[exact Width|]. split;[exact X|]. split;[exact Y|].
  constructor;[|constructor;[|constructor;[|constructor]]].
  - exact (named_value_supply E sc env M j (type_expr (prim_field "type")) _
      (primitive_type_read E sc env M p op w s x y Scope Obj) eq_refl).
  - exact (named_value_supply E sc env M j _ _ ReadLeft eq_refl).
  - exact (named_value_supply E sc env M j _ _ ReadRight eq_refl).
Qed.
