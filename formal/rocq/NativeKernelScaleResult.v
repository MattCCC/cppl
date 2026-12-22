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
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
From CppL Require Import NativeKernelConversionSites NativeKernelTwoEvaluations.
From CppL Require Import NativeKernelLimitClocks.
From CppL Require Import NativeKernelLimitReads NativeKernelSpanArithmetic NativeKernelCleanActions.
From CppL Require Import NativeKernelSpanOrders NativeKernelFloorTotal NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelFloorPlans.
From CppL Require Import NativeKernelLinearState NativeKernelPremiseHeap NativeKernelFloorReplay.
From CppL Require Import NativeKernelOutsideCall.
From CppL Require Import NativeKernelAboveLimit.
From CppL Require Import NativeKernelPredicateSites NativeKernelPredicatePartition NativeKernelPredicateSelection NativeKernelLimitsPartition NativeKernelPredicateLiteral NativeKernelBoxedField NativeKernelConditionUnwind.
From CppL Require Import NativeKernelScaleSites.
From CppL Require Import NativeKernelScaleFields.
From CppL Require Import NativeKernelScaleDecision.
From CppL Require Import NativeKernelVaryingChoice.
From CppL Require Import NativeKernelScaleSyntax NativeKernelScaleArguments.
From CppL Require Import LinearCanonical.
From CppL Require Linear Certificate NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Both operands may be constants. The parser chooses the right payload in
   this case and uses the left constant as the multiplier. *)
Definition multiplier rows (k m : Z) := if empty_side rows then k else m.
Definition product_rows rows terms k m :=
  filter (fun r => negb (Z.eqb (snd r) 0))
    (map (fun r : nat * Z => (fst r, snd r * multiplier rows k m)%Z)
      (if empty_side rows then terms else rows)).
Definition product_post rows k terms m :=
  expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
    (fun e => fst e = product_rows rows terms k m /\
      snd e = (k * m)%Z /\ rows_fit (fst e) /\ fits_wide (snd e)).
Definition scale_fit rows k := rows_fit rows /\ increasing rows /\ fits_wide k.

Lemma scale_callee : forall E M j l r p q rows k terms m v,
  below j M -> payload_at M l p rows k -> payload_at M r q terms m ->
  scale_fit rows k -> scale_fit terms m ->
  choose_varying rows terms p q = Some v ->
  pure (kernel E scaled_id (scale_values v (factor_place rows p q))) M j
    (product_post rows k terms m) only_allocation.
Proof.
  intros * B L R [A [I K]] [C [J F]] Select.
  pose proof (proj2 (expression_values _ _ _ _ _ L)) as X.
  pose proof (proj2 (expression_values _ _ _ _ _ R)) as Y.
  unfold choose_varying in Select. unfold factor_place, product_post, product_rows, multiplier.
  destruct (empty_side rows).
  - injection Select as <-. rewrite (Z.mul_comm k m).
    exact (NativeKernelLinear.scaled_spec E (RLoc q) (RLoc (member p F_constant)) terms m
      (KI 128) k M j B (proj1 (proj2 R)) X C J F K).
  - destruct (empty_side terms);try discriminate. injection Select as <-.
    exact (NativeKernelLinear.scaled_spec E (RLoc p) (RLoc (member q F_constant)) rows k
      (KI 128) m M j B (proj1 (proj2 L)) Y A I K F).
Qed.

Theorem product_orders : forall E sc env M j l r p q rows k terms m v,
  below j M -> scale_context env M l r p q rows k terms m ->
  varying_local env M v -> choose_varying rows terms p q = Some v ->
  scale_fit rows k -> scale_fit terms m ->
  pure (recursive_source E sc env scaled_id scale_args) M j
    (product_post rows k terms m) only_allocation /\
  all_orders (fact_args E sc env scale_args) (kernel E scaled_id)
    (returns M j (product_post rows k terms m)) (returns M j only_allocation) (State M (S j)).
Proof.
  intros * B Context Local Select A C.
  assert (Bind : scale_bindings env M v (factor_place rows p q)).
  { split;[exact Local|]. exists l,r,p,q,rows,k,terms,m. now split;[|split]. }
  destruct (scale_callee E M (S j) l r p q rows k terms m v (below_later j (S j) M B ltac:(lia))
    (proj1 (proj2 Context)) (proj2 (proj2 Context)) A C Select) as [o [End Post]].
  destruct (scaled_execution E sc env M j v _ Bind o) as [Source Orders].
  assert (Weak : match o with Returned t a => returns M j (product_post rows k terms m) t a
    | Raised t e => returns M j only_allocation t e | Undefined | Terminated => False end).
  { destruct o as [t a|t e| |];try contradiction;destruct Post as (H & L & P);
      (split;[exact H|split;[lia|exact P]]). }
  split.
  - exists o. split;[exact (proj2 Source End)|exact Weak].
  - intros order Perm. split;[now apply every_order|].
    intros run Plan. exists o. split;[exact (proj2 (Orders order run Plan) End)|exact Weak].
Qed.
