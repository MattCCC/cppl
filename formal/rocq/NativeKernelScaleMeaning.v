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
From CppL Require Import NativeKernelScaleResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Scaling may erase arbitrary zero coefficients, including all of them. *)
Lemma linear_drop_zeros : forall sg rows,
  Certificate.linear sg (filter (fun r => negb (Z.eqb (snd r) 0)) rows) =
  Certificate.linear sg rows.
Proof.
  intros sg rows. unfold Certificate.linear.
  induction rows as [|[a c] rows IH];[reflexivity|].
  cbn [filter snd]. destruct (Z.eqb c 0) eqn:C;cbn [negb fold_right fst snd].
  - apply Z.eqb_eq in C. rewrite IH,C. reflexivity.
  - now rewrite IH.
Qed.

Lemma product_coeff : forall rows terms k m i,
  coeff (product_rows rows terms k m) i =
  (coeff (if empty_side rows then terms else rows) i * multiplier rows k m)%Z.
Proof.
  intros. unfold product_rows. rewrite coeff_filter, NativeKernelLinearConstraints.coeff_scaled.
  reflexivity.
Qed.

Lemma product_increasing : forall rows terms k m,
  increasing rows -> increasing terms -> increasing (product_rows rows terms k m).
Proof.
  intros * A B. unfold product_rows. apply increasing_scale. now destruct (empty_side rows).
Qed.

Lemma product_nonzero : forall rows terms k m a c,
  In (a,c) (product_rows rows terms k m) -> c <> 0%Z.
Proof.
  intros * H. apply filter_In in H as [_ H]. apply Z.eqb_neq. apply negb_true_iff in H. exact H.
Qed.

Theorem product_value : forall sg rows terms k m p q v,
  choose_varying rows terms p q = Some v ->
  Linear.eval_e sg (Linear.mkE (product_rows rows terms k m) (k * m)) =
  (Linear.eval_e sg (Linear.mkE rows k) * Linear.eval_e sg (Linear.mkE terms m))%Z.
Proof.
  intros * Ch. unfold Linear.eval_e. cbn [Linear.eterms Linear.econst].
  unfold product_rows. rewrite linear_drop_zeros, Linear.linear_scale.
  destruct rows as [|a rows];[|destruct terms as [|b terms];[|discriminate]].
  all: cbn [multiplier empty_side]; change (Certificate.linear sg []) with 0%Z; ring.
Qed.
