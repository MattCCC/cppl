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
From CppL Require Import NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelIntegerFactoryFrame NativeKernelPredicateRuns.
From CppL Require Import NativeCxxParameterCell.
From CppL Require Import NativeKernelScaleFrame NativeKernelScaleMeaning.
From CppL Require Import NativeKernelScaleGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition canonical_product rows k terms m :=
  expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
    (fun e => scale_fit (fst e) (snd e) /\
      (forall i c, In (i,c) (fst e) -> c <> 0%Z) /\
      forall sg, Linear.eval_e sg (Linear.mkE (fst e) (snd e)) =
        (Linear.eval_e sg (Linear.mkE rows k) * Linear.eval_e sg (Linear.mkE terms m))%Z).

Lemma product_success : forall rows k terms m p q v r,
  scale_fit rows k -> scale_fit terms m ->
  choose_varying rows terms p q = Some v ->
  product_post rows k terms m r -> canonical_product rows k terms m r.
Proof.
  intros * [_ [A _]] [_ [D _]] Ch [(e & Val & Rows & K & Fit & Bound)|Bad];[|now right].
  left. exists e. split;[exact Val|]. rewrite Rows,K in *.
  split.
  - split;[exact Fit|]. split;[now apply product_increasing|exact Bound].
  - split;[apply product_nonzero|]. intros sg.
    exact (product_value sg rows terms k m p q v Ch).
Qed.

(* This segment stops at the early return or just after the initializer.
   None means the call was skipped, not a decoded C++ return value. *)
Definition product_segment E sc env (h : environment -> exec rv) : exec (option rv) :=
  chain (act (fact_arg E sc env varying_choice)) (fun init =>
    match init with
    | RVal (VPtr ptr) =>
      with_cell (VPtr ptr) (fun a =>
        let loc := add_varying env a in
        chain (act (fact_arg E sc loc varying_check)) (fun test =>
          match test with
          | RVal (VInt KBool 1%Z) => NativeCxxMachine.ret None
          | RVal (VInt KBool 0%Z) => chain (h loc) (fun r => NativeCxxMachine.ret (Some r))
          | _ => NativeCxxMachine.undefined
          end))
    | _ => NativeCxxMachine.undefined
    end).

Definition segment_post rows k terms m (result : option rv) :=
  match result with
  | None => rows <> [] /\ terms <> []
  | Some r => (rows = [] \/ terms = []) /\ canonical_product rows k terms m r
  end.

Theorem product_segment_safe : forall E sc env M j l r p q rows k terms m (h : environment -> exec rv),
  below j M -> scale_context env M l r p q rows k terms m ->
  scale_fit rows k -> scale_fit terms m ->
  (forall v, choose_varying rows terms p q = Some v ->
    predicate_run E sc (add_varying env (at_cell j)) scaled_id scale_args
      (h (add_varying env (at_cell j)))) ->
  pure (product_segment E sc env h) M j (segment_post rows k terms m) only_allocation.
Proof.
  intros * B C A D Plan.
  destruct (product_decision E sc _ _ _ _ _ _ _ _ _ _ _ B C) as [[_ Init] [[_ Test] Iff]].
  unfold product_segment. apply wp_chain. eapply wp_now;[exact (fun d => Init d j)|].
  apply close_pure_cell. apply wp_chain. eapply wp_now;[exact (fun d => Test d (S j))|].
  destruct (choose_varying rows terms p q) as [v|] eqn:Ch.
  - assert (No : nonlinear_pair rows terms = false).
    { rewrite <- (guard_value rows terms p q),Ch. reflexivity. }
    rewrite No.
    destruct (scale_fresh _ _ _ _ _ _ _ _ _ _ _ (Some v) B C) as [B' [C' [Name Read]]].
    destruct (product_orders E sc _ _ _ _ _ _ _ _ _ _ _ v B' C'
      (ex_intro _ _ (conj Name Read)) Ch A D) as [Source Orders].
    apply wp_chain.
    eapply wp_pure with (P:=product_post rows k terms m) (X:=only_allocation).
    + destruct (Plan v eq_refl) as [Eq|(order & run & Arr & Eq)];rewrite Eq;[exact Source|].
      apply NativeCxxOrderBridge.wp_begun.
      exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Arr)) run Arr).
    + intros n x Ge Post. apply wp_ret. split;[reflexivity|]. split;[exact Ge|]. split.
      * destruct (varying_payload _ _ _ _ _ Ch) as [[L _]|[_ [R _]]];auto.
      * exact (product_success rows k terms m p q v x A D Ch Post).
    + intros n ex Ge X. split;[reflexivity|]. now split.
  - pose proof (proj1 (varying_null _ _ _ _) Ch) as Both.
    rewrite (proj2 Iff Both). apply wp_ret. split;[reflexivity|]. split;[constructor|exact Both].
Qed.
