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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition scaled_id : positive := ltac:(function_number "kernel/src/linear.cpp" "Builder::scaled" 0).
Definition scale_test := ECall (EMember (EArrow (EId "lhs" []) "terms") "empty") [].
Definition constant_expr x := EArrow (EId x []) "constant".
Definition factor_expr := ECond scale_test (constant_expr "lhs") (constant_expr "rhs").
Definition varying_expr := EUn UDeref (EId "varying" []).
Definition scale_args := [varying_expr;factor_expr].
Definition scale_sites id f := filter (calling scaled_id) (after_predicate id f).
Definition after_scale id f := filter (fun p => negb (calling scaled_id p)) (after_predicate id f).

Lemma split_scale : forall id f, Permutation (after_predicate id f)
  (scale_sites id f ++ after_scale id f).
Proof. intros. exact (separate_sites (calling scaled_id) (after_predicate id f)). Qed.

Theorem scale_code : by_function scale_sites = [(scaled_id,scale_args)].
Proof. vm_compute. reflexivity. Qed.

Theorem scale_owner : owner_sizes (fun _ => scale_sites) = [("Builder::unbounded",1)].
Proof. vm_compute. reflexivity. Qed.

Lemma scale_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (scale_sites id f) -> i = scaled_id /\ es = scale_args.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function scale_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite scale_code in Member. destruct Member as [H|[]]. injection H as <- <-. auto.
Qed.

Definition expression_result := RExp (RClass C_Expression) (RClass C_CoreError).
Definition scale_names env l r :=
  assoc "lhs" env = Some (BObj expression_result l) /\
  assoc "rhs" env = Some (BObj expression_result r).

Lemma constant_type : forall sc env x p, x <> "std::is_same_v" ->
  assoc x env = Some (BObj expression_result p) ->
  static_type kernel_names kernel_global kernel_tables sc env (constant_expr x) = Some (RInt (KI 128)).
Proof.
  intros * Ne Name. unfold constant_expr. cbn [static_type]. rewrite Name,(proj2 (String.eqb_neq _ _) Ne). reflexivity.
Qed.
