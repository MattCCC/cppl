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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition scale_context env M l r p q rows k terms m :=
  scale_names env l r /\ payload_at M l p rows k /\ payload_at M r q terms m.
Definition varying_local env M v :=
  exists a, cell_named env "varying" a /\ fetch M a = Some (VPtr (Some v)).
Definition scale_bindings env M v f :=
  varying_local env M v /\
  exists l r p q rows k terms m,
    scale_context env M l r p q rows k terms m /\
    choose_varying rows terms p q = Some v /\ factor_place rows p q = f.

Definition scale_values v f := [RLoc v; RLoc (member f F_constant)].

Lemma scale_reads : forall E sc env M v f, scale_bindings env M v f ->
  named_argument E sc env M varying_expr (RLoc v) /\
  named_argument E sc env M factor_expr (RLoc (member f F_constant)).
Proof.
  intros * [(a & Name & Ptr) (l & r & p & q & rows & k & terms & m & [Names [L R]] & _ & <-)].
  split.
  - exact (named_pointee E sc env M "varying" a v ltac:(discriminate) Name Ptr).
  - exact (selected_factor E sc env M l r p q rows k terms m Names L R).
Qed.

Lemma factor_payload : forall env M v f, scale_bindings env M v f ->
  exists z, fetch M (member f F_constant) = Some (V_wide z).
Proof.
  intros * [_ (l & r & p & q & rows & k & terms & m & [_ [L R]] & _ & <-)].
  unfold factor_place. destruct (empty_side rows).
  - exists k. exact (proj2 (expression_values _ _ _ _ _ L)).
  - exists m. exact (proj2 (expression_values _ _ _ _ _ R)).
Qed.

Lemma scale_parameter : forall E M n q z, fetch M q = Some (V_wide z) ->
  forall d, into E kernel_layout (RInt (KI 128)) (RLoc q) d (State M n) =
    Some (Returned (State M n) (V_wide (convert (KI 128) z))).
Proof.
  intros * Fetch d. cbv beta iota zeta delta [into chain obtain load memory]. now rewrite Fetch.
Qed.

Lemma scale_delivery : forall E M n v f z, fetch M (member f F_constant) = Some (V_wide z) ->
  same_tail (State M n) (kernel E scaled_id (scale_values v f))
    (kernel E scaled_id [RLoc v; RVal (V_wide (convert (KI 128) z))]).
Proof.
  intros * Fetch. exists 1. intros [|d] Large;[lia|].
  unfold kernel. cbn [kernel_at]. unfold scale_values.
  generalize (kernel_at E d) as call. intros call.
  let body := eval lazy -[exec_stmt returned ret chain into bind_reference with_cell quiet kernel_layout
      kernel_tables kernel_global] in (fun a b => kernel_body E call scaled_id [a;b]) in
    change (body (RLoc v) (RLoc (member f F_constant)) (S d) (State M n) =
            body (RLoc v) (RVal (V_wide (convert (KI 128) z))) (S d) (State M n)).
  cbv beta iota zeta delta [bind_reference chain peek memory].
  destruct (fetch M v) as [obj|] eqn:Peek; [|reflexivity].
  cbv beta iota zeta.
  lazymatch goal with
  | |- (if ?b then _ else _) _ _ = _ => destruct b; [|reflexivity]
  | _ => idtac
  end.
  rewrite (scale_parameter E M n _ z Fetch).
  assert (Fixed : forall d, into E kernel_layout (RInt (KI 128))
    (RVal (V_wide (convert (KI 128) z))) d (State M n) =
    Some (Returned (State M n) (V_wide (convert (KI 128) z)))).
  { intros h. change (Some (Returned (State M n) (V_wide (convert (KI 128) (convert (KI 128) z)))) =
      Some (Returned (State M n) (V_wide (convert (KI 128) z)))).
    now rewrite NativeCxxUnits.convert_idem. }
  now rewrite Fixed.
Qed.

Theorem scaled_execution : forall E sc env M j v f,
  scale_bindings env M v f ->
  forall o, let st := State M j in let st' := State M (S j) in
    (ends (recursive_source E sc env scaled_id scale_args) st o <->
      ends (kernel E scaled_id (scale_values v f)) st' o) /\
    forall order run, arranged rv (fact_args E sc env scale_args) order run ->
      (ends (run (kernel E scaled_id)) st' o <->
       ends (kernel E scaled_id (scale_values v f)) st' o).
Proof.
  intros * Bind o st st'.
  destruct (scale_reads E sc env M v f Bind) as [[_ Left] [_ Right]].
  assert (U : ends (act (fact_arg E sc env varying_expr)) st' (Returned st' (RLoc v)))
    by (exists 0;intros;apply Left).
  assert (V : ends (act (fact_arg E sc env factor_expr)) st' (Returned st' (RLoc (member f F_constant))))
    by (exists 0;intros;apply Right).
  split.
  - destruct (factor_payload env M v f Bind) as [z Fetch].
    unfold st', st. rewrite (same_tail_ends _ _ _ _ (scale_delivery E M (S j) v f z Fetch)).
    refine (clean_source rv E
      (value_unit E kernel_layout (fact_arg E sc env varying_expr) NativeCxxUnits.ByReference)
      (value_unit E kernel_layout (fact_arg E sc env factor_expr) (NativeCxxUnits.ByValue (RInt (KI 128))))
      st (RLoc v) (RVal (V_wide (convert (KI 128) z))) (conj eq_refl eq_refl) (conj eq_refl eq_refl)
      _ _ (kernel E scaled_id) o).
    + exists 0. intros. rewrite <- reference_action. apply Left.
    + exists 0. intros. cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1.
      rewrite Right. cbv beta iota zeta delta [NativeCxxUnits.settle chain].
      now rewrite (scale_parameter E M (S j) _ z Fetch).
  - intros order run Plan. exact (read_then_act rv (fact_arg E sc env varying_expr)
      (fact_arg E sc env factor_expr) order run Plan st' st' (RLoc v) (RLoc (member f F_constant))
      U V U (kernel E scaled_id) o).
Qed.

Theorem scale_replay : forall E sc env M j v f, scale_bindings env M v f ->
  forall o, ends (recursive_source E sc env scaled_id scale_args) (State M j) o ->
  let us := fact_args E sc env scale_args in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E scaled_id)) (State M (S j)) o.
Proof.
  intros * Bind o End us order Perm. split;[now apply every_order|].
  intros run Plan. destruct (scaled_execution E sc env M j v f Bind o) as [Source Orders].
  exact (proj2 (Orders _ _ Plan) (proj1 Source End)).
Qed.
