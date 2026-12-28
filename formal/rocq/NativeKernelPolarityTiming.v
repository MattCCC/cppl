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
From CppL Require Import NativeKernelComparisonInputs.
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
From CppL Require Import NativeKernelNegativeEquality NativeKernelCondition.
From CppL Require Import NativeKernelPredicateDispatch NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelLiteralClock NativeKernelBoundReader NativeKernelComparisonReaders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition last_inputs E sc env :=
  [fact_arg E sc env bool_name;fact_arg E sc env positive_choice].

Lemma raw_conditional_source : forall E sc env,
  assoc "kBoolean" env = None -> forall st,
  exists order run, arranged rv (last_inputs E sc env) order run /\ forall d,
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env None
    literal_id [bool_name;positive_choice] d st =
  run (kernel E literal_id) d (NativeCxxOrderBridge.begun (last_inputs E sc env) st).
Proof.
  intros * Clear st.
  destruct (NativeCxxOrderBridge.operands_arranged rv E (last_inputs E sc env) (kernel E literal_id) st
    eq_refl) as (order & run & Plan & Same).
  exists order, run. split; [exact Plan|]. intros d.
  unfold call_with_modes, call_roles. cbn [argument_units]. unfold bool_name. cbn [roles_in drops_self]. rewrite Clear.
  exact (Same d).
Qed.

Definition last_units E sc env :=
  [value_unit E kernel_layout (fact_arg E sc env bool_name)
     (NativeCxxUnits.ByValue (RClass C_IntType));
   value_unit E kernel_layout (fact_arg E sc env positive_choice)
     (NativeCxxUnits.ByValue (RInt (KI 128)))].

Lemma conditional_source : forall E sc env,
  assoc "kBoolean" env = None -> forall st,
  exists order run, arranged rv (last_units E sc env) order run /\ forall d,
  act (fact_arg E sc env (bool_lit positive_choice)) d st =
  run (kernel E literal_id) d (NativeCxxOrderBridge.begun (last_units E sc env) st).
Proof.
  intros * Clear st.
  destruct (NativeCxxOrderBridge.operands_arranged rv E (last_units E sc env) (kernel E literal_id) st
    eq_refl) as (order & run & Plan & Same).
  exists order, run. split; [exact Plan|]. intros d.
  unfold bool_lit,fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_function. unfold bool_name. cbn [filter roles_in drops_self]. rewrite Clear.
  exact (Same d).
Qed.

Lemma positive_ticks : forall E sc env M j b, below j M ->
  predicate_scope sc -> assoc "kBoolean" env = None -> positive_local env M b ->
  timed_operand M j (fact_arg E sc env (bool_lit positive_choice))
    (RVal (enc_of_term (Lit 1 false (bool_digit b))),3).
Proof.
  intros * B Scope Clear Flag m Le.
  pose proof (boolean_lookup E sc env M Scope Clear) as Bool.
  pose proof (positive_read E sc env M b Flag) as Pos.
  assert (Low : below (S m) M) by exact (below_later _ _ _ B (le_S _ _ Le)).
  destruct Bool as [_ Name]. destruct Pos as [_ Test].
  assert (Ty : forall d h,
    act (value_unit E kernel_layout (fact_arg E sc env bool_name)
      (NativeCxxUnits.ByValue (RClass C_IntType))) d (State M h) =
    Some (Returned (State M h) (RVal (enc_int 1 1)))).
  { intros d h. cbn [value_unit NativeCxxUnits.unit_of act].
    unfold chain at 1. rewrite Name. reflexivity. }
  assert (Val : forall d h,
    act (value_unit E kernel_layout (fact_arg E sc env positive_choice)
      (NativeCxxUnits.ByValue (RInt (KI 128)))) d (State M h) =
    Some (Returned (State M h) (RVal (VInt (KI 128) (bool_digit b))))).
  { intros d h. cbn [value_unit NativeCxxUnits.unit_of act].
    unfold chain at 1. rewrite Test. destruct b; reflexivity. }
  destruct (term_literal_clock E 1 false (KI 128) (bool_digit b) M (S m) Low
    ltac:(unfold fits_width; lia) ltac:(destruct b;unfold fits_wide,bool_digit;lia)) as [out [End Post]].
  destruct out as [st r| | |];try contradiction. destruct Post as [-> Value].
  unfold yields in Value. subst r. destruct End as [d H].
  destruct (conditional_source E sc env Clear (State M m)) as (order & run & Plan & Same).
  assert (C : Forall (NativeKernelRelativeOrder.constant_on (live_heap M)) (last_units E sc env)).
  { constructor; [exists (RVal (enc_int 1 1))|constructor;[exists (RVal (VInt (KI 128) (bool_digit b)))|constructor]];
      intros d' [N h] [Eq _]; cbn [memory] in Eq; subst N; [apply Ty|apply Val]. }
  exists d. intros h Large. rewrite Same.
  change (NativeCxxOrderBridge.begun (last_units E sc env) (State M m)) with (State M (S m)).
  rewrite (NativeKernelRelativeOrder.relative_order (live_heap M) rv _ _ _ Plan
    (NativeKernelRelativeOrder.constants_only _ _ C)
    ltac:(eapply Forall_impl; [apply NativeKernelRelativeOrder.constant_maintains|exact C])
    _ h (State M (S m)) (conj eq_refl Low)).
  unfold last_units. cbn [in_turn]. unfold chain at 1.
  rewrite Ty. cbv beta iota zeta. unfold chain at 1. rewrite Val.
  cbn [snd fst]. replace (m + 3) with (S (S (S m))) by lia.
  exact (H h Large).
Qed.

Lemma named_clock : forall E sc env M j e r, named_argument E sc env M e r ->
  timed_operand M j (fact_arg E sc env e) (r,0).
Proof.
  intros * [_ Name] m Le. exists 0;intros;cbn [snd fst];rewrite Nat.add_0_r;apply Name.
Qed.

Theorem condition_clocks : forall E sc env M j x b, below j M ->
  predicate_scope sc -> condition_frame env M x b ->
  exists p, fetch M p = Some (enc_of_term x) /\
    Forall2 (timed_operand M j) (fact_args E sc env pred_general)
      [(RVal (enc_ty u1),0);(RLoc p,0);(RVal (enc_of_term (Lit 1 false (bool_digit b))),3)].
Proof.
  intros * B Scope [(a & p & Name & Ptr & Term) [_ [Pos Plain]]].
  exists p. split;[exact Term|]. constructor.
  - exact (named_clock E sc env M j _ _ (boolean_type_read E sc env M Scope Plain)).
  - constructor;[|constructor;[exact (positive_ticks E sc env M j b B Scope Plain Pos)|constructor]].
    exact (named_clock E sc env M j _ _
      (named_pointee E sc env M "term" a p ltac:(discriminate) Name Ptr)).
Qed.
