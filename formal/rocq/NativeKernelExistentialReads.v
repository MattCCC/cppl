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
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition existential_value T B :=
  VObj C_Exists [(F_binder,enc_ty T);(F_body,box (enc_of_prop B))].

Definition existential_input env M a b T B P :=
  cell_named env "existential" a /\ fetch M a = Some (existential_value T B) /\
  cell_named env "goal" b /\ fetch M b = Some (enc_of_prop P) /\
  ty_fits T /\ prop_fits B /\ prop_fits P.

Lemma existential_member : forall E sc env M a name key,
  cell_named env "existential" a -> intern kernel_names name = Some key ->
  member_of name (reference_fields kernel_tables) = false ->
  named_argument E sc env M (existential_field name) (RLoc (member a key)).
Proof.
  intros * Name Key Plain.
  destruct (named_cell E sc env M "existential" a ltac:(discriminate) Name) as [_ Eval].
  split;[reflexivity|]. intros d j.
  unfold existential_field,fact_arg,argument_role in *. cbn [operand_of act] in *.
  rewrite eval_member. unfold chain at 1. rewrite Eval,Key,Plain. reflexivity.
Qed.

Lemma existential_binder : forall E sc env M a b T B P, existential_input env M a b T B P ->
  named_argument E sc env M (existential_field "binder") (RLoc (member a F_binder)) /\
  fetch M (member a F_binder) = Some (enc_ty T).
Proof.
  intros * [Name [Get _]]. split.
  - exact (existential_member E sc env M a "binder" F_binder Name eq_refl eq_refl).
  - exact (fetch_member M a F_binder _ (enc_ty T) Get eq_refl).
Qed.

Lemma existential_box : forall E sc env M a b T B P, existential_input env M a b T B P ->
  exists q, fetch M q = Some (enc_of_prop B) /\ root q = root a /\
    forall d j, 2 <= d ->
      act (fact_arg E sc env premise_left) d (State M j) = Some (Returned (State M j) (RLoc q)).
Proof.
  intros * [Name [Get _]].
  pose proof (existential_member E sc env M a "body" F_body Name eq_refl eq_refl) as Field.
  pose proof (fetch_member M a F_body _ (box (enc_of_prop B)) Get eq_refl) as Cell.
  exact (proj2 (boxed_place E sc env M _ _ _ Field Cell)).
Qed.

Definition shift_values b := [RLoc b;RVal (VInt (KI 32) 1);RVal (VInt (KI 32) 0)].

Lemma shift_roles : forall E sc env b, cell_named env "goal" b ->
  fact_args E sc env shift_args =
  [fact_arg E sc env (EId "goal" []);fact_arg E sc env (EInt 1 SufNone);
   fact_arg E sc env (EInt 0 SufNone)].
Proof.
  intros * [t [Obj|Ref]];unfold shift_args,fact_args,call_roles;cbn [roles_in drops_self];
    first [now rewrite Obj|now rewrite Ref].
Qed.

Theorem goal_shift_source : forall E sc env M j b, cell_named env "goal" b ->
  forall d, act (fact_arg E sc env premise_right) d (State M j) =
    kernel E premise_shift (shift_values b) d (State M j).
Proof.
  intros * Name d.
  destruct (named_cell E sc env M "goal" b ltac:(discriminate) Name) as [Keep Read].
  unfold premise_right,fact_arg,argument_role. cbn [operand_of act]. rewrite direct_with_modes.
  assert (Kept : filter (fun e => negb (drops_self env e)) shift_args = shift_args).
  { unfold shift_args. cbn [filter]. now rewrite Keep. }
  rewrite Kept.
  change (operands E false (fact_args E sc env shift_args) (kernel E premise_shift) d (State M j) =
    kernel E premise_shift (shift_values b) d (State M j)).
  rewrite (shift_roles E sc env b Name).
  match goal with |- context [operands _ _ ?us _] =>
    assert (No : interfere us = false) by reflexivity; unfold operands;rewrite No end.
  cbn [in_turn]. unfold chain at 1. rewrite Read. reflexivity.
Qed.
