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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Independent factories may allocate. Their absolute counters can
   differ between orders. They must preserve the caller heap on
   success and failure, and report only a storage failure. *)
Definition supply E sc env M n e r :=
  drops_self env e = false /\ moved_names e = [] /\
  argument_contract M n only_allocation (fact_arg E sc env e) (eq r).

Definition supplies E sc env M n := Forall2 (supply E sc env M n).

Lemma supplied_arguments : forall E sc env M n es rs,
  supplies E sc env M n es rs ->
  let us := fact_args E sc env es in
  contracts M n only_allocation us (map (@eq rv) rs) /\ all_spent us = [].
Proof.
  intros * Ready. unfold supplies in Ready. unfold fact_args,call_roles.
  induction Ready as [|e r es rs [Keep [NoMove Good]] Tail [Cs Spent]].
  - split; constructor.
  - cbn [roles_in]. rewrite Keep. split.
    + now constructor.
    + unfold argument_role in Spent |- *. cbn [all_spent operand_of spent]. now rewrite NoMove,Spent.
Qed.

Lemma supplied_call_moves : forall E sc env M n es rs i,
  supplies E sc env M n es rs ->
  moved_names (ECall (EFunction i) es) = [].
Proof.
  intros * Ready. unfold supplies in Ready.
  induction Ready as [|e r es rs [_ [NoMove _]] Tail IH]; [reflexivity|].
  cbn [moved_names] in *. rewrite NoMove. exact IH.
Qed.

Definition factory E M n i rs r := forall m, n <= m ->
  pure (kernel E i rs) M m (eq r) only_allocation.

Lemma factory_orders : forall E sc env M n es rs i r,
  supplies E sc env M n es rs -> factory E M n i rs r ->
  forall m, n <= m ->
  let us := fact_args E sc env es in
  let Q := returns M m (eq r) in
  let X := returns M m only_allocation in
  wp (operands E false us (kernel E i)) Q X (State M m) /\
    all_orders us (kernel E i) Q X (State M m).
Proof.
  intros E sc env M n es rs i r Args Body m Le us Q X.
  destruct (supplied_arguments _ _ _ _ _ _ _ Args) as [Cs Spent].
  assert (Later : contracts M m only_allocation us (map (@eq rv) rs)).
  { unfold us. clear Args Body Spent. induction Cs; constructor; auto.
    intros j Ge. apply H. lia. }
  eapply argument_orders; [exact Later|exact Spent| |].
  - intros j xs Ge Values. apply argument_values in Values. subst xs.
    eapply wp_pure; [apply Body; lia| |];
      intros k a Bound H; (split; [reflexivity|split; [cbn; lia|exact H]]).
  - intros j x Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Theorem factory_supplies : forall E sc env M n es rs i r,
  supplies E sc env M n es rs -> factory E M n i rs r ->
  supply E sc env M n (ECall (EFunction i) es) r.
Proof.
  intros E sc env M n es rs i r Args Body. split; [reflexivity|].
  split; [exact (supplied_call_moves _ _ _ _ _ _ _ i Args)|].
  intros m Le. unfold fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_function. exact (proj1 (factory_orders _ _ _ _ _ _ _ _ _ Args Body m Le)).
Qed.

Theorem supplied_permutations : forall E sc env M n es rs,
  supplies E sc env M n es rs ->
  argument_guarantee (fact_args E sc env es) E M n.
Proof.
  intros * Ready. right. exists rs.
  destruct (supplied_arguments _ _ _ _ _ _ _ Ready) as [Cs Spent].
  eapply argument_orders; [exact Cs|exact Spent| |].
  - intros j xs Le R. apply wp_ret. exact (conj eq_refl (conj Le (argument_values _ _ R))).
  - intros j x Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.
