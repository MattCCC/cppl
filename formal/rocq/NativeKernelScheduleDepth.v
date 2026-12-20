From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxDepth NativeCxxProgramDepth NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelDirectDepths NativeKernelFiniteReplay NativeKernelDirectCutoff.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Limits.
Variable E : platform.
Variable f : func.
Variable env : environment.

Definition available (us : list operand) :=
  Forall (fun u => depths_valid E (act u)) us.

Lemma arguments_available : forall es child,
  (forall n e, In e es -> clean_expr e = true -> depths_valid E (child n e)) ->
  forallb clean_expr es = true -> forall j,
    available (attach_children f env child j es).
Proof.
  intros es. induction es as [|e es IH];intros child Step Size j;[constructor|].
  cbn [forallb] in Size. apply andb_true_iff in Size as [First Rest].
  assert (Tail : available (attach_children f env child (S j) es)).
  { apply IH;[|exact Rest]. intros n x Member. apply Step. now right. }
  cbn [attach_children]. destruct (drops_self env e);[exact Tail|].
  constructor;[exact (Step j e (or_introl eq_refl) First)|exact Tail].
Qed.

Lemma rearranged_available : forall i us order run,
  available us -> arranged rv us order run -> depths_valid E (run (kernel E i)).
Proof.
  intros * Good Plan. exact (arranged_valid E _ _ _ Plan Good (kernel E i) (kernel_valid E i)).
Qed.

Lemma chosen_available : forall i us pick, available us ->
  depths_valid E (selected pick us (kernel E i)).
Proof.
  intros * Good d h Ge s. destruct (selected_run pick us (kernel E i) s)
    as (order & run & Plan & AtDepth).
  rewrite !AtDepth. exact (rearranged_available _ _ _ _ Good Plan d h Ge s).
Qed.

Lemma children_available : forall test pick path i es us, available us ->
  depths_valid E (run_children (kernel E) test pick path i es us).
Proof.
  intros * Good. unfold run_children. destruct (test (i,es)).
  - now apply chosen_available.
  - exact (rearranged_available _ _ _ _ Good (source_order rv us)).
Qed.

Lemma original_depth : valid_environment E env -> forall e, clean_expr e = true ->
  depths_valid E (original E (kernel E) f env e).
Proof. intros Good e Clean. exact (expression_valid E (scope_of f) env e Good Clean). Qed.

Local Opaque original.

Theorem nested_depth : forall test pick, valid_environment E env ->
  forall fuel path e, clean_expr e = true ->
    depths_valid E (nested_eval E (kernel E) f env test pick fuel path e).
Proof.
  intros test pick Good fuel. induction fuel as [|h IH];intros path e Clean.
  - exact (original_depth Good e Clean).
  - destruct e;try (apply original_depth;assumption).
    match goal with e : expr |- _ => destruct e end;try (apply original_depth;assumption).
    cbn [nested_eval]. apply children_available. apply arguments_available;[|exact Clean].
    intros j e Member Ok. now apply IH.
Qed.

Theorem nested_cutoff : forall test pick fuel path e s d o,
  valid_environment E env -> clean_expr e = true ->
  nested_eval E (kernel E) f env test pick fuel path e d s = Some o ->
  exists h, cutoff (nested_eval E (kernel E) f env test pick fuel path e) s h o.
Proof.
  intros * Good Clean Done. exact (answer_cutoff _ _ (nested_depth _ _ Good _ _ _ Clean) _ _ _ Done).
Qed.

Theorem nested_earlier : forall test pick fuel path e,
  valid_environment E env -> clean_expr e = true -> permitted E (kernel E) f env test ->
  forall s t v, ends (original E (kernel E) f env e) s (Returned t v) ->
  forall d o, nested_eval E (kernel E) f env test pick fuel path e d s = Some o ->
    o = Returned t v.
Proof.
  intros * Good Clean Gate s t v Source.
  exact (depth_only_exit _ _ (nested_depth test pick Good fuel path e Clean) _ _
    (nested_ends _ _ _ _ _ _ Gate fuel path e s t v Source)).
Qed.

Theorem successful_threshold : forall test pick fuel path e s h t v,
  valid_environment E env -> clean_expr e = true -> permitted E (kernel E) f env test ->
  cutoff (original E (kernel E) f env e) s h (Returned t v) ->
  exists j, j <= h /\ cutoff (nested_eval E (kernel E) f env test pick fuel path e) s j (Returned t v).
Proof.
  intros * Good Clean Gate Cut.
  pose proof (nested_retains _ _ _ _ _ pick Gate fuel path e _ _ _ _ (cutoff_start _ _ _ _ Cut)) as Answer.
  destruct (nested_cutoff _ _ _ _ _ _ _ _ Good Clean Answer) as [j Shape].
  exists j. split;[|exact Shape].
  exact (proj1 (proj1 (cutoff_result _ _ _ _ Shape _ _) Answer)).
Qed.
End Limits.
