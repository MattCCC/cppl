From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxSparseFailure NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelExactSlots.
From CppL Require Import NativeKernelExactGate NativeKernelTrialTransport.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Exact.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable f : func.
Variable env : environment.

Lemma attached_metadata : forall child es j,
  same_slots (roles E call f env es) (attach_children f env child j es) ->
  aligned (roles E call f env es) (attach_children f env child j es).
Proof.
  intros child es. induction es as [|e es IH];intros j Pairs;[constructor|].
  unfold roles,entry_roles,call_roles in Pairs |- *. cbn [attach_children roles_in] in Pairs |- *.
  destruct (drops_self env e);[now apply IH|].
  inversion Pairs as [|u v us vs Step Rest];subst.
  constructor;[exact (conj eq_refl (conj eq_refl Step))|now apply IH].
Qed.

Definition exact_level (test : may_permute) (pick : picker) path i es us :=
  if test (i,es) then selected (pick path (i,es)) us (call i)
  else operands E false us (call i).

Lemma exact_level_agreement : forall test pick path i es us,
  tested_orders E call f env test ->
  witnessed (original E call f env (ECall (EFunction i) es)) ->
  aligned (roles E call f env es) us ->
  interchangeable (original E call f env (ECall (EFunction i) es))
    (exact_level test pick path i es us).
Proof.
  intros * Orders Seen Pairs. unfold exact_level. destruct (test (i,es)) eqn:Test.
  - exact (select_aligned _ _ _ (align_orders _ _ _ _ _ (call i) (Orders _ _ Test Seen)
      (aligned_slots _ _ Pairs) (fun rs d s => eq_refl)) _).
  - unfold original. rewrite eval_function.
    exact (aligned_operands rv E false _ _ (call i) (call i) Pairs (fun rs d s => eq_refl)).
Qed.

(* Leave unselected parents under the original trial and move checks.
   Recurse on their direct arguments as well. *)
Fixpoint exact_tree (test : may_permute) (pick : picker) fuel path e {struct fuel} : exec rv :=
  match fuel, e with
  | S h, ECall (EFunction i) es =>
    exact_level test pick path i es
      (attach_children f env (fun j => exact_tree test pick h (j::path)) 0 es)
  | _, _ => original E call f env e
  end.

Local Opaque original.

Theorem successful_tree_exact : forall test pick, tested_orders E call f env test ->
  forall fuel path e, witnessed (original E call f env e) ->
    interchangeable (original E call f env e) (exact_tree test pick fuel path e).
Proof.
  intros test pick Orders fuel. induction fuel as [|h IH];intros path e Seen;
    [intros d s;reflexivity|].
  destruct e;try (intros ? ?;reflexivity).
  match goal with e : expr |- _ => destruct e end;try (intros ? ?;reflexivity).
  cbn [exact_tree]. apply exact_level_agreement;[exact Orders|exact Seen|].
  apply attached_metadata, witnessed_slots.
  - intros j e Member Ok. now apply IH.
  - exact (children_witnessed E call f env _ _ Seen).
Qed.

Theorem reachable_tree_exact : forall pick fuel path e,
  witnessed (original E call f env e) ->
  interchangeable (original E call f env e) (exact_tree (replayable f) pick fuel path e).
Proof. intros. apply successful_tree_exact;[apply replayable_orders|assumption]. Qed.

Theorem replay_every_exit : forall pick fuel path e,
  witnessed (original E call f env e) ->
  forall s o, ends (original E call f env e) s o <->
    ends (exact_tree (replayable f) pick fuel path e) s o.
Proof. intros. apply interchangeable_ends. now apply reachable_tree_exact. Qed.

Definition replay_arguments pick fuel es :=
  attach_children f env (fun j => exact_tree (replayable f) pick fuel [j]) 0 es.

Theorem replayed_arguments : forall pick fuel es,
  all_witnessed (roles E call f env es) ->
  aligned (roles E call f env es) (replay_arguments pick fuel es).
Proof.
  intros * Seen. apply attached_metadata,witnessed_slots;[|exact Seen].
  intros n e Member Ok. now apply reachable_tree_exact.
Qed.

Theorem replay_orders : forall pick fuel es,
  all_witnessed (roles E call f env es) ->
  forall order run, arranged rv (replay_arguments pick fuel es) order run ->
  exists src orig, arranged rv (roles E call f env es) src orig /\
    same_slots src order /\ same_evaluation rv orig run.
Proof.
  intros * Seen order run Plan.
  exact (align_slots _ _ _ _ Plan _ (aligned_slots _ _ (replayed_arguments pick fuel es Seen))).
Qed.

Theorem replay_order_witness : forall i es pick fuel,
  witnessed (original E call f env (ECall (EFunction i) es)) ->
  forall order run, arranged rv (replay_arguments pick fuel es) order run ->
  exists src orig, arranged rv (roles E call f env es) src orig /\
    same_slots src order /\ interchangeable (orig (call i)) (run (call i)).
Proof.
  intros * Seen order run Plan.
  destruct (replay_orders pick fuel es (children_witnessed _ _ _ _ _ _ Seen) order run Plan)
    as (src & orig & Schedule & Slots & Agree).
  exists src,orig. split;[exact Schedule|]. split;[exact Slots|].
  apply Agree. intros rs d s. reflexivity.
Qed.
End Exact.
