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
From CppL Require Import NativeKernelExactTree NativeKernelScheduleProbe.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section AnyExit.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable f : func.
Variable env : environment.

Lemma attach_exact : forall child es j,
  (forall n e, In e es -> interchangeable (original E call f env e) (child n e)) ->
  aligned (roles E call f env es) (attach_children f env child j es).
Proof.
  intros child es j H. apply attached_metadata. revert j H.
  induction es as [|e es IH];intros j Step;[constructor|].
  assert (Rest : same_slots (roles E call f env es) (attach_children f env child (S j) es)).
  { apply IH. intros n x Member. apply Step. now right. }
  unfold roles,entry_roles,call_roles. cbn [attach_children roles_in].
  destruct (drops_self env e);[exact Rest|]. constructor;[|exact Rest].
  exact (Step j e (or_introl eq_refl)).
Qed.

Theorem all_level_exits : forall test pick path i es us,
  unconditional E call f env test -> aligned (roles E call f env es) us ->
  interchangeable (original E call f env (ECall (EFunction i) es))
    (exact_level E call test pick path i es us).
Proof.
  intros * Orders Pairs. unfold exact_level. destruct (test (i,es)) eqn:Test.
  - exact (select_aligned _ _ _ (align_orders _ _ _ _ _ (call i) (Orders _ _ Test)
      (aligned_slots _ _ Pairs) (fun rs d s => eq_refl)) _).
  - unfold original. rewrite eval_function.
    exact (aligned_operands rv E false _ _ (call i) (call i) Pairs (fun rs d s => eq_refl)).
Qed.

Local Opaque original.

Theorem all_tree_exits : forall test pick, unconditional E call f env test ->
  forall fuel path e,
    interchangeable (original E call f env e) (exact_tree E call f env test pick fuel path e).
Proof.
  intros test pick Orders fuel. induction fuel as [|h IH];intros path e;[intros ? ?;reflexivity|].
  destruct e;try (intros ? ?;reflexivity).
  match goal with e : expr |- _ => destruct e end;try (intros ? ?;reflexivity).
  cbn [exact_tree]. apply all_level_exits;[exact Orders|].
  apply attach_exact. intros. apply IH.
Qed.

Theorem simple_tree : forall pick fuel path e,
  interchangeable (original E call f env e) (exact_tree E call f env simple_site pick fuel path e).
Proof. intros. apply all_tree_exits,reads_unconditional. Qed.

Theorem probed_tree : forall d s pick fuel path e, interchangeable (original E call f env e)
  (exact_tree E call f env (probe_gate E call f env d s) pick fuel path e).
Proof. intros. apply all_tree_exits,probe_unconditional. Qed.

Definition switched_arguments test pick fuel es :=
  attach_children f env (fun j => exact_tree E call f env test pick fuel [j]) 0 es.

Theorem switched_slots : forall test pick fuel es, unconditional E call f env test ->
  aligned (roles E call f env es) (switched_arguments test pick fuel es).
Proof.
  intros * Gate. apply attach_exact. intros j e Member. now apply all_tree_exits.
Qed.

Theorem switch_projection : forall test pick fuel es, unconditional E call f env test ->
  forall order run, arranged rv (switched_arguments test pick fuel es) order run ->
    exists src orig, arranged rv (roles E call f env es) src orig /\
      same_slots src order /\ same_evaluation rv orig run.
Proof.
  intros * Policy order run Plan.
  exact (align_slots _ _ _ _ Plan _ (aligned_slots _ _ (switched_slots test pick fuel es Policy))).
Qed.

Definition switched_call i es test pick fuel outer :=
  selected outer (switched_arguments test pick fuel es) (call i).

Theorem switch_choice : forall i es test pick fuel outer s, unconditional E call f env test ->
  exists src orig, arranged rv (roles E call f env es) src orig /\
    forall d, orig (call i) d s = switched_call i es test pick fuel outer d s.
Proof.
  intros * Policy. unfold switched_call.
  destruct (selected_run outer (switched_arguments test pick fuel es) (call i) s)
    as (order & run & Plan & AtDepth).
  destruct (switch_projection test pick fuel es Policy order run Plan)
    as (src & orig & Valid & Pairs & Runs).
  exists src,orig. split;[exact Valid|]. intros d. rewrite AtDepth.
  exact (Runs (call i) (call i) (fun rs h q => eq_refl) d s).
Qed.
End AnyExit.
