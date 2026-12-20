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
From CppL Require Import NativeKernelExactGate NativeKernelContainedSites NativeKernelScheduleSites.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition exact_sites f := filter (replayable f) (body_sites f).
Definition exact_edges f := filter (replayable f) (below_calls f).
Definition has_replay f p := existsb (replayable f) (child_sites p).
Definition exact_parents f := filter (has_replay f) (body_sites f).
Definition exact_pairs f := filter (has_replay f) (reorderable f).
Definition outside_pairs f := filter (has_replay f) (fixed_parents f).

Lemma exact_in_gate : forall f, incl (exact_sites f) (reorderable f).
Proof.
  intros f p H. apply filter_In in H as [Mem Ready]. apply filter_In.
  split;[exact Mem|now apply replayable_gate].
Qed.

Theorem edge_in_gate : forall f, incl (exact_edges f) (links f).
Proof.
  intros f p H. apply filter_In in H as [Mem Ready]. apply filter_In.
  split;[exact Mem|now apply replayable_gate].
Qed.

Theorem edge_in_inventory : forall f, incl (exact_edges f) (exact_sites f).
Proof.
  intros f p H. apply filter_In in H as [Mem Ready]. apply filter_In.
  split;[exact (links_in_body f p Mem)|exact Ready].
Qed.

Theorem parent_contains_edge : forall f p, In p (exact_parents f) <->
  In p (body_sites f) /\ exists q, In q (child_sites p) /\ In q (exact_sites f).
Proof.
  intros f p. unfold exact_parents,has_replay. rewrite filter_In,existsb_exists.
  split;intros [Parent [q [Child Test]]];split;try exact Parent;exists q;split;try exact Child.
  - apply filter_In. exact (conj (child_in_body _ _ Parent _ Child) Test).
  - exact (proj2 (proj1 (filter_In _ _ _) Test)).
Qed.

Lemma parent_in_gate : forall f, incl (exact_parents f) (parents f).
Proof.
  intros f p H. apply parent_contains_edge in H as [Site [q [Child Link]]].
  apply enabled_parent. split;[exact Site|]. exists q. split;[exact Child|].
  exact (proj2 (proj1 (filter_In _ _ _) (exact_in_gate f q Link))).
Qed.

Theorem replay_split : forall f,
  Permutation (exact_parents f) (exact_pairs f ++ outside_pairs f).
Proof.
  intros f. unfold exact_parents,exact_pairs,outside_pairs,reorderable,fixed_parents.
  generalize (body_sites f). intros sites. induction sites as [|p sites IH];[constructor|].
  cbn [filter]. destruct (tree_gate f p), (has_replay f p) eqn:Test;cbn [negb filter];
    try rewrite Test;try exact IH;try now apply perm_skip.
  eapply Permutation_trans;[apply perm_skip;exact IH|]. apply Permutation_middle.
Qed.

Definition replay_counts :=
  (List.length (sites_in exact_sites), List.length (sites_in exact_edges),
   List.length (sites_in exact_parents), List.length (sites_in exact_pairs),
   List.length (sites_in outside_pairs),
   List.length (sites_in (fun f => filter simple_site (below_calls f))),
   List.length (sites_in (fun f => filter (fun p => existsb simple_site (child_sites p)) (body_sites f)))).

Example exact_inventory : replay_counts = (560,63,52,12,40,20,18).
Proof. vm_compute. reflexivity. Qed.
