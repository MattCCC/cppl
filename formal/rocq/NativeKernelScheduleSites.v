From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Edges here are syntactic argument occurrences. They are counted
   with multiplicity, even when two expressions are identical. *)
Definition child_sites (p : site) :=
  flat_map (fun e => match e with
    | ECall (EFunction i) (a :: b :: more) => [(i,a::b::more)]
    | _ => [] end) (snd p).

Definition below_calls f := flat_map child_sites (body_sites f).
Definition reorderable f := filter (tree_gate f) (body_sites f).
Definition fixed_parents f := filter (fun p => negb (tree_gate f p)) (body_sites f).

Definition links f := filter (tree_gate f) (below_calls f).
Definition both f := filter (tree_gate f) (flat_map child_sites (reorderable f)).
Definition one f := filter (tree_gate f) (flat_map child_sites (fixed_parents f)).

Definition parents f := filter
  (fun p => existsb (tree_gate f) (child_sites p)) (body_sites f).

Definition tree_counts :=
  (List.length (sites_in reorderable), List.length (sites_in fixed_parents),
   List.length (sites_in below_calls), List.length (sites_in links),
   List.length (sites_in both), List.length (sites_in one), List.length (sites_in parents)).

Theorem by_gate : forall f,
  Permutation (body_sites f) (reorderable f ++ fixed_parents f).
Proof.
  intros f. unfold reorderable,fixed_parents. generalize (body_sites f).
  intros sites. induction sites as [|p sites IH];[constructor|].
  cbn [filter]. destruct (tree_gate f p);[now apply perm_skip|].
  eapply Permutation_trans;[apply perm_skip;exact IH|apply Permutation_middle].
Qed.

Example tree_inventory : tree_counts = (596,354,219,67,14,53,56).
Proof. vm_compute. reflexivity. Qed.

Theorem by_parent : forall f, Permutation (links f) (both f ++ one f).
Proof.
  intros f. unfold links,below_calls,both,one,reorderable,fixed_parents.
  generalize (body_sites f). intros sites. induction sites as [|p sites IH];[constructor|].
  cbn [filter flat_map]. destruct (tree_gate f p);cbn [negb flat_map];rewrite !filter_app.
  - rewrite <- app_assoc. now apply Permutation_app_head.
  - eapply Permutation_trans;[apply Permutation_app_head;exact IH|].
    apply Permutation_app_swap_app.
Qed.

Lemma nested_occurs : forall p q, In q (child_sites p) ->
  In q (flat_map expression_sites (snd p)).
Proof.
  intros p q Member. unfold child_sites in Member. apply in_flat_map in Member as (e & Arg & Hit).
  apply in_flat_map. exists e. split;[exact Arg|].
  destruct e;try contradiction. match goal with e : expr |- _ => destruct e end;try contradiction.
  match goal with l : list expr |- _ => destruct l as [|a [|b es]] end;try contradiction.
  destruct Hit as [<-|[]]. now left.
Qed.

Theorem linked_call : forall f q, In q (links f) ->
  exists p, In p (body_sites f) /\ In q (child_sites p) /\ tree_gate f q = true.
Proof.
  intros * Member. apply filter_In in Member as [Below Ok].
  apply in_flat_map in Below as (p & Site & Child). exists p. now repeat split.
Qed.

Theorem paired_call : forall f q, In q (both f) ->
  exists p, In p (body_sites f) /\ In q (child_sites p) /\
    tree_gate f p = true /\ tree_gate f q = true.
Proof.
  intros * Member. apply filter_In in Member as [Below Ok].
  apply in_flat_map in Below as (p & Site & Child). apply filter_In in Site as [At Parent].
  exists p. now repeat split.
Qed.

Lemma enabled_parent : forall f p, In p (parents f) <->
  In p (body_sites f) /\ exists q, In q (child_sites p) /\ tree_gate f q = true.
Proof. intros. unfold parents. rewrite filter_In,existsb_exists. reflexivity. Qed.
