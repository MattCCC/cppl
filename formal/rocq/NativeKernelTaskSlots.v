From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
From CppL Require Import NativeKernelTaskEvaluation.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Each positive entry counts outstanding actions at that parameter.
   Entries disappear only after the final action for that parameter. *)
Definition slots (xs : list task) := map weight xs.
Definition nonempty_slots := Forall (fun n : nat => 0 < n).
Fixpoint amount (ns : list nat) : nat :=
  match ns with [] => 0 | n::rest => n + amount rest end.

Fixpoint advance_slot (i : nat) (ns : list nat) : list nat :=
  match ns with
  | [] => []
  | n::rest =>
    match i with
    | 0 => match n with S (S j) => S j::rest | _ => rest end
    | S pos => n::advance_slot pos rest
    end
  end.

Theorem slots_positive : forall xs, nonempty_slots (slots xs).
Proof.
  induction xs;constructor;[unfold weight;lia|assumption].
Qed.

Theorem amount_slots : forall xs, amount (slots xs) = total xs.
Proof. unfold slots. induction xs as [|x xs IH];[reflexivity|]. cbn [map amount total]. now rewrite IH. Qed.

Theorem slots_size : forall xs, length (slots xs) = length xs.
Proof. intros. apply length_map. Qed.

Theorem amount_minimum : forall ns, nonempty_slots ns -> length ns <= amount ns.
Proof. intros * Positive. induction Positive;cbn;lia. Qed.

Theorem amount_zero : forall ns, nonempty_slots ns -> (amount ns = 0 <-> ns = []).
Proof.
  intros * Positive. split.
  - intros Zero. apply length_zero_iff_nil. pose proof (amount_minimum _ Positive). lia.
  - intros ->. reflexivity.
Qed.

Lemma advance_positive : forall ns, nonempty_slots ns -> forall i, nonempty_slots (advance_slot i ns).
Proof.
  intros * Good. induction Good as [|n ns Pos Rest IH];intros i;[now destruct i;constructor|].
  destruct i as [|i];[destruct n as [|[|n]];try assumption;constructor;[lia|assumption]|].
  constructor;[assumption|apply IH].
Qed.

Theorem advance_cost : forall ns, nonempty_slots ns ->
  forall i, i < length ns -> amount ns = S (amount (advance_slot i ns)).
Proof.
  intros * Good. induction Good as [|n ns Pos Rest IH];intros i Range;cbn [length] in Range;[lia|].
  destruct i as [|i];[destruct n as [|[|n]];try reflexivity;lia|].
  cbn [amount advance_slot]. specialize (IH i ltac:(lia)). lia.
Qed.

Theorem advance_size : forall i ns, i < length ns ->
  length (advance_slot i ns) = length ns \/
  S (length (advance_slot i ns)) = length ns.
Proof.
  induction i as [|i IH];intros [|n ns] Range;cbn [length] in Range;try lia.
  - destruct n as [|[|n]];[right|right|left];reflexivity.
  - cbn [advance_slot length]. specialize (IH ns ltac:(lia)). lia.
Qed.

Theorem advance_remove : forall ls rs,
  advance_slot (length ls) (ls ++ 1::rs) = ls ++ rs.
Proof.
  induction ls as [|x xs IH];intros;[reflexivity|]. cbn [length app advance_slot]. now rewrite IH.
Qed.

Theorem advance_keep : forall ls n rs,
  advance_slot (length ls) (ls ++ S (S n)::rs) = ls ++ S n::rs.
Proof.
  induction ls as [|x xs IH];intros;[reflexivity|]. cbn [length app advance_slot]. now rewrite IH.
Qed.

Theorem finish_slots : forall ls u rs,
  advance_slot (length ls) (slots (ls ++ Task u []::rs)) = slots (finish_at ls rs).
Proof.
  intros. rewrite <- (slots_size ls). unfold slots,finish_at. rewrite !map_app.
  apply advance_remove.
Qed.

Theorem resume_slots : forall ls u f fs rs r,
  advance_slot (length ls) (slots (ls ++ Task u (f::fs)::rs)) =
    slots (replace_at ls (resume f fs r) rs).
Proof.
  intros. rewrite <- (slots_size ls). unfold slots,replace_at. rewrite !map_app.
  apply advance_keep.
Qed.

Theorem selected_budget : forall i x xs ls a rs, focus_task i x xs = (ls,a,rs) ->
  length ls < length (slots (x::xs)).
Proof.
  intros * Pick. rewrite slots_size,(proj2 (task_split _ _ _ _ _ _ Pick)).
  exact (le_n_S _ _ (task_position_bound _ _ _)).
Qed.
