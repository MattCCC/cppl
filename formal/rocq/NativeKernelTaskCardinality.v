From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
From CppL Require Import NativeKernelTaskEvaluation.
From CppL Require Import NativeKernelTaskSlots.
From CppL Require Import NativeKernelTaskSchedule.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelTaskRoutes.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Multinomial count for chains of dependent actions. An entire chain has
   a fixed internal order. Equal lengths do not merge two parameters. *)
Fixpoint internal_orders (ns : list nat) : nat :=
  match ns with
  | [] => 1
  | n::rest => fact n * internal_orders rest
  end.

Lemma positive_factorial : forall n, 0 < fact n.
Proof.
  induction n;[cbn;lia|]. cbn [fact]. nia.
Qed.

Lemma positive_internal : forall ns, 0 < internal_orders ns.
Proof.
  induction ns as [|n ns IH];[cbn;lia|]. cbn [internal_orders].
  pose proof (positive_factorial n). nia.
Qed.

Theorem remove_action_factor : forall ns, nonempty_slots ns -> forall i, i < length ns ->
  internal_orders ns = nth i ns 0 * internal_orders (advance_slot i ns).
Proof.
  intros * Pos. induction Pos as [|n ns Positive Good IH];intros i Range;cbn [length] in Range;[lia|].
  destruct i as [|i].
  - destruct n as [|[|n]];[lia| |].
    + cbn [internal_orders advance_slot nth fact]. nia.
    + change (fact (S (S n)) * internal_orders ns =
        S (S n) * (fact (S n) * internal_orders ns)).
      rewrite Nat.mul_assoc. reflexivity.
  - cbn [internal_orders advance_slot nth].
    rewrite (IH i ltac:(lia)). nia.
Qed.

Lemma amount_app : forall xs ys, amount (xs ++ ys) = amount xs + amount ys.
Proof. induction xs;intros;cbn [amount app];[reflexivity|rewrite IHxs;lia]. Qed.

Theorem sum_positions : forall (ns : list nat),
  amount (map (fun i => nth i ns 0) (seq 0 (length ns))) = amount ns.
Proof.
  induction ns as [|n ns IH];[reflexivity|].
  cbn [length seq map nth amount].
  rewrite <- seq_shift,map_map. cbn [nth]. now rewrite IH.
Qed.

Lemma count_children : forall (indices : list nat) (choices : nat -> list (list nat)) m,
  length (flat_map (fun i => map (cons i) (choices i)) indices) * m =
    amount (map (fun i => length (choices i) * m) indices).
Proof.
  induction indices as [|i indices IH];intros choices m;[reflexivity|].
  cbn [flat_map amount map]. now rewrite length_app,length_map,Nat.mul_add_distr_r,IH.
Qed.

Lemma sum_weighted : forall (indices : list nat) (f : nat -> nat) m,
  amount (map (fun i => f i * m) indices) = amount (map f indices) * m.
Proof.
  induction indices as [|i indices IH];intros f m;[reflexivity|].
  cbn [map amount]. now rewrite IH,Nat.mul_add_distr_r.
Qed.

Theorem count_routes : forall fuel ns, nonempty_slots ns -> amount ns = fuel ->
  length (routes fuel ns) * internal_orders ns = fact fuel.
Proof.
  induction fuel as [|k IH];intros ns Good Size.
  - apply (amount_zero _ Good) in Size. subst. reflexivity.
  - cbn [routes].
    rewrite (count_children _ (fun i => routes k (advance_slot i ns)) (internal_orders ns)).
    assert (Children : map (fun i => length (routes k (advance_slot i ns)) * internal_orders ns)
      (seq 0 (length ns)) = map (fun i => nth i ns 0 * fact k) (seq 0 (length ns))).
    { apply map_ext_in. intros i Range. apply in_seq in Range.
      assert (Lt : i < length ns) by lia.
      pose proof (advance_cost _ Good i Lt) as Cost.
      pose proof (IH _ (advance_positive _ Good i) ltac:(lia)) as Eq.
      rewrite (remove_action_factor _ Good i Lt). nia. }
    rewrite Children,(sum_weighted _ (fun i => nth i ns 0) (fact k)),sum_positions,Size. reflexivity.
Qed.

Theorem schedules_count : forall ns, nonempty_slots ns ->
  length (schedules ns) * internal_orders ns = fact (amount ns).
Proof. intros. apply count_routes;[assumption|reflexivity]. Qed.

Theorem schedules_upper : forall ns, nonempty_slots ns ->
  length (schedules ns) <= fact (amount ns).
Proof.
  intros * Good. rewrite <- (schedules_count _ Good). pose proof (positive_internal ns). nia.
Qed.

Theorem schedules_nonzero : forall ns, nonempty_slots ns -> 0 < length (schedules ns).
Proof.
  intros * Good. pose proof (positive_factorial (amount ns)) as Pos.
  rewrite <- (schedules_count _ Good) in Pos. nia.
Qed.
