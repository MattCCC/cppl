From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition tick (s : state) := State (memory s) (S (next s)).

Lemma release_blind : forall A (m : exec A), heap_blind m ->
  forall s v d, close_value (next s) m d (extended s v) = m d (tick s).
Proof.
  intros * Blind [M n] v d. destruct (Blind d (S n)) as [o Step].
  unfold close_value, extended,tick. cbn [next memory]. rewrite !Step.
  destruct o as [[| | |]|]; try reflexivity;
    cbn [option_map framed release memory next]; now rewrite Nat.eqb_refl.
Qed.

Lemma ignore_slot : forall A (m : exec A), heap_blind m ->
  forall v d s, with_cell v (fun _ => m) d s = m d (tick s).
Proof. intros. rewrite <- opened_value. now apply release_blind. Qed.

Definition readable_value v :=
  match v with VUninit _ | VMoved => false | _ => true end.

Lemma loaded_at : forall v s p d, readable_value v = true ->
  fetch (memory s) p = Some v -> load p d s = Some (Returned s v).
Proof. intros * Good Hit. unfold load. rewrite Hit. destruct v; try discriminate; reflexivity. Qed.

Lemma read_second : forall s x y d, readable_value y = true ->
  let t := extended (extended s x) y in load (at_cell (S (next s))) d t = Some (Returned t y).
Proof.
  intros * Good. apply loaded_at; [assumption|].
  unfold fetch, at_cell, extended. cbn [memory next root lookup]. now rewrite Nat.eqb_refl.
Qed.

Lemma read_first : forall s x y d, readable_value x = true ->
  let t := extended (extended s x) y in load (at_cell (next s)) d t = Some (Returned t x).
Proof.
  intros * Good. apply loaded_at; [assumption|].
  assert (Diff : (next s =? S (next s))%nat = false) by (apply Nat.eqb_neq; lia).
  unfold fetch, at_cell, extended. cbn [memory next root lookup]. now rewrite Diff, Nat.eqb_refl.
Qed.

Definition load_two (op : value -> value -> exec rv) p q :=
  chain (load p) (fun a => chain (load q) (op a)).

Definition first_then_second x y (k : place -> place -> exec rv) :=
  with_cell x (fun p => with_cell y (fun q => k p q)).
Definition second_then_first x y (k : place -> place -> exec rv) :=
  with_cell y (fun q => with_cell x (fun p => k p q)).

Theorem forward_slots : forall x y op, readable_value x = true -> readable_value y = true ->
  heap_blind (op x y) -> forall d s,
  first_then_second x y (load_two op) d s = op x y d (tick (tick s)).
Proof.
  intros * X Y Blind d s. unfold first_then_second. rewrite <- opened_value.
  unfold close_value. rewrite <- opened_value. unfold close_value,load_two,chain.
  change (next (extended s x)) with (S (next s)).
  rewrite (read_first s x y d X), (read_second s x y d Y).
  destruct s as [M n]. destruct (Blind d (S (S n))) as [o Step].
  unfold extended,tick. cbn [memory next]. rewrite !Step.
  destruct o as [[| | |]|]; try reflexivity; cbn [option_map framed release next memory];
    rewrite Nat.eqb_refl; cbn [release memory next]; try rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem reverse_slots : forall x y op, readable_value x = true -> readable_value y = true ->
  heap_blind (op x y) -> forall d s,
  second_then_first x y (load_two op) d s = op x y d (tick (tick s)).
Proof.
  intros * X Y Blind d s. unfold second_then_first. rewrite <- opened_value.
  unfold close_value. rewrite <- opened_value. unfold close_value,load_two,chain.
  change (next (extended s y)) with (S (next s)).
  rewrite (read_second s y x d X), (read_first s y x d Y).
  destruct s as [M n]. destruct (Blind d (S (S n))) as [o Step].
  unfold extended,tick. cbn [memory next]. rewrite !Step.
  destruct o as [[| | |]|]; try reflexivity; cbn [option_map framed release next memory];
    rewrite Nat.eqb_refl; cbn [release memory next]; try rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem slot_exchange : forall x y op, readable_value x = true -> readable_value y = true ->
  heap_blind (op x y) -> forall d s,
  first_then_second x y (load_two op) d s = second_then_first x y (load_two op) d s.
Proof. intros. rewrite forward_slots,reverse_slots; auto. Qed.
