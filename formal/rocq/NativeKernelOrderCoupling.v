From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderDepthTest.
From CppL Require Import NativeKernelOrderProfiles NativeKernelScheduleTransport NativeKernelExactSlots NativeKernelTrialTransport NativeKernelOrderPartition NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
From CppL Require Import NativeKernelOrderSlots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A raw next_pick can inspect the particular operand closures. Reusing an
   index decision on related slots needs a premise. It holds in particular
   for policies using state, history, arity or observed action results. *)
Definition coupled (p q : next_pick) :=
  forall history s x xs y ys, same_slots (x::xs) (y::ys) ->
    p history s x xs = q history s y ys.

Definition state_choice (f : list rv -> state -> nat -> nat) : next_pick :=
  fun history s _ tail => f history s (S (length tail)).

Definition observed_choice (depth : nat)
  (f : list rv -> state -> list (option (outcome state rv)) -> nat) : next_pick :=
  fun history s x xs => f history s (map (fun u => act u depth s) (x::xs)).

Lemma coupled_scripted : forall plan, coupled (scripted plan) (scripted plan).
Proof. intros plan history s x xs y ys Both. reflexivity. Qed.

Theorem coupled_state : forall f, coupled (state_choice f) (state_choice f).
Proof.
  intros f history s x xs y ys Both. unfold state_choice.
  f_equal. exact (slots_length _ _ Both).
Qed.

Lemma observed_actions : forall us vs, same_slots us vs -> forall d s,
  map (fun u => act u d s) us = map (fun u => act u d s) vs.
Proof.
  intros * Both. induction Both as [|u v us vs Step _ IH];intros d s;[reflexivity|].
  cbn [map]. now rewrite (Step d s),IH.
Qed.

Theorem coupled_observed : forall d f, coupled (observed_choice d f) (observed_choice d f).
Proof.
  intros d f history s x xs y ys Both. unfold observed_choice.
  now rewrite (observed_actions _ _ Both d s).
Qed.

Theorem coupled_sym : forall p q, coupled p q -> coupled q p.
Proof. intros * C h s x xs y ys Both. symmetry. apply C. now apply slots_sym. Qed.

Lemma slots_refl : forall us, same_slots us us.
Proof. induction us;constructor;[intros d s;reflexivity|assumption]. Qed.

Lemma coupled_trans : forall p q r, coupled p q -> coupled q r -> coupled p r.
Proof.
  intros * PQ QR h s x xs y ys Both.
  transitivity (q h s y ys);[now apply PQ|apply QR;apply slots_refl].
Qed.

Theorem coupled_remaining : forall A p q fuel, coupled p q ->
  forall history us vs, same_slots us vs ->
  same_evaluation A (choose_remaining A p fuel history us) (choose_remaining A q fuel history vs).
Proof.
  intros A p q fuel C. induction fuel as [|fuel IH];intros history us vs Both k h K d s;
    destruct us as [|x xs],vs as [|y ys];try solve [inversion Both];try apply K;try reflexivity.
  cbn [choose_remaining]. rewrite (C history s x xs y ys Both).
  destruct (take_operand (q history s y ys) x xs) as [[ls u] rs] eqn:Pick.
  destruct (take_operand (q history s y ys) y ys) as [[l v] r] eqn:Pick'.
  destruct (slot_choice _ _ _ _ _ _ _ _ _ _ _ Both Pick Pick') as [L [Step R]].
  unfold advance,chain. rewrite (Step d s).
  destruct (act v d s) as [[t a|t e| |]|];try reflexivity.
  apply (IH _ _ _ (slot_tail _ _ _ _ L R)). intros values.
  unfold splice. rewrite (slots_length _ _ L). apply K.
Qed.

Theorem coupled_order : forall A p q us vs,
  coupled p q -> same_slots us vs ->
  same_evaluation A (adaptive_order A p us) (adaptive_order A q vs).
Proof.
  intros * C Both. unfold adaptive_order. rewrite (slots_length _ _ Both).
  now apply coupled_remaining.
Qed.

Theorem coupled_attempts : forall p q fuel, coupled p q ->
  forall history us vs, same_slots us vs -> forall d s,
  attempts p fuel history us d s = attempts q fuel history vs d s.
Proof.
  intros p q fuel C. induction fuel as [|fuel IH];intros history us vs Both d s;
    destruct us as [|x xs],vs as [|y ys];try solve [inversion Both];try reflexivity.
  cbn [attempts]. rewrite (C history s x xs y ys Both).
  destruct (take_operand (q history s y ys) x xs) as [[ls u] rs] eqn:Pick.
  destruct (take_operand (q history s y ys) y ys) as [[l v] r] eqn:Pick'.
  destruct (slot_choice _ _ _ _ _ _ _ _ _ _ _ Both Pick Pick') as [L [Step R]].
  rewrite (Step d s),(slots_length _ _ L).
  destruct (act v d s) as [[t a|t e| |]|];try reflexivity.
  f_equal. apply IH. now apply slot_tail.
Qed.

Theorem coupled_itinerary : forall p q us vs,
  coupled p q -> same_slots us vs -> forall d s,
  itinerary p us d s = itinerary q vs d s.
Proof.
  intros * C Both d s. unfold itinerary. rewrite (slots_length _ _ Both).
  now apply coupled_attempts.
Qed.

Theorem coupled_probe : forall p q us vs, coupled p q -> same_slots us vs ->
  interchangeable (probe p us) (probe q vs).
Proof.
  intros * C Both. apply (coupled_order (list rv) _ _ _ _ C Both).
  intros args d s. reflexivity.
Qed.
