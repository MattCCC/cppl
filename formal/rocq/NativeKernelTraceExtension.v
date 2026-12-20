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
From CppL Require Import NativeKernelOrderCoupling.
From CppL Require Import NativeKernelSlotProfiles.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma follows_prefix : forall pick offset ps qs, follows pick offset (ps ++ qs) ->
  follows pick offset ps.
Proof.
  intros * Run i pos Hit. apply (Run i pos). rewrite nth_error_app1;[assumption|].
  apply nth_error_Some. congruence.
Qed.

Lemma follows_suffix : forall pick offset ps qs, follows pick offset (ps ++ qs) ->
  follows pick (offset + length ps) qs.
Proof.
  intros * Run i pos Hit history s head rest Size.
  apply (Run (length ps+i) pos).
  - rewrite nth_error_app2;[|lia]. now replace (length ps+i-length ps) with i by lia.
  - lia.
Qed.

Theorem prefix_replay : forall p q fuel history us d s,
  follows q (length history) (attempts p fuel history us d s) ->
  attempts p fuel history us d s = attempts q fuel history us d s /\
  forall A k, choose_remaining A p fuel history us k d s =
    choose_remaining A q fuel history us k d s.
Proof.
  intros p q fuel. induction fuel as [|fuel IH];intros history [|x xs] d s Follow;
    try solve [split;reflexivity].
  cbn [attempts choose_remaining] in *.
  destruct (take_operand (p history s x xs) x xs) as [[ls u] rs] eqn:Pick.
  rewrite (Follow 0 (length ls) eq_refl history s x xs ltac:(lia)).
  rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))).
  unfold advance,chain. destruct (act u d s) as [[t r|t e| |]|];try solve [split;reflexivity].
  destruct (IH (r::history) (ls ++ rs) d t (follows_next _ _ _ _ Follow)) as [Order Run].
  split;[now rewrite Order|]. intros A k. apply Run.
Qed.

Theorem script_extension : forall pick us d s suffix,
  let other := scripted (itinerary pick us d s ++ suffix) in
  itinerary pick us d s = itinerary other us d s /\
  forall A k, adaptive_order A pick us k d s = adaptive_order A other us k d s.
Proof.
  intros pick us d s suffix other.
  exact (prefix_replay pick other (length us) [] us d s
    (follows_prefix other 0 _ suffix (script_follows _))).
Qed.

Theorem every_depth_prefix : forall A pick us k d s o, steady_arguments us ->
  adaptive_order A pick us k d s = Some o -> forall j,
  exists suffix, itinerary pick us d s = itinerary pick us j s ++ suffix.
Proof.
  intros * Good Done j. destruct (Nat.le_gt_cases j d) as [Le|Gt].
  - exact (attempts_grow pick (length us) [] us j d s Good Le).
  - exists []. rewrite app_nil_r. symmetry.
    exact (attempts_final _ _ _ _ _ _ _ _ _ Good Done j ltac:(lia)).
Qed.

Definition same_trace pick us q vs s :=
  forall d, itinerary pick us d s = itinerary q vs d s /\
    forall A k, adaptive_order A pick us k d s = adaptive_order A q vs k d s.

Theorem trace_extension : forall A pick us k d s o, steady_arguments us ->
  adaptive_order A pick us k d s = Some o -> forall suffix,
  same_trace pick us (scripted (itinerary pick us d s ++ suffix)) us s.
Proof.
  intros * Good Done suffix j.
  destruct (every_depth_prefix _ _ _ _ _ _ _ Good Done j) as [extra Prefix].
  rewrite Prefix,<- app_assoc. apply script_extension.
Qed.

Theorem full_script : forall A pick us k d s o, steady_arguments us ->
  adaptive_order A pick us k d s = Some o ->
  exists plan, valid_positions (length us) plan /\
    same_trace pick us (scripted plan) us s.
Proof.
  intros * Good Done.
  destruct (itinerary_prefix pick us d s) as [suffix Inside].
  exists (itinerary pick us d s ++ suffix). split;[now apply ballot_membership|].
  exact (trace_extension _ _ _ _ _ _ _ Good Done suffix).
Qed.

Lemma same_trace_sym : forall pick us q vs s, same_trace pick us q vs s ->
  same_trace q vs pick us s.
Proof.
  intros * Eq d. destruct (Eq d) as [Order Run]. split;[now symmetry|].
  intros. symmetry. apply Run.
Qed.

Lemma same_trace_trans : forall p us q vs r ws s,
  same_trace p us q vs s -> same_trace q vs r ws s -> same_trace p us r ws s.
Proof.
  intros * PQ QR d. destruct (PQ d) as [Order Run]. destruct (QR d) as [Order' Run'].
  split;[congruence|]. intros. now rewrite Run,Run'.
Qed.

Theorem trace_coupling : forall p us q vs, coupled p q -> same_slots us vs ->
  forall s, same_trace p us q vs s.
Proof.
  intros * C Both s d. split;[now apply coupled_itinerary|].
  intros A k. exact (coupled_order A _ _ _ _ C Both k k (fun _ _ _ => eq_refl) d s).
Qed.

Theorem trace_transport : forall A p us vs k s d o, same_slots us vs ->
  steady_arguments us -> adaptive_order A p us k d s = Some o ->
  exists plan, valid_positions (length vs) plan /\ same_trace p us (scripted plan) vs s.
Proof.
  intros * Both Good Done.
  destruct (full_script _ _ _ _ _ _ _ Good Done) as (plan & Valid & Same).
  exists plan. split;[now rewrite <- (slots_length _ _ Both)|].
  exact (same_trace_trans _ _ _ _ _ _ _ Same (trace_coupling _ _ _ _ (coupled_scripted _) Both s)).
Qed.
