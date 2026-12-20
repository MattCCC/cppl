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
From CppL Require Import NativeKernelTraceExtension.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Matched.
Variables (p : next_pick) (us : list operand) (q : next_pick) (vs : list operand) (s : state).
Hypothesis Match : same_trace p us q vs s.

Theorem trace_probes : forall d, probe p us d s = probe q vs d s.
Proof. intros. exact (proj2 (Match d) (list rv) (@ret (list rv))). Qed.

Theorem trace_stops : forall d cause, stopped p us d s cause <-> stopped q vs d s cause.
Proof.
  intros. rewrite <- !probe_interrupted,trace_probes. reflexivity.
Qed.

Theorem trace_values : forall d, gathered p (length us) [] us d s <->
  gathered q (length vs) [] vs d s.
Proof. intros. rewrite !probe_gathered,trace_probes. reflexivity. Qed.

Theorem trace_completion : forall A k o,
  ends (adaptive_order A p us k) s o <-> ends (adaptive_order A q vs k) s o.
Proof.
  intros. unfold ends. split;intros [n Done];exists n;intros d High;
    [rewrite <- (proj2 (Match d))|rewrite (proj2 (Match d))];now apply Done.
Qed.

Theorem trace_touched : same_slots us vs -> forall d,
  same_slots (touched (itinerary p us d s) us) (touched (itinerary q vs d s) vs) /\
  same_slots (pending (itinerary p us d s) us) (pending (itinerary q vs d s) vs).
Proof.
  intros Both d. rewrite (proj1 (Match d)). now apply slot_partition.
Qed.

Theorem trace_computed : same_slots us vs -> forall d t xs,
  computed d (touched (itinerary p us d s) us) s t xs <->
  computed d (touched (itinerary q vs d s) vs) s t xs.
Proof.
  intros Both d t xs. pose proof (proj1 (trace_touched Both d)) as Seen.
  split;intro C;[exact (slot_computed _ _ _ _ _ C _ Seen)|
    exact (slot_computed _ _ _ _ _ C _ (slots_sym _ _ Seen))].
Qed.

Theorem trace_parameters : forall d t args, probe p us d s = Some (Returned t args) ->
  length args = length us /\ length args = length vs /\
  fetch (itinerary p us d s) args = fetch (itinerary q vs d s) args.
Proof.
  intros * Step. pose proof (proj1 (proj2 (probe_parameters _ _ _ _ _ _ Step))) as Size.
  rewrite trace_probes in Step.
  split;[assumption|]. split;[exact (proj1 (proj2 (probe_parameters _ _ _ _ _ _ Step)))|].
  now rewrite (proj1 (Match d)).
Qed.

Theorem trace_first_stop : forall d cause, stopped p us d s cause ->
  first_stop d s (touched (itinerary q vs d s) vs) cause.
Proof. intros * Stop. exact (proj1 (proj1 (trace_stops d cause) Stop)). Qed.

End Matched.

Theorem slot_traces : forall A us vs k s, same_slots us vs -> steady_arguments us ->
  by_arrangement A us k s (eventually_answers A) ->
  forall q, exists plan, valid_positions (length us) plan /\
    same_trace q vs (scripted plan) us s.
Proof.
  intros * Both Good Ready q.
  pose proof (slots_answers A us vs k k s Both (fun _ _ _ => eq_refl) Ready) as R.
  destruct (profile_uniform A vs k s R) as [n Done].
  destruct (Done n (le_n _) q) as [o Step].
  exact (trace_transport _ _ _ _ _ _ _ _ (slots_sym _ _ Both) (slots_steady _ _ Both Good) Step).
Qed.

Theorem slot_traces_both : forall A us vs k s, same_slots us vs -> steady_arguments us ->
  by_arrangement A us k s (eventually_answers A) ->
  (forall p, exists plan, valid_positions (length vs) plan /\
    same_trace p us (scripted plan) vs s) /\
  (forall q, exists plan, valid_positions (length us) plan /\
    same_trace q vs (scripted plan) us s).
Proof.
  intros * Both Good Ready. split;[|exact (slot_traces _ _ _ _ _ Both Good Ready)].
  exact (slot_traces A vs us k s (slots_sym _ _ Both) (slots_steady _ _ Both Good)
    (slots_answers A us vs k k s Both (fun _ _ _ => eq_refl) Ready)).
Qed.
