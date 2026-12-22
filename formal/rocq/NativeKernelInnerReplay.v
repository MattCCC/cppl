From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelMaskedExact NativeKernelSpendingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma inner_replay : forall A u v (m : exec rv) s x,
  reads_now (act u) s x -> (forall d, m d s = act v d s) ->
  forall order run, arranged A [u;replay_operand v m] order run ->
    forall k, exists order' run', arranged A [u;v] order' run' /\
      forall d, run k d s = run' k d s.
Proof.
  intros * Left Equiv order run Plan k.
  destruct (two_runs A u (replay_operand v m) order run Plan k) as [L|R].
  - exists [u;v],(in_turn false [u;v]). split;[apply source_order|].
    intros d. rewrite L. cbn [in_turn replay_operand act]. unfold chain. now rewrite Left,Equiv.
  - assert (Swap : arranged A [u;v] [v;u]
      (fun z => chain (act v) (fun b => chain (act u) (fun a => z [a;b])))).
    { exact (choose_argument A [u] v [] [u] _ (source_order A [u])). }
    eexists;eexists. split;[exact Swap|]. intros d. rewrite R. cbn [replay_operand act].
    unfold chain. now rewrite Equiv.
Qed.

Theorem nested_replay : forall A E u v (m : exec rv) s x,
  let s' := if free false [u;v] then NativeCxxOrderBridge.begun [u;v] s else s in
  reads_now (act u) s' x -> (forall d, m d s' = act v d s') ->
  @same_depth_orders A E [u;v] s ->
  exists h, forall d, h <= d -> forall order run,
    arranged A [u;replay_operand v m] order run ->
    forall k, operands E false [u;v] k d s = run k d s'.
Proof.
  intros A E u v m s x s' One Both [h Same]. exists h. intros d Le order run Plan k.
  destruct (inner_replay A u v m s' x One Both order run Plan k) as (xs & alt & Ready & Eq).
  rewrite (Eq d). exact (Same d Le xs alt Ready k).
Qed.

(* Where an operand is moved from every order starts in the state of the call. *)
Lemma nested_replay_moved : forall A E u v (m : exec rv) s x, free false [u;v] = false ->
  reads_now (act u) s x -> (forall d, m d s = act v d s) ->
  @same_depth_orders A E [u;v] s ->
  exists h, forall d, h <= d -> forall order run,
    arranged A [u;replay_operand v m] order run ->
    forall k, operands E false [u;v] k d s = run k d s.
Proof.
  intros A E u v m s x Moved One Both Depth.
  pose proof (nested_replay A E u v m s x) as Replay. cbv zeta in Replay. rewrite Moved in Replay.
  exact (Replay One Both Depth).
Qed.

Lemma nested_post : forall A E u v (m : exec rv) s x,
  let s' := if free false [u;v] then NativeCxxOrderBridge.begun [u;v] s else s in
  reads_now (act u) s' x -> (forall d, m d s' = act v d s') ->
  @same_depth_orders A E [u;v] s ->
  forall order run, arranged A [u;replay_operand v m] order run ->
  forall k Q X, wp (operands E false [u;v] k) Q X s -> wp (run k) Q X s'.
Proof.
  intros A E u v m s x s' One Both Depth order run Plan k Q X [o [[b End] Post]]. unfold s' in *.
  destruct (nested_replay A E u v m s x One Both Depth) as [h Same].
  exists o. split;[|exact Post]. exists (b+h). intros d Le.
  rewrite <- (Same d ltac:(lia) order run Plan k). apply End;lia.
Qed.
