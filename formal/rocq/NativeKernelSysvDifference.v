From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
Import ListNotations.
Local Open Scope Z_scope.

(* Recover the mathematical difference from the observed constant
   and the edge, including the two directions of signed overflow. *)
Definition decoded_difference s dst event :=
  let z := stop_constant s dst event in
  if stop_ok event then z else if z <? 0 then z+2^128 else z-2^128.

Definition overflow_below s v := 0 < constant_at (view (mem v)) s.
Definition overflow_above s v := constant_at (view (mem v)) s < 0.

Theorem setup_ranges : forall s p q dst pc x y,
  valid_setup s p q dst pc x y = true -> fits_i128 x /\ fits_i128 y.
Proof.
  intros * Valid. apply valid_setup_exact in Valid as [_ [_ [_ [_ [_ [X Y]]]]]].
  now rewrite <- !fits_i128_exact.
Qed.

Theorem exact_difference : forall s p q dst pc x y m tls r event,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  machine_stop s p q dst tls (build_input s p q m pc x y) r event ->
  decoded_difference s dst event = x-y.
Proof.
  intros * Valid M R G Hit.
  destruct (setup_readout _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit) as [Ok [Target Value]].
  destruct (setup_ranges _ _ _ _ _ _ _ Valid) as [X Y].
  unfold decoded_difference. rewrite Value,Ok. symmetry. exact (recover_difference _ _ X Y).
Qed.

Theorem exact_success_value : forall s p q dst pc x y m tls r out,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  machine_stop s p q dst tls (build_input s p q m pc x y) r (ResultStored 407 out) ->
  fits_i128 (x-y) /\ constant_at out dst = x-y.
Proof.
  intros * Valid M R G Hit.
  pose proof (proj1 (setup_readout _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit)) as Ok.
  split;[apply fits_i128_exact;exact (eq_sym Ok)|].
  exact (exact_difference _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit).
Qed.

Theorem overflow_direction : forall s p q dst pc x y m tls r v,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  machine_stop s p q dst tls (build_input s p q m pc x y) r (OverflowEdge 246 v) ->
  (below_i128 (x-y) <-> overflow_below s v) /\
  (above_i128 (x-y) <-> overflow_above s v).
Proof.
  intros * Valid M R G Hit.
  destruct (setup_readout _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit) as [Ok [Target Value]].
  destruct (setup_ranges _ _ _ _ _ _ _ Valid) as [X Y].
  change (constant_at (view (mem v)) s = convert (KI 128) (x-y)) in Value.
  unfold overflow_below,overflow_above. rewrite Value.
  exact (conj (negative_from_result _ _ X Y (eq_sym Ok)) (positive_from_result _ _ X Y (eq_sym Ok))).
Qed.

Theorem below_edge_iff : forall s p q dst pc x y m tls r,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  ((exists v, machine_stop s p q dst tls (build_input s p q m pc x y) r (OverflowEdge 246 v) /\
    overflow_below s v) <-> below_i128 (x-y)).
Proof.
  intros * Valid M R G. split.
  - intros (v & Hit & Low). exact (proj2 (proj1 (overflow_direction _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit)) Low).
  - intro Below. pose proof (proj2 (setup_stop_exact _ _ _ _ _ _ _ _ _ _ Valid M R G)) as Edge.
    destruct (proj2 Edge (proj2 (outside_i128 _) (or_introl Below))) as [v Hit].
    exists v. exact (conj Hit (proj1 (proj1 (overflow_direction _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit)) Below)).
Qed.

Theorem above_edge_iff : forall s p q dst pc x y m tls r,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  ((exists v, machine_stop s p q dst tls (build_input s p q m pc x y) r (OverflowEdge 246 v) /\
    overflow_above s v) <-> above_i128 (x-y)).
Proof.
  intros * Valid M R G. split.
  - intros (v & Hit & High). exact (proj2 (proj2 (overflow_direction _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit)) High).
  - intro Above. pose proof (proj2 (setup_stop_exact _ _ _ _ _ _ _ _ _ _ Valid M R G)) as Edge.
    destruct (proj2 Edge (proj2 (outside_i128 _) (or_intror Above))) as [v Hit].
    exists v. exact (conj Hit (proj1 (proj2 (overflow_direction _ _ _ _ _ _ _ _ _ _ _ Valid M R G Hit)) Above)).
Qed.
