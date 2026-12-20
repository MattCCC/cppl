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
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
Import ListNotations.
Local Open Scope Z_scope.

(* Hide the physical addresses, caller registers, guard and
   unobserved memory once the invocation has been checked. *)
Definition recorded_difference s dst event d :=
  exists p q pc x y m tls r,
    valid_setup s p q dst pc x y = true /\ data_words m /\ data_words r /\ word (tls 40) /\
    machine_stop s p q dst tls (build_input s p q m pc x y) r event /\ d = x-y.

Theorem recorded_value : forall s dst event d,
  recorded_difference s dst event d ->
  stop_observation s dst event (convert (KI 128) d) (in_kind (KI 128) d).
Proof.
  intros * (p & q & pc & x & y & m & tls & r & Good & M & R & G & Hit & ->).
  pose proof (proj1 (setup_execution _ _ _ _ _ _ _ Good m tls r plain_platform M R G)) as Run.
  destruct (observed_stop _ _ _ _ _ _ _ _ _ Run) as [other [Same Value]].
  rewrite (unique_machine_stop _ _ _ _ _ _ _ _ _ Hit Same). exact Value.
Qed.

Theorem recorded_exact : forall s dst event d,
  recorded_difference s dst event d -> decoded_difference s dst event = d.
Proof.
  intros * (p & q & pc & x & y & m & tls & r & Good & M & R & G & Hit & ->).
  exact (exact_difference _ _ _ _ _ _ _ _ _ _ _ Good M R G Hit).
Qed.

Theorem recorded_bound : forall s dst event d,
  recorded_difference s dst event d -> -(2^128) < d < 2^128.
Proof.
  intros * (p & q & pc & x & y & m & tls & r & Good & M & R & G & Hit & ->).
  destruct (setup_ranges _ _ _ _ _ _ _ Good) as [X Y]. exact (difference_range _ _ X Y).
Qed.

Theorem normal_output_exact : forall s dst pc out d,
  recorded_difference s dst (ResultStored pc out) d ->
  pc = 407 /\ fits_i128 d /\ returned_bytes out dst 0 d.
Proof.
  intros * Hit. destruct (recorded_value _ _ _ _ Hit) as (PC & Ok & Data).
  rewrite (convert_in_kind _ _ Ok) in Data.
  exact (conj PC (conj (proj1 (fits_i128_exact d) Ok) Data)).
Qed.

Theorem error_output_exact : forall s dst pc v d,
  recorded_difference s dst (OverflowEdge pc v) d ->
  pc = 246 /\ (below_i128 d \/ above_i128 d) /\
    spells true (KI 128) (octets 16 (view (mem v)) (s+16)) (convert (KI 128) d).
Proof.
  intros * Hit. destruct (recorded_value _ _ _ _ Hit) as (PC & Bad & Data).
  exact (conj PC (conj (proj1 (outside_i128 d) Bad) Data)).
Qed.

Theorem recorded_no_zero_error : forall s dst pc v d,
  recorded_difference s dst (OverflowEdge pc v) d -> constant_at (view (mem v)) s <> 0.
Proof.
  intros * Hit Zero. pose proof (recorded_exact _ _ _ _ Hit) as Eq.
  pose proof (recorded_bound _ _ _ _ Hit) as Bound.
  change ((if constant_at (view (mem v)) s <? 0 then constant_at (view (mem v)) s + 2^128
    else constant_at (view (mem v)) s - 2^128) = d) in Eq.
  rewrite Zero in Eq. change (- (2^128) = d) in Eq. lia.
Qed.
