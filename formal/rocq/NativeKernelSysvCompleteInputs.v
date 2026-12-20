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
Import ListNotations.
Local Open Scope Z_scope.

(* One numerical setup determines the input image, branch and result.
   Data beyond the declared input and output slots is arbitrary. *)
Theorem setup_execution : forall s p q dst pc x y,
  valid_setup s p q dst pc x y = true -> forall m tls r refuse,
  data_words m -> data_words r -> word (tls 40) ->
  let n := build_input s p q m pc x y in
  invocation_at s p q dst tls n r (convert (KI 128) (x-y)) (in_kind (KI 128) (x-y)) /\
  interpreted_result refuse x y.
Proof.
  intros * Valid m tls r refuse M R G n.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid m M) as (N & Pc & [P L] & [Q H]).
  pose proof (proj1 (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)) as Placed.
  pose proof (placed_constant_method _ _ _ _ _ _ _ refuse Placed N R G P Q) as Both.
  now rewrite L,H in Both.
Qed.

Theorem setup_unique_stop : forall s p q dst pc x y,
  valid_setup s p q dst pc x y = true -> forall m tls r,
  data_words m -> data_words r -> word (tls 40) ->
  exists! event, machine_stop s p q dst tls (build_input s p q m pc x y) r event.
Proof.
  intros * Valid m tls r M R G.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid m M) as (N & Pc & [P L] & [Q H]).
  pose proof (proj1 (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)) as Placed.
  exact (placed_stop _ _ _ _ _ _ _ Placed N R G P Q).
Qed.

Theorem setup_readout : forall s p q dst pc x y m tls r event,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  machine_stop s p q dst tls (build_input s p q m pc x y) r event ->
  stop_ok event = in_kind (KI 128) (x-y) /\
  stop_pc event = (if in_kind (KI 128) (x-y) then 407 else 246) /\
  stop_constant s dst event = convert (KI 128) (x-y).
Proof.
  intros * Valid M R G Hit.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid m M) as (N & Pc & [P L] & [Q H]).
  pose proof (proj1 (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)) as Placed.
  pose proof (machine_readout _ _ _ _ _ _ _ _ Placed N R G P Q Hit) as Read.
  cbv zeta in Read. unfold field_difference in Read. now rewrite L,H in Read.
Qed.

Theorem setup_preserved : forall s p q dst pc x y m tls r event,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  machine_stop s p q dst tls (build_input s p q m pc x y) r event ->
  let n := build_input s p q m pc x y in
  octets 32 (last_bytes event) p = octets 32 (view n) p /\
  octets 32 (last_bytes event) q = octets 32 (view n) q.
Proof.
  intros * Valid M R G Hit.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid m M) as (N & Pc & [P L] & [Q H]).
  apply valid_setup_exact in Valid as [Placed [A [B _]]].
  assert (Clear : output_excludes dst p q = true) by (unfold output_excludes;now rewrite A,B).
  exact (preserved_inputs _ _ _ _ _ _ _ _ Placed Clear N R G P Q Hit).
Qed.

Theorem setup_stop_exact : forall s p q dst pc x y m tls r,
  valid_setup s p q dst pc x y = true -> data_words m -> data_words r -> word (tls 40) ->
  let n := build_input s p q m pc x y in
  ((exists out, machine_stop s p q dst tls n r (ResultStored 407 out)) <->
    in_kind (KI 128) (x-y) = true) /\
  ((exists v, machine_stop s p q dst tls n r (OverflowEdge 246 v)) <->
    in_kind (KI 128) (x-y) = false).
Proof.
  intros * Valid M R G n.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid m M) as (N & Pc & [P L] & [Q H]).
  pose proof (proj1 (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)) as Placed.
  unfold n. rewrite (machine_success _ _ _ _ _ _ _ Placed N R G P Q),
    (machine_overflow _ _ _ _ _ _ _ Placed N R G P Q).
  unfold field_difference. rewrite L,H. now split.
Qed.
