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
From CppL Require Import NativeKernelSysvRecorded.
From CppL Require Import NativeKernelSysvEndpoints.
Import ListNotations.
Local Open Scope Z_scope.

Theorem layout_realization : forall s p q dst pc d m tls r,
  independent_layout s p q dst = true -> word pc -> difference_fits d ->
  data_words m -> data_words r -> word (tls 40) ->
  exists! event,
    machine_stop s p q dst tls
      (build_input s p q m pc (left_endpoint d) (right_witness d)) r event /\
    recorded_difference s dst event d.
Proof.
  intros * Place PC D M R G. pose proof (endpoints_valid _ _ _ _ _ _ Place PC D) as Setup.
  destruct (setup_unique_stop _ _ _ _ _ _ _ Setup m tls r M R G) as [e [Hit Only]].
  exists e. split; [split;[exact Hit|]|intros f [Other _];now apply Only].
  exists p,q,pc,(left_endpoint d),(right_witness d),m,tls,r.
  split; [exact Setup|]. split;[exact M|]. split;[exact R|]. split;[exact G|].
  split;[exact Hit|symmetry;apply endpoints_exact].
Qed.

Definition zero_bank : bank := fun _ => 0.
Theorem zero_bank_words : data_words zero_bank.
Proof. unfold data_words,zero_bank,word,radix. intros;lia. Qed.

Theorem layout_onto : forall s p q dst d,
  independent_layout s p q dst = true -> difference_fits d ->
  exists event, recorded_difference s dst event d.
Proof.
  intros * L D.
  destruct (layout_realization _ _ _ _ 0 d zero_bank zero_bank zero_bank L
    (zero_bank_words 0) D zero_bank_words zero_bank_words (zero_bank_words 40))
    as [event [[_ Hit] _]]. now exists event.
Qed.

Theorem layout_range_exact : forall s p q dst d,
  independent_layout s p q dst = true ->
  ((exists event, recorded_difference s dst event d) <-> difference_fits d).
Proof.
  intros * L. split.
  - intros [e Hit]. exact (recorded_bound _ _ _ _ Hit).
  - exact (layout_onto _ _ _ _ _ L).
Qed.

Theorem layout_move : forall s dst event d t p q target,
  recorded_difference s dst event d -> independent_layout t p q target = true ->
  exists other, recorded_difference t target other d.
Proof. intros * Hit L. exact (layout_onto _ _ _ _ _ L (recorded_bound _ _ _ _ Hit)). Qed.
