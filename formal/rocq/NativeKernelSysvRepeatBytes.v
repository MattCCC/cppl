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
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelSysvRecorded NativeKernelSysvEndpoints NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical NativeKernelSysvInverse NativeKernelSysvOctets NativeKernelSysvShape.
From CppL Require Import NativeKernelSysvVacancy NativeKernelSysvFeasible NativeKernelSysvSourceBytes.
From CppL Require Import NativeKernelSysvClassification NativeKernelSysvReplayExact.
From CppL Require Import NativeKernelSysvByteReplay.
From CppL Require Import NativeKernelSysvByteIsolation NativeKernelSysvResultMemory.
Import ListNotations.
Local Open Scope Z_scope.

Definition preserved_bytes p q b next :=
  byte_memory next /\
  octets 32 next p = octets 32 b p /\
  octets 32 next q = octets 32 b q.

Theorem preserve_prefix : forall n k a b p,
  octets (n+k) a p = octets (n+k) b p ->
  octets n a p = octets n b p.
Proof.
  induction n;[reflexivity|]. intros * E.
  cbn [Nat.add octets] in *. injection E as H T. rewrite H. f_equal.
  exact (IHn _ _ _ _ T).
Qed.

Theorem preserve_suffix : forall n k a b p,
  octets (n+k) a p = octets (n+k) b p ->
  octets k a (p+Z.of_nat n) = octets k b (p+Z.of_nat n).
Proof.
  induction n.
  - intros * E. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact E.
  - intros * E. cbn [Nat.add octets] in E. injection E as H T.
    replace (p+Z.of_nat (S n)) with (p+1+Z.of_nat n) by lia.
    exact (IHn _ _ _ _ T).
Qed.

Theorem argument_preserved : forall b next p x,
  octets 32 next p = octets 32 b p ->
  (argument_bytes next p x <-> argument_bytes b p x).
Proof.
  intros * E. unfold argument_bytes,zero_root.
  rewrite (preserve_prefix 8 24 _ _ _ E).
  pose proof (preserve_suffix 16 16 _ _ _ E) as Value.
  change (Z.of_nat 16) with 16 in Value. now rewrite Value.
Qed.

Theorem preserved_transitive : forall p q a b c,
  preserved_bytes p q a b -> preserved_bytes p q b c -> preserved_bytes p q a c.
Proof.
  intros * [_ [P Q]] [C [X Y]]. exact (conj C (conj (eq_trans X P) (eq_trans Y Q))).
Qed.

Theorem completed_preserves : forall s p q dst tls b r e,
  placed_arguments s p q dst -> output_excludes dst p q = true ->
  byte_memory b -> data_words r -> word (tls 40) ->
  replay_bytes s p q dst tls b r = Some (CompletedBlock e) ->
  preserved_bytes p q b (last_bytes (as_stop e)).
Proof.
  intros * P Clear B R G E. exact (conj (byte_replay_memory _ _ _ _ _ _ _ _ P B R G E)
    (replay_arguments _ _ _ _ _ _ _ _ P B R G E Clear)).
Qed.
