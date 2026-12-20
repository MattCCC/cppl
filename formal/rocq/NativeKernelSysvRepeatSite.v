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
From CppL Require Import NativeKernelSysvRepeatBytes NativeKernelSysvCuts NativeKernelSysvByteFields.
Import ListNotations.
Local Open Scope Z_scope.

(* A caller supplies the stack, return registers and TLS at each
   entry. Memory is threaded unchanged between successive calls. *)
Record call_site := Site { stack_at : Z; output_at : Z; tls_at : bank; regs_at : bank }.

Definition usable_site p q site :=
  placed_arguments (stack_at site) p q (output_at site) /\
  output_excludes (output_at site) p q = true /\
  data_words (regs_at site) /\ word (tls_at site 40).

Definition call_at_site p q b site :=
  replay_bytes (stack_at site) p q (output_at site) (tls_at site) b (regs_at site).

Definition snapshot_at site e := observe_fields (stack_at site) (output_at site) (as_stop e).
Definition next_bytes e := last_bytes (as_stop e).
Definition stable_inputs p q b x y :=
  byte_memory b /\ argument_bytes b p x /\ argument_bytes b q y.

Local Opaque replay_machine.

Theorem site_defined : forall p q b x y site,
  usable_site p q site -> stable_inputs p q b x y ->
  exists e, call_at_site p q b site = Some (CompletedBlock e).
Proof.
  intros * [P [_ [R G]]] [B [[X _] [Y _]]].
  exact (proj2 (byte_call_completed _ _ _ _ _ _ _ P B R G) (conj X Y)).
Qed.

Theorem site_preserved : forall p q b site e,
  usable_site p q site -> byte_memory b ->
  call_at_site p q b site = Some (CompletedBlock e) ->
  preserved_bytes p q b (next_bytes e).
Proof.
  intros * [P [Clear [R G]]] B E. unfold call_at_site in E.
  exact (completed_preserves _ _ _ _ _ _ _ _ P Clear B R G E).
Qed.

Theorem stable_after_site : forall p q b x y site e,
  usable_site p q site -> stable_inputs p q b x y ->
  call_at_site p q b site = Some (CompletedBlock e) ->
  stable_inputs p q (next_bytes e) x y.
Proof.
  intros * Good [B [X Y]] E. destruct (site_preserved _ _ _ _ _ Good B E) as [N [L H]].
  exact (conj N (conj (proj2 (argument_preserved _ _ _ _ L) X)
    (proj2 (argument_preserved _ _ _ _ H) Y))).
Qed.

Theorem site_value : forall p q b x y site e,
  usable_site p q site -> stable_inputs p q b x y ->
  call_at_site p q b site = Some (CompletedBlock e) ->
  snapshot_at site e = encode_snapshot (x-y).
Proof.
  intros * [P [_ [R G]]] [B [X Y]] E. unfold call_at_site in E.
  exact (raw_fields _ _ _ _ _ _ _ _ _ _ P B R G X Y E).
Qed.

Theorem site_exit : forall p q b x y site e,
  usable_site p q site -> stable_inputs p q b x y ->
  call_at_site p q b site = Some (CompletedBlock e) ->
  replayed_exit (stack_at site) (output_at site) (pack b) (regs_at site)
    (convert (KI 128) (x-y)) (in_kind (KI 128) (x-y)) e.
Proof.
  intros * [P [_ [R G]]] [B [X Y]] E. unfold call_at_site in E.
  destruct (proj1 (byte_call_source _ _ _ _ _ _ _ _ _ plain_platform P B R G X Y))
    as [f [Hit K]]. rewrite E in Hit. injection Hit as <-. exact K.
Qed.
