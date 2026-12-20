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
From CppL Require Import NativeKernelSysvRepeatSite.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque call_at_site replay_machine.

Theorem returned_site : forall p q b x y site,
  usable_site p q site -> stable_inputs p q b x y -> fits_i128 (x-y) ->
  exists out final,
    call_at_site p q b site =
      Some (CompletedBlock (StoredExit 407 out
        (Back (pack b (frame_location (stack_at site) 136)) final))) /\
    returned_bytes out (output_at site) 0 (x-y) /\
    preserved_registers (stack_at site) (output_at site) (regs_at site) final.
Proof.
  intros * U I F. destruct (site_defined _ _ _ _ _ _ U I) as [e E].
  pose proof (site_exit _ _ _ _ _ _ _ U I E) as H.
  pose proof (proj2 (fits_i128_exact _) F) as Fit.
  rewrite (convert_in_kind _ _ Fit),Fit in H.
  destruct e as [pc v|pc out [guard|ip final]].
  - destruct H as [_ [Fail _]]. discriminate Fail.
  - exact (False_rect _ H).
  - destruct H as (-> & _ & D & -> & K). exists out,final. exact (conj E (conj D K)).
Qed.

Theorem error_site : forall p q b x y site,
  usable_site p q site -> stable_inputs p q b x y -> ~ fits_i128 (x-y) ->
  exists v, call_at_site p q b site = Some (CompletedBlock (TakenOverflow 246 v)) /\
    spells true (KI 128) (octets 16 (view (mem v)) (stack_at site+16)) (convert (KI 128) (x-y)).
Proof.
  intros * U I F. destruct (site_defined _ _ _ _ _ _ U I) as [e E].
  pose proof (site_exit _ _ _ _ _ _ _ U I E) as H.
  rewrite <- fits_i128_exact,not_true_iff_false in F. rewrite F in H.
  destruct e as [pc v|pc out [guard|ip final]].
  - destruct H as [-> [_ V]]. exists v. exact (conj E V).
  - exact (False_rect _ H).
  - destruct H as [_ [Fail _]]. discriminate Fail.
Qed.

Theorem site_return_exact : forall p q b x y site,
  usable_site p q site -> stable_inputs p q b x y ->
  ((exists pc out tr, call_at_site p q b site = Some (CompletedBlock (StoredExit pc out tr)))
    <-> fits_i128 (x-y)).
Proof.
  intros * U I. split.
  - intros (pc & out & tr & E). pose proof (site_exit _ _ _ _ _ _ _ U I E) as H.
    destruct tr;[exact (False_rect _ H)|]. exact (proj1 (fits_i128_exact _) (proj1 (proj2 H))).
  - intro F. destruct (returned_site _ _ _ _ _ _ U I F) as (out & r & E & _).
    eexists. eexists. eexists. exact E.
Qed.

Theorem site_error_exact : forall p q b x y site,
  usable_site p q site -> stable_inputs p q b x y ->
  ((exists pc v, call_at_site p q b site = Some (CompletedBlock (TakenOverflow pc v)))
    <-> ~fits_i128 (x-y)).
Proof.
  intros * U I. split.
  - intros (pc & v & E). pose proof (site_exit _ _ _ _ _ _ _ U I E) as [_ [Bad _]].
    rewrite <- fits_i128_exact,Bad. discriminate.
  - intro F. destruct (error_site _ _ _ _ _ _ U I F) as [v [E _]]. exists 246,v. exact E.
Qed.
