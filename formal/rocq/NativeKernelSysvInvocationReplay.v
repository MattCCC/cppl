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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine replay_direct branch_at after_copy call_trace_at.

Definition replayed_exit s dst (m r : bank) z ok e :=
  match e with
  | TakenOverflow pc v =>
      pc = 246 /\ ok = false /\
      spells true (KI 128) (octets 16 (view (mem v)) (s+16)) z
  | StoredExit pc out (Back ip final) =>
      pc = 407 /\ ok = true /\ returned_bytes out dst 0 z /\
      ip = m (frame_location s 136) /\ preserved_registers s dst r final
  | StoredExit _ _ (GuardFailure _) => False
  end.

Theorem successful_replay : forall s x y dst tls m r z,
  invocation_at s x y dst tls m r z true ->
  exists out final,
    replay_machine tls (caller_frame s x y dst m r) =
      Some (CompletedBlock (StoredExit 407 out (Back (m (frame_location s 136)) final))) /\
    returned_bytes out dst 0 z /\ preserved_registers s dst r final.
Proof.
  intros * (t & w & Start & u & v & out & saved & final & T & F & A & Data & R & E & Keep).
  exists out,final. split;[|exact (conj Data Keep)].
  apply replay_from_trace. exists u. split.
  - exists t,w. exact (conj Start (proj1 (proj1 (empty_trace_branches _ _ _) T))).
  - exact (empty_replay_return _ _ _ _ _ _ _ _ T F A R E).
Qed.

Theorem overflow_replay : forall s x y dst tls m r z u,
  invocation_at s x y dst tls m r z false -> dispatch_from s x y dst tls m r u 222 ->
  exists v, replay_machine tls (caller_frame s x y dst m r) =
    Some (CompletedBlock (TakenOverflow 246 v)) /\
    spells true (KI 128) (octets 16 (view (mem v)) (s+16)) z.
Proof.
  intros * (t & w & Start & v & A & Data) (q & b & Call & B).
  destruct (unique_clone_trace _ _ _ _ _ _ _ _ _ _ _ Start Call) as [<- <-].
  exists v. split;[|exact Data]. apply replay_from_trace. exists u. split.
  - exists t,w. exact (conj Start B).
  - exact (proj1 (replay_error_edge tls _ _ _ _ _ B) A).
Qed.

Theorem invocation_replayed : forall s x y dst tls m r z ok,
  invocation_at s x y dst tls m r z ok ->
  (exists u, dispatch_from s x y dst tls m r u 222) ->
  exists e, replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) /\
    replayed_exit s dst m r z ok e.
Proof.
  intros * I [u D]. destruct ok.
  - destruct (successful_replay _ _ _ _ _ _ _ _ I) as (out & final & Run & Data & Keep).
    exists (StoredExit 407 out (Back (m (frame_location s 136)) final)).
    exact (conj Run (conj eq_refl (conj eq_refl (conj Data (conj eq_refl Keep))))).
  - destruct (overflow_replay _ _ _ _ _ _ _ _ _ I D) as (v & Run & Data).
    exists (TakenOverflow 246 v). exact (conj Run (conj eq_refl (conj eq_refl Data))).
Qed.

Theorem empty_replay : forall s x y dst tls m r, placed_arguments s x y dst ->
  data_words m -> data_words r -> word (tls 40) -> m x = 0 -> m y = 0 ->
  let d := field_difference m x y in
  exists e, replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) /\
    replayed_exit s dst m r (convert (KI 128) d) (in_kind (KI 128) d) e.
Proof.
  intros * P M R G X Y.
  exact (invocation_replayed _ _ _ _ _ _ _ _ _
    (proj1 (placed_invocation _ _ _ _ _ _ _ plain_platform P M R G X Y))
    (proj2 (to_direct_iff _ _ _ _ _ _ _ P M R G X) Y)).
Qed.
