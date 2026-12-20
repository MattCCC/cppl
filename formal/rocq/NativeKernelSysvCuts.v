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
Import ListNotations.
Local Open Scope Z_scope.

Definition replay_class s x y dst tls (m r : bank) result :=
  match result with
  | ClonePending pc c =>
      m x <> 0 /\ pc = 46 /\ c = helper_frame s x y dst m r (tls 40)
  | TablePending pc u =>
      m x = 0 /\ m y <> 0 /\ pc = 89 /\ dispatch_values s x y dst m r u
  | CloneStopped _ _ => False
  | CompletedBlock e =>
      let d := field_difference m x y in
      m x = 0 /\ m y = 0 /\
        replayed_exit s dst m r (convert (KI 128) d) (in_kind (KI 128) d) e
  end.

Local Opaque replay_machine replay_dispatch.

Theorem replay_classified : forall s x y dst tls m r result,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s x y dst m r) = Some result ->
  replay_class s x y dst tls m r result.
Proof.
  intros * P M R G Run. destruct (Z.eq_dec (m x) 0) as [X|X].
  - destruct (Z.eq_dec (m y) 0) as [Y|Y].
    + destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Hit Exit]].
      rewrite Run in Hit. injection Hit as ->. exact (conj X (conj Y Exit)).
    + destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as [u [Hit Data]].
      rewrite (proj2 (table_target_loop _) Y) in Hit.
      assert (Diff : (89:Z) <> 222) by discriminate.
      pose proof (proj2 (pending_table_exact tls (caller_frame s x y dst m r) 89 u)
        (conj Hit Diff)) as E.
      rewrite Run in E. injection E as ->. exact (conj X (conj Y (conj eq_refl Data))).
  - pose proof (proj2 (pending_clone_exact _ _ _ _)
      (dispatch_left_cut s x y dst tls m r P X)) as E.
    rewrite Run in E. injection E as ->. exact (conj X (conj eq_refl eq_refl)).
Qed.

Theorem no_clone_trap : forall s x y dst tls m r tr w,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s x y dst m r) <> Some (CloneStopped tr w).
Proof. intros * P M R G Run. exact (replay_classified _ _ _ _ _ _ _ _ P M R G Run). Qed.

Theorem no_store_trap : forall s x y dst tls m r pc out guard,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s x y dst m r) <>
    Some (CompletedBlock (StoredExit pc out (GuardFailure guard))).
Proof.
  intros * P M R G Run.
  exact (proj2 (proj2 (replay_classified _ _ _ _ _ _ _ _ P M R G Run))).
Qed.

Theorem direct_inputs : forall s x y dst tls m r e,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) ->
  m x = 0 /\ m y = 0.
Proof.
  intros * P M R G Run. exact (proj1 (completed_iff _ _ _ _ _ _ _ P M R G) (ex_intro _ e Run)).
Qed.

Theorem replay_answer : forall s x y dst tls m r e,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) ->
  decoded_difference s dst (as_stop e) = field_difference m x y.
Proof.
  intros * P M R G Run.
  destruct (replay_classified _ _ _ _ _ _ _ _ P M R G Run) as [X [Y Exit]].
  destruct (stop_readout _ _ _ _ _ (exit_observation _ _ _ _ _ _ _ Exit)) as [Ok [_ Value]].
  unfold decoded_difference. rewrite Ok,Value. symmetry. unfold field_difference. apply recover_difference.
  - apply fits_i128_exact. apply wide_range;apply M.
  - apply fits_i128_exact. apply wide_range;apply M.
Qed.
