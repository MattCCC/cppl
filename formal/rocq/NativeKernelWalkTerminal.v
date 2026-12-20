From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeX86Traversal NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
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
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkErase NativeKernelWalkFirst NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock NativeKernelWalkKeep.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock.
From CppL Require Import NativeKernelSysvPayload NativeKernelSysvResultMemory.
From CppL Require Import NativeKernelWalkFinalBlock.
Import ListNotations.
Local Open Scope Z_scope.

Definition last_layout s :=
  data_words (mem s) /\ field_fits (regs s 4) /\ result_fits (regs s 3) /\
  frame_room (regs s 4) (regs s 3).

Definition result_store s t out :=
  store_at 388 t = Some (out,407) /\
  returned_bytes out (regs s 3) (mem s (regs s 4)) (convert (KI 128) (last_delta s)) /\
  byte_memory out /\ kept (view (mem s)) out (regs s 4) (regs s 3).

Theorem final_stores : forall s t, last_layout s -> last_post s t ->
  exists out, result_store s t out.
Proof.
  intros * [M [P [Q Room]]] Post.
  pose proof (final_preserves_root _ _ Post P) as Root.
  pose proof (final_frame _ _ Post M P) as Frame.
  destruct Post as [Ready [_ [Value [W _]]]].
  destruct (successful_stores 388 s t Ready W P Q) as (out & Store & Bytes & Keep).
  assert (Write : store_at 388 t = Some (out,407)).
  { destruct code_targets as (_ & _ & _ & _ & C). unfold store_at. rewrite C. exact Store. }
  exists out. unfold result_store. rewrite Root,Value in Bytes.
  split;[exact Write|]. split;[exact Bytes|]. split;[exact (stored_byte_memory _ _ _ Write)|].
  intros a Unused Outside. rewrite (Keep _ Unused),(Frame _ Outside).
  symmetry. exact (pack_view_ext _ _ M).
Qed.

Theorem last_return : forall tls s t out, last_layout s -> last_post s t ->
  result_store s t out ->
  exists r, registers_after_store 388 t = Some r /\
    returned tls (view (mem s)) out (regs s 4) (regs s 3) r.
Proof.
  intros * [M [P [Q Room]]] [Ready _] [_ [_ [_ Keep]]].
  destruct (live_stack s t Ready) as (r & R & D & SP).
  exists r. exact (conj R (saved_return _ _ _ _ _ _ (viewed_bytes _) Room Keep D SP)).
Qed.

Definition guard_value s := pack (view (mem s)) (offset (regs s 4) 96).
Definition saved_pc s := pack (view (mem s)) (offset (regs s 4) 136).

Theorem loop_success : forall (tls : bank) s, last_layout s ->
  fits_i128 (last_delta s) -> tls 40 = guard_value s ->
  exists t out r,
    branch_at 212 s = Some (t,388) /\ last_post s t /\ result_store s t out /\
    replay_direct tls 212 s = Some (StoredExit 407 out (Back (saved_pc s) r)) /\
    resumed (pack (view (mem s))) (regs s 4) (regs s 3) r.
Proof.
  intros * L Fit Guard. destruct (run_final _ (proj1 L)) as (t & Step & Post).
  destruct (final_stores _ _ L Post) as [out Store].
  destruct (last_return tls _ _ _ L Post Store) as (saved & Live & Backwards).
  unfold returned in Backwards. unfold guard_value in Guard.
  rewrite Guard,Z.eqb_refl in Backwards. destruct Backwards as (r & Return & Resume).
  exists t,out,r. pose proof (proj2 (fits_i128_exact _) Fit) as Good.
  unfold last_target in Step. rewrite Good in Step.
  split;[exact Step|]. split;[exact Post|]. split;[exact Store|]. split;[|exact Resume].
  apply direct_store_exact. exists t,388. split;[exact Step|]. split.
  - apply negb_true_iff. rewrite (proj1 (proj2 Post)). exact Good.
  - apply exit_store_exact. split;[exact (proj1 Store)|]. exists saved. exact (conj Live Return).
Qed.

Theorem loop_guard_failure : forall (tls : bank) s, last_layout s ->
  fits_i128 (last_delta s) -> tls 40 <> guard_value s ->
  exists out, replay_direct tls 212 s = Some (StoredExit 407 out (GuardFailure 596)) /\
    returned_bytes out (regs s 3) (mem s (regs s 4)) (last_delta s).
Proof.
  intros * L Fit Guard. destruct (run_final _ (proj1 L)) as (t & Step & Post).
  destruct (final_stores _ _ L Post) as [out Store].
  destruct (last_return tls _ _ _ L Post Store) as (saved & Live & Return).
  unfold returned in Return. unfold guard_value in Guard.
  rewrite (proj2 (Z.eqb_neq _ _) Guard) in Return.
  pose proof (proj2 (fits_i128_exact _) Fit) as Good.
  unfold last_target in Step. rewrite Good in Step.
  exists out. split.
  - apply direct_store_exact. exists t,388. split;[exact Step|]. split.
    + apply negb_true_iff. rewrite (proj1 (proj2 Post)). exact Good.
    + apply exit_store_exact. split;[exact (proj1 Store)|]. exists saved. exact (conj Live Return).
  - pose proof (proj1 (proj2 Store)) as Data. now rewrite (convert_in_kind _ _ Good) in Data.
Qed.

Theorem loop_overflow : forall (tls : bank) s, last_layout s -> ~ fits_i128 (last_delta s) ->
  exists t, replay_direct tls 212 s = Some (TakenOverflow 246 t) /\ last_post s t.
Proof.
  intros * L F. destruct (run_final _ (proj1 L)) as (t & Step & Post).
  rewrite <- fits_i128_exact,not_true_iff_false in F.
  unfold last_target in Step. rewrite F in Step.
  exists t. split;[|exact Post]. apply direct_overflow_exact. split;[exact Step|].
  apply negb_false_iff. rewrite (proj1 (proj2 Post)). exact F.
Qed.
