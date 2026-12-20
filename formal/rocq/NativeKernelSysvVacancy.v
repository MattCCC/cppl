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

Definition output_site s dst :=
  room_for_frames s /\ result_fits dst /\ outside_frames s dst 64.

Definition open_pair s dst a :=
  result_fits a /\ outside_frames s a 64 /\ (a+64 <= dst \/ dst+64 <= a).

(* Two occupied intervals have lengths 208 and 64. Each can
   intersect at most one of three candidate pairs of arguments. *)
Theorem pair_vacancy : forall s dst,
  open_pair s dst 16 \/ open_pair s dst 288 \/ open_pair s dst 560.
Proof.
  intros. assert (A : result_fits 16) by (apply result_extent_spec;reflexivity).
  assert (B : result_fits 288) by (apply result_extent_spec;reflexivity).
  assert (C : result_fits 560) by (apply result_extent_spec;reflexivity).
  unfold open_pair,outside_frames.
  destruct (Z_le_gt_dec 80 (s-64)),(Z_le_gt_dec 352 (s-64)),
    (Z_le_gt_dec 80 dst),(Z_le_gt_dec 352 dst).
  all: first [left;split;[exact A|lia] | right;left;split;[exact B|lia] | right;right;split;[exact C|lia]].
Qed.

Theorem independent_from_pair : forall s dst a, output_site s dst ->
  open_pair s dst a -> independent_layout s a (a+32) dst = true.
Proof.
  unfold independent_layout. intros * [R [F D]] [P [C O]].
  rewrite !andb_true_iff,check_placement_spec,!output_clear_spec,separate_inputs_spec.
  unfold result_fits,field_fits in P. unfold outside_frames in C.
  split;[split;[split|]|];try (unfold separated; intros;lia).
  assert (Al : (16 | a+32)).
  { destruct P as [[_ [_ [k E]]] _]. exists (k+2). lia. }
  constructor;try assumption;unfold outside_frames,field_fits;repeat split;try tauto;lia.
Qed.

Theorem site_has_layout : forall s dst, output_site s dst ->
  exists p q, 0<p /\ 0<q /\ independent_layout s p q dst = true.
Proof.
  intros * Site. destruct (pair_vacancy s dst) as [A|[A|A]].
  all: pose proof (independent_from_pair _ _ _ Site A) as L.
  all: match type of L with independent_layout _ ?p ?q _ = true => exists p,q end.
  all: split;[lia|split;[lia|exact L]].
Qed.

Theorem placed_site : forall s p q dst, check_placement s p q dst = true -> output_site s dst.
Proof. intros * L. apply check_placement_spec in L. destruct L. unfold output_site. tauto. Qed.

Theorem setup_site : forall s p q dst pc x y,
  valid_setup s p q dst pc x y = true -> output_site s dst.
Proof.
  unfold valid_setup. intros * L. repeat rewrite andb_true_iff in L.
  apply (placed_site s p q dst). tauto.
Qed.

Theorem site_layout_exact : forall s dst,
  (exists p q, independent_layout s p q dst = true) <-> output_site s dst.
Proof.
  intros. split.
  - intros (p & q & Place). unfold independent_layout in Place.
    repeat rewrite andb_true_iff in Place. apply (placed_site s p q dst). tauto.
  - intros Site. destruct (site_has_layout _ _ Site) as (p & q & _ & _ & Good).
    now exists p,q.
Qed.
