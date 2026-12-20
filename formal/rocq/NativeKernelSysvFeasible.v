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
From CppL Require Import NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical.
From CppL Require Import NativeKernelSysvInverse.
From CppL Require Import NativeKernelSysvVacancy.
Import ListNotations.
Local Open Scope Z_scope.

Definition possible_fields s dst f :=
  exists event d, recorded_difference s dst event d /\ observe_fields s dst event = f.

Theorem recorded_site : forall s dst event d,
  recorded_difference s dst event d -> output_site s dst.
Proof.
  intros * (p & q & pc & x & y & m & tls & r & Good & _).
  exact (setup_site _ _ _ _ _ _ _ Good).
Qed.

Theorem recorded_range : forall s dst d,
  (exists event, recorded_difference s dst event d) <-> output_site s dst /\ difference_fits d.
Proof.
  intros. split.
  - intros [e E]. exact (conj (recorded_site _ _ _ _ E) (recorded_bound _ _ _ _ E)).
  - intros [Site D]. destruct (proj2 (site_layout_exact _ _) Site) as (p & q & L).
    exact (layout_onto _ _ _ _ _ L D).
Qed.

Theorem realize_fields : forall s dst f, output_site s dst -> snapshot_valid f = true ->
  exists event, recorded_difference s dst event (recover_fields f) /\ observe_fields s dst event = f.
Proof.
  intros * Site Good. apply snapshot_test in Good as [D Back].
  destruct (proj2 (recorded_range _ _ _) (conj Site D)) as [event Hit].
  exists event. split;[exact Hit|]. rewrite (snapshot_exact _ _ _ _ Hit). exact Back.
Qed.

Theorem possible_fields_exact : forall s dst f,
  possible_fields s dst f <-> output_site s dst /\ snapshot_valid f = true.
Proof.
  intros. split.
  - intros (e & d & E & <-).
    exact (conj (recorded_site _ _ _ _ E) (snapshot_valid_observed _ _ _ _ E)).
  - intros [Site Good]. destruct (realize_fields _ _ _ Site Good) as [e E].
    now exists e,(recover_fields f).
Qed.

Definition feasible_fields s dst f :=
  stack_extent s && result_extent dst && stack_clear s dst 64 && snapshot_valid f.

Theorem feasible_fields_exact : forall s dst f, feasible_fields s dst f = true <-> possible_fields s dst f.
Proof.
  intros. unfold feasible_fields. rewrite !andb_true_iff,stack_extent_spec,result_extent_spec,
    stack_clear_spec,possible_fields_exact. unfold output_site. tauto.
Qed.

Theorem feasible_relocation : forall s a t b f,
  possible_fields s a f -> (possible_fields t b f <-> output_site t b).
Proof. intros. rewrite possible_fields_exact in *. tauto. Qed.
