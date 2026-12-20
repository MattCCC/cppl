From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideMemory NativeX86Copy NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy.
From CppL Require Import NativeKernelTableBind NativeKernelSysvInputs NativeKernelSysvOperands NativeKernelSysvLayout NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan.
From CppL Require Import NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelTablePrepared NativeKernelSysvReplayEntry NativeKernelWalkInorder NativeKernelWalkMachine NativeKernelWalkSummary NativeKernelWalkOffers NativeKernelWalkGuarded.
From CppL Require Import NativeKernelTableBoot NativeKernelWalkReplies NativeKernelWalkCyclePost NativeKernelWalkLoopPost NativeKernelSysvSimulator.
Import ListNotations.
Local Open Scope Z_scope.

Theorem started_rep : forall E s bs p q dst M a D m pc x y t place n (tls r : bank),
  table_abi E -> rows_fit D -> increasing D ->
  data_words m -> data_words r -> word (tls 40) ->
  boot E s bs p q dst M a D m pc x y = Started t place n ->
  input_rep s p q dst tls n r place t pc x y /\
  nodes_in M None t /\ rows t = enc_terms D.
Proof.
  intros * Abi Fit Order W R Guard Start.
  destruct (proj1 (boot_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Start) as (V & Sep & Read & Input).
  destruct (read_ready _ _ _ _ Fit Order Read) as [Ready Source].
  exact (conj (input_representation _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Ready V Sep W R Guard Input)
    Source).
Qed.

Definition machine_at s p q dst tls r offer t place n :=
  guarded_subtraction tls place t offer (cursor_bound t 3)
    (caller_frame s p q dst n r).

Local Opaque guarded_subtraction boot.

Theorem started_machine : forall E s bs p q dst M a D m pc x y t place n (tls r : bank) offer,
  table_abi E -> rows_fit D -> increasing D ->
  data_words m -> data_words r -> word (tls 40) ->
  boot E s bs p q dst M a D m pc x y = Started t place n ->
  exists visits last, machine_at s p q dst tls r offer t place n = Some (visits,last) /\
    subtraction_summary (checked_services place t offer) n s p place t visits last /\
    (forall ip c, last <> AwaitClone ip c) /\
    map (read_pair_at n) (tree_order place t) = enc_terms D.
Proof.
  intros * Abi Fit Order W R Guard Start.
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Order W R Guard Start)
    as [(Input & Tree & Return & [Zero Value] & Right & Pairs) [_ Rows]].
  destruct (guarded_total _ _ _ _ _ _ _ _ _ offer (cursor_bound t 3) Input (Nat.le_refl _))
    as (visits & last & Run & Summary).
  exists visits,last. split;[exact Run|]. split;[exact Summary|].
  split;[|exact (eq_trans Pairs Rows)].
  intros ip c Eq. subst last. exact (proj1 (proj2 (proj2 Summary)) Zero).
Qed.

Theorem started_complete : forall E s bs p q dst M a D m pc x y t place n (tls r : bank)
  offer visits e, table_abi E -> rows_fit D -> increasing D ->
  data_words m -> data_words r -> word (tls 40) ->
  boot E s bs p q dst M a D m pc x y = Started t place n ->
  machine_at s p q dst tls r offer t place n = Some (visits,ConstantStop e) ->
  NoDup visits /\ map (read_pair_at n) visits = enc_terms D /\
  (forall i row, nth_error (enc_terms D) i = Some row ->
    exists cell, nth_error visits i = Some (place cell) /\
      nth_error (cells t) i = Some cell /\
      fetch M (member (at_cell cell) s_row) = Some (VPair (fst row) (snd row))).
Proof.
  intros * Abi Fit Order W R Guard Start Run.
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Order W R Guard Start)
    as [(Input & Tree & Return & L & Right & Pairs) [Nodes Rows]].
  unfold machine_at in Run.
  destruct (guarded_completion _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input (Nat.le_refl _) Run Nodes)
    as (_ & _ & Dp & Samples).
  destruct (guarded_total _ _ _ _ _ _ _ _ _ offer (cursor_bound t 3) Input (Nat.le_refl _))
    as (vs & last & H & Summary).
  rewrite Run in H. injection H as <- <-.
  assert (V : visits = tree_order place t) by exact (proj2 (proj2 (proj2 Summary))).
  split;[exact Dp|]. split;[rewrite V;exact (eq_trans Pairs Rows)|].
  rewrite <- Rows. exact Samples.
Qed.
