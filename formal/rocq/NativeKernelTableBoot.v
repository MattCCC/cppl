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
Import ListNotations.
Local Open Scope Z_scope.

Inductive boot_status :=
| SiteRejected
| TableRejected
| StorageExhausted
| Started (t : tree) (place : nat -> Z) (initial : bank).

(* The two expressions occupy different regions.  Reserving the result
   region, caller data and other live allocations is up to the caller. *)
Definition boot E s bs p q dst M a D m pc x y :=
  if valid_setup s p q dst pc x y && separate_inputs p q then
    match read_table M a D with
    | None => TableRejected
    | Some t =>
        match table_input E s bs p q t m pc x y with
        | None => StorageExhausted
        | Some (place,n) => Started t place n
        end
    end
  else SiteRejected.

Local Opaque table_input read_table valid_setup.

Theorem boot_start : forall E s bs p q dst M a D m pc x y t place n,
  boot E s bs p q dst M a D m pc x y = Started t place n <->
  valid_setup s p q dst pc x y = true /\ separated p q /\
  read_table M a D = Some t /\ table_input E s bs p q t m pc x y = Some (place,n).
Proof.
  intros. unfold boot. rewrite <- separate_inputs_spec.
  split.
  - destruct (_ && _) eqn:Site;[|discriminate]. apply andb_true_iff in Site.
    destruct (read_table M a D) as [u|] eqn:Read;[|discriminate].
    destruct (table_input E s bs p q u m pc x y) as [[f z]|] eqn:B;[|discriminate].
    intro Eq. injection Eq as <- <- <-. exact (conj (proj1 Site) (conj (proj2 Site) (conj eq_refl B))).
  - intros (V & Sep & Read & Input). rewrite V, Sep, Read, Input. reflexivity.
Qed.

Theorem boot_rejected : forall E s bs p q dst M a D m pc x y,
  boot E s bs p q dst M a D m pc x y = SiteRejected <->
  valid_setup s p q dst pc x y = false \/ ~separated p q.
Proof.
  intros. unfold boot. rewrite <- separate_inputs_spec.
  destruct (valid_setup _ _ _ _ _ _ _), (separate_inputs p q);cbn [andb];
    try (split;[intro;left;reflexivity|reflexivity]);
    try (split;[intro;right;discriminate|reflexivity]).
  destruct (read_table M a D) as [u|];[destruct (table_input _ _ _ _ _ _ _ _ _ _) as [[f z]|]|];
    (split;[discriminate|intros [H|H];[discriminate H|exfalso;apply H;reflexivity]]).
Qed.

Theorem boot_table_invalid : forall E s bs p q dst M a D m pc x y,
  boot E s bs p q dst M a D m pc x y = TableRejected <->
  valid_setup s p q dst pc x y = true /\ separated p q /\ read_table M a D = None.
Proof.
  intros. unfold boot. rewrite <- separate_inputs_spec.
  split.
  - destruct (_ && _) eqn:H;[|discriminate].
    destruct (read_table M a D) as [t|];[destruct (table_input _ _ _ _ _ _ _ _ _ _) as [[f z]|];discriminate|].
    intros _. apply andb_true_iff in H. exact (conj (proj1 H) (conj (proj2 H) eq_refl)).
  - intros [V [Sep R]]. now rewrite V, Sep, R.
Qed.

Theorem boot_no_space : forall E s bs p q dst M a D m pc x y t,
  valid_setup s p q dst pc x y = true -> separated p q -> read_table M a D = Some t ->
  disjoint (caller_reserve s bs p q) ->
  (boot E s bs p q dst M a D m pc x y = StorageExhausted <->
   ~exists ps, length ps = length (cells t) /\ physical E (caller_reserve s bs p q) ps).
Proof.
  intros * V Sep Read Disjoint. unfold boot.
  rewrite V, (proj2 (separate_inputs_spec _ _) Sep), Read.
  rewrite <- (input_exhaustion E s bs p q t m pc x y Disjoint).
  destruct (table_input _ _ _ _ _ _ _ _ _ _) as [[f z]|];split;try reflexivity;discriminate.
Qed.
