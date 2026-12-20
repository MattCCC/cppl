From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands NativeKernelNestedCheck.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationImage NativeKernelAllocationPacking
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelNodeRetry.
From CppL Require Import NativeKernelTableRead NativeKernelTreeRead NativeKernelOrderedTableHistory NativeKernelMemoryImage.
From CppL Require Import NativeKernelObservedLedger NativeKernelExpressionImage NativeKernelGrantOwnership NativeKernelCellTickets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The integer and storage offsets of a nested field need not agree.
   Only the storage offset selects allocation lifetimes. *)
Definition grant_section (xs : grants) off n := firstn n (skipn off xs).
Definition grant_outside (xs : grants) off n := firstn off xs ++ skipn n (skipn off xs).
Definition section_ids (ids : list nat) off n := firstn n (skipn off ids).

Lemma grant_partition : forall xs off n,
  Permutation xs (grant_section xs off n ++ grant_outside xs off n).
Proof.
  intros. unfold grant_section,grant_outside.
  transitivity (firstn off xs ++ (firstn n (skipn off xs) ++ skipn n (skipn off xs))).
  - rewrite !firstn_skipn. reflexivity.
  - apply Permutation_app_swap_app.
Qed.

Lemma grant_members : forall xs off n,
  incl (grant_section xs off n) xs /\ incl (grant_outside xs off n) xs.
Proof.
  intros. pose proof (Permutation_sym (grant_partition xs off n)) as Both.
  split; intros pair Member; eapply Permutation_in; [exact Both| |exact Both|];
    apply in_or_app;auto.
Qed.

Lemma section_keys : forall xs off n,
  map fst (grant_section xs off n) = section_ids (map fst xs) off n.
Proof.
  intros. unfold section_ids,grant_section. now rewrite skipn_map,firstn_map.
Qed.

Lemma section_blocks : forall xs off n,
  map snd (grant_section xs off n) = window (map snd xs) off n.
Proof.
  intros. unfold grant_section,window. now rewrite skipn_map,firstn_map.
Qed.

Lemma outside_blocks : forall xs off n,
  map snd (grant_outside xs off n) = remainder_blocks (map snd xs) off n.
Proof.
  intros. unfold grant_outside,remainder_blocks.
  now rewrite map_app,firstn_map,!skipn_map.
Qed.

Theorem section_inventory : forall ids heap picked extra off n,
  gather_grants ids (active heap) = Some (picked,extra) ->
  Permutation (active heap)
    (grant_section picked off n ++ grant_outside picked off n ++ extra).
Proof.
  intros * Pick. destruct (gather_partition _ _ _ _ Pick) as [_ Parts].
  eapply Permutation_trans;[exact Parts|]. rewrite app_assoc.
  apply Permutation_app_tail. apply grant_partition.
Qed.

Theorem section_reselect : forall ids heap picked extra off n,
  arena_ok heap -> gather_grants ids (active heap) = Some (picked,extra) ->
  exists rest,
    gather_grants (section_ids ids off n) (active heap) = Some (grant_section picked off n,rest) /\
    Permutation rest (grant_outside picked off n ++ extra).
Proof.
  intros * [_ [Unique _]] Pick.
  destruct (gather_partition _ _ _ _ Pick) as [Keys _].
  rewrite <- Keys,<-section_keys.
  exact (gather_complete _ _ _ Unique (section_inventory _ _ _ _ off n Pick)).
Qed.

Theorem section_disjoint : forall ids heap picked extra off n,
  arena_ok heap -> gather_grants ids (active heap) = Some (picked,extra) ->
  NoDup (section_ids ids off n ++ map fst (grant_outside picked off n ++ extra)).
Proof.
  intros * [_ [Unique _]] Pick.
  pose proof (Permutation_NoDup (Permutation_map fst
    (section_inventory _ _ _ _ off n Pick)) Unique) as Distinct.
  rewrite map_app,section_keys,(proj1 (gather_partition _ _ _ _ Pick)) in Distinct. exact Distinct.
Qed.
