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
From CppL Require Import NativeKernelGrantSections.
From CppL Require Import NativeKernelOwnerTickets NativeKernelOrderedTableSteps.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition borrowed_ids ids (pos : nat * nat) (D : list (nat * Z)) :=
  section_ids ids (snd pos) (length D).
Definition borrowed_tag ids pos D u := tag_cells (cells u) (borrowed_ids ids pos D).
Definition borrowed_tickets ids im pos D u :=
  tickets (borrowed_tag ids pos D u) (nested_mapping im pos D u) (cells u).
Definition outside_table im pos D extra := surrounding im pos D ++ map snd (extra : grants).

Lemma nested_addresses : forall E low under V args im p pos D y u,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (enc_expression D y) -> borrowed_offsets under V p = Some pos ->
  NoDup (cells u) -> rows u = enc_terms D ->
  map (nested_mapping im pos D u) (cells u) = nested_nodes im pos D.
Proof.
  intros * Read Get At Unique Rows.
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & _ & _ & Size).
  apply recover_blocks;[exact Unique|]. rewrite Size. symmetry. exact (copied_count _ _ Rows).
Qed.

Theorem section_table : forall ids selected im pos D u,
  map fst selected = ids -> map snd selected = allocations im ->
  NoDup (cells u) -> map (nested_mapping im pos D u) (cells u) = nested_nodes im pos D ->
  borrowed_tickets ids im pos D u = grant_section selected (snd pos) (length D).
Proof.
  intros * Keys Blocks Distinct Addresses.
  unfold borrowed_tickets,borrowed_tag. apply ticket_lookup;[exact Distinct| |].
  - now rewrite section_keys,Keys.
  - rewrite section_blocks,Blocks,Addresses. reflexivity.
Qed.

Definition table_snapshot heap ids im extra pos D u :=
  exists other,
    gather_grants (borrowed_ids ids pos D) (active heap) =
      Some (borrowed_tickets ids im pos D u,other) /\
    Permutation (map snd other) (outside_table im pos D extra).

Theorem snapshot_exact : forall E low under V args log ids data im extra p pos D y u heap,
  recorded_image E low under (owners_of V args) log ids data = Some (im,extra) ->
  audit_events log = Some heap ->
  fetch V p = Some (enc_expression D y) -> borrowed_offsets under V p = Some pos ->
  NoDup (cells u) -> rows u = enc_terms D ->
  table_snapshot heap ids im extra pos D u.
Proof.
  intros * Image Trace Get At Unique Rows.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image)
    as (h & selected & Run & Pick & View & Read & _).
  rewrite Trace in Run. injection Run as ->.
  assert (Blocks : map snd selected = allocations im) by now rewrite View.
  pose proof (proj1 (gather_partition _ _ _ _ Pick)) as Keys.
  pose proof (nested_addresses _ _ _ _ _ _ _ _ _ _ _ Read Get At Unique Rows) as Nodes.
  pose proof (section_table _ _ _ _ _ _ Keys Blocks Unique Nodes) as Same.
  destruct (section_reselect _ _ _ _ (snd pos) (length D) (audited_arena _ _ Trace) Pick)
    as (other & Gather & Rest).
  exists other. split;[now rewrite Same|].
  pose proof (Permutation_map snd Rest) as Bs.
  rewrite map_app,outside_blocks,Blocks in Bs. exact Bs.
Qed.

Theorem snapshot_blocks : forall heap ids im extra pos D u,
  table_snapshot heap ids im extra pos D u ->
  Permutation (map (nested_mapping im pos D u) (cells u) ++ outside_table im pos D extra)
    (inventory heap).
Proof.
  intros * (other & Pick & Rest).
  pose proof (Permutation_map snd (proj2 (gather_partition _ _ _ _ Pick))) as Parts.
  unfold borrowed_tickets in Parts. rewrite map_app,ticket_blocks in Parts.
  symmetry. eapply Permutation_trans;[exact Parts|]. now apply Permutation_app_head.
Qed.

Theorem snapshot_ids : forall heap ids im extra pos D u,
  table_snapshot heap ids im extra pos D u ->
  map (borrowed_tag ids pos D u) (cells u) = borrowed_ids ids pos D.
Proof.
  intros * (other & Pick & _).
  pose proof (proj1 (gather_partition _ _ _ _ Pick)) as Keys.
  unfold borrowed_tickets in Keys. now rewrite ticket_ids in Keys.
Qed.

Theorem snapshot_live : forall heap ids im extra pos D u,
  table_snapshot heap ids im extra pos D u ->
  forall x, In x (cells u) ->
    In (borrowed_tag ids pos D u x,nested_mapping im pos D u x) (active heap).
Proof.
  intros * (other & Pick & _) x Member.
  apply (selected_included _ _ _ _ Pick).
  exact (in_map (fun z => (borrowed_tag ids pos D u z,nested_mapping im pos D u z)) _ _ Member).
Qed.
