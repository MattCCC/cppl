(* Extract non-contiguous table nodes from a map under any valid
   place. Keep key and payload allocations in the enclosing image. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelImageSlices
  NativeKernelOwnerStorage NativeKernelOrderedTableStorage NativeKernelRowStorage
  NativeKernelNestedDonor NativeKernelInteriorImage NativeKernelBorrowedWindow.
Import ListNotations.
Local Open Scope list_scope.

Definition blocks_at under V p im :=
  match borrowed_image under V p im with
  | Some (_,sub) => allocations sub
  | None => []
  end.

Definition row_reserve im pos (v : value) entries bs :=
  inside_rows entries bs ++
    remainder_blocks (allocations im) (snd (pos : nat * nat)) (length (stored v)).

Lemma fetch_offsets : forall under V p v,
  fetch V p = Some v -> exists pair, borrowed_offsets under V p = Some pair.
Proof.
  intros * Get. destruct (borrowed_offsets under V p) as [pair|] eqn:At; [now exists pair|].
  apply offsets_fetch in At. congruence.
Qed.

Lemma read_storage_at : forall E low under args V p v im pos,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some v -> borrowed_offsets under V p = Some pos ->
  let bs := blocks_at under V p im in
  bs = window (allocations im) (snd pos) (length (stored v)) /\
  disjoint bs /\ Forall2 (houses E) (stored v) bs.
Proof.
  intros * Read Get At bs.
  assert (View : borrowed_image under V p im = Some (v,section_at under pos v im)).
  { apply section_borrowed. split; [exact Get|]. now exists pos. }
  destruct (image_storage _ _ _ _ _ (borrowed_image_valid _ _ _ _ _ _ _ _ _ Read View)) as [_ [D H]].
  cbn [flat_map] in H. rewrite app_nil_r in H.
  unfold bs, blocks_at. rewrite View. split; [reflexivity|auto].
Qed.

Theorem map_storage : forall E low under args V p o k t entries im pos,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (VMap o k t entries) -> borrowed_offsets under V p = Some pos ->
  let bs := blocks_at under V p im in
  let reserve := row_reserve im pos (VMap o k t entries) entries bs in
  Forall2 (houses E) (List.repeat (Row k t) (length entries)) (row_nodes entries bs) /\
  Forall2 (houses E) (flat_map row_children entries) (inside_rows entries bs) /\
  length (row_nodes entries bs) = length entries /\
  disjoint (row_nodes entries bs ++ reserve) /\
  Permutation (row_nodes entries bs ++ reserve) (allocations im).
Proof.
  intros * Read Get At bs reserve.
  destruct (read_storage_at _ _ _ _ _ _ _ _ _ Read Get At) as [Window [Local All]].
  destruct (row_partition _ _ _ _ _ _ All) as [Nodes [Inner Order]].
  split; [exact Nodes|]. split; [exact Inner|]. split; [exact (proj1 (rows_accounted _ _ _ _ _ _ All))|].
  assert (P : Permutation (row_nodes entries bs ++ reserve) (allocations im)).
  { unfold reserve, row_reserve. rewrite app_assoc.
    eapply Permutation_trans; [apply Permutation_app_tail; exact Order|].
    rewrite Window. apply reserve_interval. }
  split; [|exact P].
  destruct (image_storage _ _ _ _ _ Read) as [_ [[sorted [Q OK]] _]].
  exists sorted. split; [eapply Permutation_trans; eassumption|exact OK].
Qed.

Theorem map_resident : forall E low under args V p o k t entries im pos dom less M a tree,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (VMap o k t entries) -> borrowed_offsets under V p = Some pos ->
  table_holds dom less M a tree -> rows tree = entries ->
  let bs := blocks_at under V p im in
  forallb (fits_row E k t) (row_nodes entries bs) = true ->
  let f := owner_block (cells tree) (row_nodes entries bs) in
  let others := row_reserve im pos (VMap o k t entries) entries bs in
  resident E k t f (cells tree) /\
  disjoint (map f (cells tree) ++ others) /\
  Permutation (map f (cells tree) ++ others) (allocations im).
Proof.
  intros * Read Get At Table Rows bs Fits f others.
  destruct (read_storage_at _ _ _ _ _ _ _ _ _ Read Get At) as [_ [Local All]].
  pose proof (table_owned _ _ _ _ _ Table) as Owned.
  apply NoDup_cons_iff in Owned as [_ Unique].
  destruct (row_layout _ _ _ _ _ _ All Local Fits tree Unique Rows) as [Same [Resident _]].
  split; [exact Resident|]. unfold f, bs. rewrite Same.
  destruct (map_storage _ _ _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & _ & Result). exact Result.
Qed.
