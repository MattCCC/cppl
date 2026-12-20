From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush NativeKernelBorrowedCopy
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy.
Import ListNotations.

(* Rows with no separately stored payload need exactly one node per
   entry. Search the enclosing image, including unrelated live owners. *)
Lemma row_only_room : forall E low under owners im entries,
  read_image E low under owners im = true ->
  (child_room E entries [] (allocations im) = true <-> flat_map row_children entries = []).
Proof.
  intros * Read. unfold read_image in Read. apply andb_true_iff in Read as [H _].
  apply andb_true_iff in H as [_ Scan]. unfold child_room. cbn [app]. rewrite Scan.
  destruct (flat_map row_children entries); cbn [matches andb]; split; congruence.
Qed.

Theorem row_only_capacity : forall E low under V args p im o k t entries src,
  read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  ((exists dst, duplicate_borrow E low under V p im [] = Some dst) <->
    flat_map row_children entries = [] /\
    row_space E k t (allocations im) (length entries)).
Proof.
  intros * Read Get. rewrite (borrow_copy_exact _ _ _ _ _ _ _ _ _ _ _ _ [] Read Get).
  rewrite (row_only_room _ _ _ _ _ _ Read). reflexivity.
Qed.

Theorem row_only_exhaustion : forall E low under V args p im o k t entries src,
  read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  flat_map row_children entries = [] ->
  (duplicate_borrow E low under V p im [] = None <->
   allocate_rows E k t (allocations im) (length entries) = None).
Proof.
  intros * Read Get Inline.
  pose proof (row_only_capacity _ _ _ _ _ _ _ _ _ _ _ _ Read Get) as Capacity.
  rewrite (row_capacity_exact _ _ _ _ _) in Capacity.
  destruct (duplicate_borrow _ _ _ _ _ _ _) as [dst|], (allocate_rows _ _ _ _ _) as [ps|].
  - split; discriminate.
  - destruct (proj1 Capacity (ex_intro _ dst eq_refl)) as [_ [xs Eq]]. discriminate.
  - destruct (proj2 Capacity (conj Inline (ex_intro _ ps eq_refl))) as [d Eq]. discriminate.
  - split; reflexivity.
Qed.

Lemma borrowed_requests : forall E low under V p im o k t entries src dst m,
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  duplicate_borrow E low under V p im [] = Some dst ->
  copying (VMap o k t entries) = CopyOk ->
  request_image E m (copy_needs (VMap o k t entries)) (allocations dst) = true.
Proof.
  intros * Get Run Ok. unfold duplicate_borrow in Run. rewrite Get in Run.
  exact (no_child_requests _ _ _ _ _ _ _ _ _ _ _ Run Ok).
Qed.
