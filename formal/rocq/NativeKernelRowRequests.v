From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush NativeKernelBorrowedCopy
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace.
Import ListNotations.

Lemma housed_row_request : forall E op k t b, houses E (Row k t) b ->
  meets_request E op (Row k t) b = true.
Proof.
  intros * [Size [Align _]]. apply meets_request_exact. cbn [fits_request demand_of].
  split; [exact Size|]. destruct Align as [Zero|D]; [|exact D].
  cbn [takes] in Zero. pose proof (row_positive E k t). lia.
Qed.

Lemma row_request_children : forall E op o k t entries bs,
  Forall2 (houses E) (stored (VMap o k t entries)) bs ->
  (matches (meets_request E op) (stored (VMap o k t entries)) bs = true <->
   matches (meets_request E op) (flat_map row_children entries) (inside_rows entries bs) = true).
Proof.
  intros E op o k t entries. induction entries as [|[x y] rest IH]; intros bs All.
  - inversion All. reflexivity.
  - rewrite stored_row in All |- *. inversion All as [|? b ? blocks Head Tail]; subst.
    destruct (housed_split _ _ _ _ Tail) as (first & next & -> & Child & Following).
    destruct (row_prefix _ _ _ next Child) as [Take Drop].
    cbn [matches inside_rows flat_map]. rewrite Take, Drop, (housed_row_request _ op _ _ _ Head).
    cbn [andb]. rewrite !match_cut, Take, Drop, (IH _ Following).
    destruct (row_prefix _ _ _ (inside_rows rest next) Child) as [T D].
    now rewrite T, D.
Qed.

Theorem row_requests_exact : forall E low under op o k t entries im,
  read_image E low under [VMap o k t entries] im = true ->
  copying (VMap o k t entries) = CopyOk ->
  (request_image E op (copy_needs (VMap o k t entries)) (allocations im) = true <->
   matches (meets_request E op) (flat_map row_children entries) (inside_rows entries (allocations im)) = true).
Proof.
  intros * R Ok. destruct (image_storage _ _ _ _ _ R) as [_ [D B]].
  cbn [flat_map] in B. rewrite app_nil_r in B. unfold request_image.
  rewrite andb_true_iff, scan_exact, (successful_needs _ Ok), (row_request_children _ _ _ _ _ _ _ B).
  tauto.
Qed.

Theorem built_requests : forall E low under op o k t entries src bs live dst,
  build_copy E low under o k t entries src bs live = Some dst ->
  copying (VMap o k t entries) = CopyOk ->
  (request_image E op (copy_needs (VMap o k t entries)) (allocations dst) = true <->
   matches (meets_request E op) (flat_map row_children entries) bs = true).
Proof.
  intros * Run Ok.
  destruct (copy_checked _ _ _ _ _ _ _ _ _ _ _ Run) as [Read [_ [_ [Inside _]]]].
  now rewrite (row_requests_exact _ _ _ _ _ _ _ _ _ Read Ok), Inside.
Qed.

Lemma no_child_requests : forall E low under op o k t entries src live dst,
  build_copy E low under o k t entries src [] live = Some dst ->
  copying (VMap o k t entries) = CopyOk ->
  request_image E op (copy_needs (VMap o k t entries)) (allocations dst) = true.
Proof.
  intros * Run Ok. apply (proj2 (built_requests _ _ _ _ _ _ _ _ _ _ _ _ Run Ok)).
  assert (Room : copy_room E low under o k t entries src [] live) by (apply copy_possible; now exists dst).
  destruct Room as [_ [H _]]. unfold child_room in H.
  apply andb_true_iff in H as [_ M].
  destruct (flat_map row_children entries); [reflexivity|discriminate].
Qed.
