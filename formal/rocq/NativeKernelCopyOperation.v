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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests.
Import ListNotations.

Lemma borrow_read_value : forall under V p im v src,
  borrowed_image under V p im = Some (v,src) -> fetch V p = Some v.
Proof.
  intros * Get. unfold fetch, borrowed_image in *.
  destruct (lookup _ V); [|discriminate]. destruct (current _ _); [|discriminate].
  destruct (path_get _ _); [|discriminate]. injection Get as -> _. reflexivity.
Qed.

Lemma obtain_empty_map : forall E V m p o k t d,
  fetch V p = Some (VMap o k t []) ->
  obtain E (RLoc p) d (State V m) = Some (Returned (State V m) (VMap o k t [])).
Proof.
  intros * Get. unfold obtain, chain, load. cbn [memory]. rewrite Get. reflexivity.
Qed.

Lemma obtain_rows : forall E V m p o k t row rest d,
  let v := VMap o k t (row::rest) in
  fetch V p = Some v -> copying v = CopyOk ->
  obtain E (RLoc p) d (State V m) =
    match serve E m 0 (copy_needs v) with
    | Some e => Some (Raised (State V (S m)) e)
    | None => Some (Returned (State V (S m)) v)
    end.
Proof.
  cbv zeta. intros * Get Ok. unfold obtain, chain, load. cbn [memory]. rewrite Get.
  unfold copy. rewrite Ok. cbn [owns_storage].
  unfold chain, acquire. cbn [next memory]. destruct (serve _ _ _ _); reflexivity.
Qed.

Definition all_granted E m ds bs :=
  forall pre d b r, request_site E m ds bs pre d b r ->
    refuses E m (final_ask E m 0 pre) r = false.

Definition rejected_copy E m ds bs :=
  exists pre d b r, rejected_at E m 0 ds bs pre d b r.

Theorem obtain_copy_success : forall E low under V p im o k t row rest src bs dst m d,
  let v := VMap o k t (row::rest) in
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  copying v = CopyOk ->
  matches (meets_request E m) (flat_map row_children (row::rest)) bs = true ->
  (obtain E (RLoc p) d (State V m) = Some (Returned (State V (S m)) v) <->
    all_granted E m (copy_needs v) (allocations dst)).
Proof.
  cbv zeta. intros * Get Run Ok Cover.
  pose proof (borrow_read_value _ _ _ _ _ _ Get) as F.
  unfold duplicate_borrow in Run. rewrite Get in Run.
  pose proof (proj2 (built_requests _ _ _ m _ _ _ _ _ _ _ _ Run Ok) Cover) as Fits.
  rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ F Ok).
  unfold all_granted. rewrite <- (grants_exact _ _ _ _ _ Fits).
  destruct (serve _ _ _ _); split; congruence.
Qed.

Theorem obtain_copy_refusal : forall E low under V p im o k t row rest src bs dst m d e,
  let v := VMap o k t (row::rest) in
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  copying v = CopyOk ->
  matches (meets_request E m) (flat_map row_children (row::rest)) bs = true ->
  (obtain E (RLoc p) d (State V m) = Some (Raised (State V (S m)) e) <->
    e = AllocationFailure /\ rejected_copy E m (copy_needs v) (allocations dst)).
Proof.
  cbv zeta. intros * Get Run Ok Cover.
  pose proof (borrow_read_value _ _ _ _ _ _ Get) as F.
  unfold duplicate_borrow in Run. rewrite Get in Run.
  pose proof (proj2 (built_requests _ _ _ m _ _ _ _ _ _ _ _ Run Ok) Cover) as Fits.
  rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ F Ok).
  unfold rejected_copy. rewrite <- (rejection_exact _ _ _ _ _ _ Fits).
  destruct (serve _ _ _ _); split; congruence.
Qed.

Theorem obtain_copy_defined : forall E V m p o k t entries d,
  let v := VMap o k t entries in fetch V p = Some v -> copying v = CopyOk ->
  let after := match entries with [] => m | _ => S m end in
  obtain E (RLoc p) d (State V m) = Some (Returned (State V after) v) \/
  exists e, storage_failure e = true /\
    obtain E (RLoc p) d (State V m) = Some (Raised (State V after) e).
Proof.
  cbv zeta. intros * Get Ok. destruct entries as [|row rest].
  - left. now apply obtain_empty_map.
  - rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ Get Ok).
    destruct (serve _ _ _ _) as [e|] eqn:Serve; [right|now left].
    exists e. split; [eapply serve_kind; exact Serve|reflexivity].
Qed.
