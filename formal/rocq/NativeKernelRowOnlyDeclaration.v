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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity.
Import ListNotations.

(* Physical capacity and the platform's refusal policy are independent.
   First construct the unique candidate image. Only the granted branch
   installs this image. Refusal leaves the enclosing memory untouched. *)
Theorem row_only_candidate : forall E low under V args p im o k t entries src,
  read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  flat_map row_children entries = [] ->
  row_space E k t (allocations im) (length entries) ->
  exists! dst, duplicate_borrow E low under V p im [] = Some dst.
Proof.
  intros * Read Get Inline Space.
  destruct (proj2 (row_only_capacity _ _ _ _ _ _ _ _ _ _ _ _ Read Get)
    (conj Inline Space)) as [dst Run].
  exists dst. split; [exact Run|]. intros other Same. congruence.
Qed.

Lemma row_only_decision : forall E low under V p im o k t entries src dst m,
  let v := VMap o k t entries in
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im [] = Some dst ->
  copying v = CopyOk ->
  match serve E m 0 (copy_needs v) with
  | None => all_granted E m (copy_needs v) (allocations dst)
  | Some e => e = AllocationFailure /\ rejected_copy E m (copy_needs v) (allocations dst)
  end.
Proof.
  cbv zeta. intros * Get Run Ok.
  pose proof (borrowed_requests _ _ _ _ _ _ _ _ _ _ _ _ m Get Run Ok) as Requests.
  destruct (serve E m 0 (copy_needs (VMap o k t entries))) as [e|] eqn:Decision.
  - exact (proj1 (rejection_exact _ _ _ _ _ _ Requests) Decision).
  - exact (proj1 (grants_exact _ _ _ _ _ Requests) Decision).
Qed.

Theorem row_only_declare : forall A N layout E low under sc ty x env (cont : environment -> exec A)
  args V p im o k t row rest src n d,
  let entries := row::rest in let v := VMap o k t entries in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  below n V -> read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (v,src) ->
  copying v = CopyOk -> flat_map row_children entries = [] ->
  row_space E k t (allocations im) (length entries) ->
  exists dst, duplicate_borrow E low under V p im [] = Some dst /\
  match serve E n 0 (copy_needs v) with
  | None =>
    copied_frame E low under args V p v src im dst (S n) /\
    declare N layout E sc ty x (RLoc p) env cont d (State V n) =
      with_cell v (fun q => cont ((x,BObj (RMap o k t) q)::env)) d (State V (S n))
  | Some e =>
    e = AllocationFailure /\ rejected_copy E n (copy_needs v) (allocations dst) /\
    declare N layout E sc ty x (RLoc p) env cont d (State V n) =
      Some (Raised (State V (S n)) e)
  end.
Proof.
  cbv zeta. intros * T Obj B Read Get Ok Inline Space.
  destruct (row_only_candidate _ _ _ _ _ _ _ _ _ _ _ _ Read Get Inline Space) as [dst [Run _]].
  exists dst. split; [exact Run|].
  pose proof (row_only_decision _ _ _ _ _ _ _ _ _ _ _ _ n Get Run Ok) as Decision.
  assert (Fit : matches (meets_request E n) (flat_map row_children (row::rest)) [] = true)
    by (rewrite Inline; reflexivity).
  destruct (serve E n 0 (copy_needs (VMap o k t (row::rest)))) as [e|].
  - destruct Decision as [-> Denied]. split; [reflexivity|]. split; [exact Denied|].
    eapply typed_copy_refusal; eassumption.
  - eapply typed_copy_entry; eassumption.
Qed.
