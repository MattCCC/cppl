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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity NativeKernelRowService NativeKernelRowOnlyDeclaration NativeKernelRowAccess NativeKernelRowSites NativeKernelRowRejection.
Import ListNotations.

(* Reconstruct the physical candidate at the failing request from the
   actual outcome of obtain, without assuming any particular prefix ran. *)
Definition rejected_node E n k t count dst (hit : nat * block) :=
  row_rejection E n k t count (allocations dst) (fst hit) (snd hit).

Theorem failed_node_exact : forall E low under V p im o k t row rest src dst n d e,
  let rows := row::rest in let v := VMap o k t rows in
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im [] = Some dst ->
  copying v = CopyOk -> flat_map row_children rows = [] ->
  (obtain E (RLoc p) d (State V n) = Some (Raised (State V (S n)) e) <->
    e = AllocationFailure /\ exists! hit, rejected_node E n k t (length rows) dst hit).
Proof.
  cbv zeta. intros * Get Run Ok Inline.
  pose proof (borrowed_requests _ _ _ _ _ _ _ _ _ _ _ _ n Get Run Ok) as Requests.
  pose proof (borrow_read_value _ _ _ _ _ _ Get) as F.
  rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ F Ok).
  rewrite (row_only_needs _ _ _ _ Ok Inline) in Requests |- *.
  unfold rejected_node. rewrite <- (service_rejected_block _ _ _ _ _ _ e Requests).
  destruct (serve _ _ _ _); split; congruence.
Qed.

Theorem failed_node_info : forall E n k t count dst j b,
  rejected_node E n k t count dst (j,b) ->
  j < count /\ nth_error (allocations dst) j = Some b /\
  (row_size E k t <= extent b <= difference_max)%Z /\ (row_alignment E k t | base b)%Z /\
  (forall h, h < j -> row_denied E n k t h = false) /\ row_denied E n k t j = true.
Proof.
  intros * Hit. destruct (rejection_index E n k t count (allocations dst) j b Hit)
    as [[J [Earlier Denied]] Index].
  destruct Hit as [Site _].
  destruct (row_site_bounds E n k t count (allocations dst) j b Site)
    as [Bound [Size Align]].
  split; [exact Bound|]. split; [exact Index|]. split; [exact Size|].
  split; [exact Align|]. split; [intros; apply Earlier; lia|exact Denied].
Qed.

Theorem failed_node_binding : forall A N layout E under sc ty x env (cont : environment -> exec A)
  V p im o k t row rest src dst n d hit,
  let rows := row::rest in let v := VMap o k t rows in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  borrowed_image under V p im = Some (v,src) ->
  copying v = CopyOk -> flat_map row_children rows = [] ->
  rejected_node E n k t (length rows) dst hit ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Raised (State V (S n)) AllocationFailure).
Proof.
  cbv zeta. intros * T Obj Get Ok Inline Hit.
  pose proof (borrow_read_value _ _ _ _ _ _ Get) as F.
  eapply row_binding_failure; [exact T|exact Obj|exact F|exact Ok|exact Inline|].
  exact (proj1 (rejection_index E n k t _ _ _ _ Hit)).
Qed.
