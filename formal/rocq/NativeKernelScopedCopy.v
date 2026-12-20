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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration.
Import ListNotations.

Definition copied_frame E low under args V p v src im dst a :=
  let W := (a,Cell 0 v)::V in
  let extended := join_image dst im in
    read_image E low under (owners_of W args) extended = true /\
    borrowed_image under W p extended = Some (v,src) /\
    borrowed_image under W (at_cell a) extended = Some (v,dst) /\
    integers dst = integers src /\
    suffix_image under [v] extended = im /\
    forall q, root q < a -> borrowed_image under W q extended = borrowed_image under V q im.

Lemma next_frame : forall V n, below n V -> below (S n) V.
Proof. unfold below. intros * B a c L. specialize (B a c L). lia. Qed.

Theorem typed_copy_entry : forall A N layout E low under sc ty x env (cont : environment -> exec A)
  args V p im o k t row rest src bs dst n d,
  let v := VMap o k t (row::rest) in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  below n V -> read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  copying v = CopyOk ->
  matches (meets_request E n) (flat_map row_children (row::rest)) bs = true ->
  all_granted E n (copy_needs v) (allocations dst) ->
  copied_frame E low under args V p v src im dst (S n) /\
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    with_cell v (fun q => cont ((x,BObj (RMap o k t) q)::env)) d (State V (S n)).
Proof.
  cbv zeta. intros * T Obj B R Get Copy Ok Fit Grant. split.
  - exact (borrowed_copy_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (next_frame _ _ B) R Get Copy).
  - eapply successful_map_binding; [exact T|exact Obj|].
    exact (proj2 (obtain_copy_success _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d Get Copy Ok Fit) Grant).
Qed.

Theorem typed_copy_refusal : forall A N layout E low under sc ty x env (cont : environment -> exec A)
  V p im o k t row rest src bs dst n d,
  let v := VMap o k t (row::rest) in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  copying v = CopyOk ->
  matches (meets_request E n) (flat_map row_children (row::rest)) bs = true ->
  rejected_copy E n (copy_needs v) (allocations dst) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Raised (State V (S n)) AllocationFailure).
Proof.
  cbv zeta. intros * T Obj Get Copy Ok Fit Denied.
  eapply failed_map_binding; [exact T|exact Obj|].
  exact (proj2 (obtain_copy_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d AllocationFailure Get Copy Ok Fit)
    (conj eq_refl Denied)).
Qed.

Theorem typed_empty_entry : forall A N layout E low under sc ty x env (cont : environment -> exec A)
  args V p im o k t src bs dst n d,
  let v := VMap o k t [] in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  below n V -> read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (v,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  copied_frame E low under args V p v src im dst n /\
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    with_cell v (fun q => cont ((x,BObj (RMap o k t) q)::env)) d (State V n).
Proof.
  cbv zeta. intros * T Obj B R Get Copy. split.
  - exact (borrowed_copy_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B R Get Copy).
  - eapply successful_map_binding; [exact T|exact Obj|].
    apply obtain_empty_map. eapply borrow_read_value. exact Get.
Qed.
