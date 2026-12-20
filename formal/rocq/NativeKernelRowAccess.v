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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity NativeKernelRowService NativeKernelRowOnlyDeclaration.
Import ListNotations.

(* The operation counter advances once for the map copy. Its request
   counter starts at zero and stops at the first unserved row. *)
Lemma row_service_once : forall E op k t count i e,
  serve E op i (List.repeat (Row k t) count) = Some e <->
    e = AllocationFailure /\ exists! j, first_denial E op k t i count j.
Proof.
  intros. rewrite row_service_denial. split.
  - intros [-> [j Bad]]. split; [reflexivity|]. exists j.
    split; [exact Bad|]. intros h. exact (first_denial_unique _ _ _ _ _ _ _ _ Bad).
  - intros [-> [j [Bad _]]]. split; [reflexivity|now exists j].
Qed.

Theorem row_obtain_success : forall E V m p o k t row rest d,
  let rows := row::rest in let v := VMap o k t rows in
  fetch V p = Some v -> copying v = CopyOk -> flat_map row_children rows = [] ->
  (obtain E (RLoc p) d (State V m) = Some (Returned (State V (S m)) v) <->
    row_grants E m k t 0 (length rows)).
Proof.
  cbv zeta. intros * Get Ok Inline.
  rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ Get Ok), (row_only_needs _ _ _ _ Ok Inline).
  rewrite <- row_service_grants. destruct (serve _ _ _ _); split; congruence.
Qed.

Theorem row_obtain_failure : forall E V m p o k t row rest d e,
  let rows := row::rest in let v := VMap o k t rows in
  fetch V p = Some v -> copying v = CopyOk -> flat_map row_children rows = [] ->
  (obtain E (RLoc p) d (State V m) = Some (Raised (State V (S m)) e) <->
    e = AllocationFailure /\ exists! j, first_denial E m k t 0 (length rows) j).
Proof.
  cbv zeta. intros * Get Ok Inline.
  rewrite (obtain_rows _ _ _ _ _ _ _ _ _ _ Get Ok), (row_only_needs _ _ _ _ Ok Inline).
  rewrite <- row_service_once. destruct (serve _ _ _ _); split; congruence.
Qed.

Theorem row_binding_failure : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t row rest V n d j,
  let rows := row::rest in let v := VMap o k t rows in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  fetch V p = Some v -> copying v = CopyOk -> flat_map row_children rows = [] ->
  first_denial E n k t 0 (length rows) j ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Raised (State V (S n)) AllocationFailure).
Proof.
  cbv zeta. intros * T Obj Get Ok Inline Denied.
  eapply failed_map_binding; [exact T|exact Obj|].
  apply (proj2 (row_obtain_failure _ _ _ _ _ _ _ _ _ _ _ Get Ok Inline)).
  split; [reflexivity|]. exists j. split; [exact Denied|].
  intros other. exact (first_denial_unique _ _ _ _ _ _ _ _ Denied).
Qed.

Theorem granted_row_return : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t row rest V n d c W m result,
  let rows := row::rest in let v := VMap o k t rows in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  fetch V p = Some v -> copying v = CopyOk -> flat_map row_children rows = [] ->
  row_grants E n k t 0 (length rows) ->
  cont (local_map_env x o k t env (S n)) d (map_frame V (S n) (VMap o k t rows)) =
    Some (Returned (State ((S n,c)::W) m) result) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Returned (State W m) result).
Proof.
  cbv zeta. intros * T Obj Get Ok Inline Grant Done.
  eapply map_binding_return; [exact T|exact Obj| |exact Done].
  exact (proj2 (row_obtain_success _ _ _ _ _ _ _ _ _ _ Get Ok Inline) Grant).
Qed.

Theorem granted_row_unwind : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t row rest V n d c W m e,
  let rows := row::rest in let v := VMap o k t rows in
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  fetch V p = Some v -> copying v = CopyOk -> flat_map row_children rows = [] ->
  row_grants E n k t 0 (length rows) ->
  cont (local_map_env x o k t env (S n)) d (map_frame V (S n) (VMap o k t rows)) =
    Some (Raised (State ((S n,c)::W) m) e) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Raised (State W m) e).
Proof.
  cbv zeta. intros * T Obj Get Ok Inline Grant Done.
  eapply map_binding_unwind; [exact T|exact Obj| |exact Done].
  exact (proj2 (row_obtain_success _ _ _ _ _ _ _ _ _ _ Get Ok Inline) Grant).
Qed.
