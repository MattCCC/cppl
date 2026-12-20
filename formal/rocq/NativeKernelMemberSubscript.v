From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds NativeKernelFieldSubscript.
Import ListNotations.
Local Open Scope nat_scope.

Theorem member_subscript_insert : forall E low under args V n a f o k t rows layout less
  key d x i W m z g cl fs im payload p,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,false)) ->
  blank layout 8 t = Some z ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  serve E m 0 [Row k t] = None ->
  row_grant E low under k t x z payload (allocations im) = Some p ->
  let fresh := reserved_payload E p payload in
  let out := row_insert under (field_left W a f fs) o k t rows i fresh im in
  exists W', map_subscript E layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W' (S m)) (RLoc (field_mapped a (S g) f i))) /\
    field_effect E low under args W W' a g f (VMap o k t (insert_at i (x,z) rows)) out /\
    fetch W' (field_mapped a (S g) f i) = Some z /\
    (forall j, fetch W' (field_mapped a g f j) = None) /\
    row_fragment under (field_left W a f fs) o k t (insert_at i (x,z) rows) i (x,z) out = fresh.
Proof.
  cbv zeta. intros * P K Find B L G R Serve Grant.
  pose proof (position_at_miss _ _ _ _ _ _ _ Find) as Bound.
  destruct (field_insert E low under args W a g cl fs f o k t rows i x z im payload p
    L G R Grant) as [W' Eff].
  destruct (inserted_iterator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Eff Bound) as [New Old].
  exists W'. split.
  - eapply subscript_insert; [exact P|exact K|exact Find|exact B|exact Serve|exact L|exact (proj1 Eff)].
  - split; [exact Eff|]. split; [eapply mapped_field_read; exact New|].
    split; [intro; apply mapped_field_expired, Old|].
    rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
    apply row_grant_legal in Grant.
    pose proof (proj1 (legal_row_image _ _ _ o _ _ _ _ _ _ _ Grant)) as RowImage.
    eapply inserted_fragment; eassumption.
Qed.

Theorem member_subscript_hit : forall E low under args V n a f o k t rows layout less
  key d x i W m g cl fs im,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  map_subscript E layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W m) (RLoc (field_mapped a g f i))) /\
  exists u v, fetch W (field_mapped a g f i) = Some v /\
    read_image E low under [VMap o k t [(u,v)]]
      (row_fragment under (field_left W a f fs) o k t rows i (u,v) im) = true.
Proof.
  intros * P K Find L G R. split.
  - eapply subscript_hit; [exact P|exact K|exact Find|exact L].
  - destruct (position_at_hit _ _ _ _ _ _ _ Find) as [[u v] Get]. exists u, v. split.
    + eapply mapped_field_read. eapply field_row_read; [exact L| |exact Get].
      exact (proj1 (at_field _ _ _ _ _ _ _ L G)).
    + rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
      eapply row_read_at; eassumption.
Qed.
