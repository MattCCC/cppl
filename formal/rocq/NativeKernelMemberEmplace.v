From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds.
Import ListNotations.
Local Open Scope nat_scope.

(* The comparison and construction can change the heap. Require the
   target rows and full image at the actual point of the write. *)
Theorem member_emplace : forall E low under args V n a f o k t rows layout less
  key (row : exec value) d x i s W m y z g cl fs im payload p,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned s (i,false)) ->
  row d s = Some (Returned (State W m) y) -> coerce layout conversion_depth t y = Some z ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  serve E m 0 [Row k t] = None ->
  row_grant E low under k t x z payload (allocations im) = Some p ->
  let fresh := reserved_payload E p payload in
  let out := row_insert under (field_left W a f fs) o k t rows i fresh im in
  exists W', map_emplace E layout less (field_place a None f) key row d (State V n) =
    Some (Returned (State W' (S m))
      (RVal (VPair (VIter (field_place a (Some (S g)) f) i) (VBool true)))) /\
    field_effect E low under args W W' a g f (VMap o k t (insert_at i (x,z) rows)) out /\
    fetch W' (field_row a (S g) f i) = Some (VPair x z) /\
    (forall j, fetch W' (field_row a g f j) = None) /\
    row_fragment under (field_left W a f fs) o k t (insert_at i (x,z) rows) i (x,z) out = fresh.
Proof.
  cbv zeta. intros * P K Find Run T L G R Serve Grant.
  pose proof (position_at_miss _ _ _ _ _ _ _ Find) as Bound.
  destruct (field_insert E low under args W a g cl fs f o k t rows i x z im payload p
    L G R Grant) as [W' Eff].
  destruct (inserted_iterator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Eff Bound) as [New Old].
  exists W'. split.
  - exact (emplace_insert_step E layout less (field_place a None f) key row V n o k t rows d
      x i s W m y z W' g (VObj cl fs) P K Find Run T Serve eq_refl L (proj1 Eff)).
  - split; [exact Eff|]. split; [exact New|]. split; [exact Old|].
    rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
    apply row_grant_legal in Grant.
    pose proof (proj1 (legal_row_image _ _ _ o _ _ _ _ _ _ _ Grant)) as RowImage.
    eapply inserted_fragment; eassumption.
Qed.

Theorem member_duplicate : forall E low under args V n a f o k t rows layout less
  key (row : exec value) d x i W m g cl fs im,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  map_emplace E layout less (field_place a None f) key row d (State V n) =
    Some (Returned (State W m)
      (RVal (VPair (VIter (field_place a (Some g) f) i) (VBool false)))) /\
  exists u v, fetch W (field_row a g f i) = Some (VPair u v) /\
    read_image E low under [VMap o k t [(u,v)]]
      (row_fragment under (field_left W a f fs) o k t rows i (u,v) im) = true.
Proof.
  intros * P K Find L G R. split.
  - exact (emplace_hit_step E layout less (field_place a None f) key row V n o k t rows d
      x i W m g (VObj cl fs) P K Find eq_refl L).
  - destruct (position_at_hit _ _ _ _ _ _ _ Find) as [[u v] Get]. exists u, v. split.
    + eapply field_row_read; [exact L| |exact Get].
      exact (proj1 (at_field _ _ _ _ _ _ _ L G)).
    + rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
      eapply row_read_at; eassumption.
Qed.
