From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds.
Import ListNotations.
Local Open Scope nat_scope.

Theorem field_find_step : forall layout less a f key V n o k t rows d x i hit W m g v,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,hit)) ->
  lookup a W = Some (Cell g v) ->
  map_find layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W m)
      (RVal (VIter (field_place a (Some g) f) (if hit then i else length rows)))).
Proof.
  intros * P K Find L. unfold map_find, chain. rewrite (map_at _ _ _ _ _ _ _ _ P), K.
  cbn [of_option ret]. rewrite Find. cbn [snd fst].
  rewrite (current_iterator W m (field_place a None f) g v _ d eq_refl L). reflexivity.
Qed.

Theorem field_find_read : forall E low under args V n a f o k t rows layout less
  key d x i W m g cl fs im,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  map_find layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W m) (RVal (VIter (field_place a (Some g) f) i))) /\
  exists u v, nth_error rows i = Some (u,v) /\
    fetch W (field_row a g f i) = Some (VPair u v) /\
    read_image E low under [VMap o k t [(u,v)]]
      (row_fragment under (field_left W a f fs) o k t rows i (u,v) im) = true.
Proof.
  intros * P K Find L G R. split.
  - exact (field_find_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Find L).
  - destruct (position_at_hit _ _ _ _ _ _ _ Find) as [[u v] Get].
    exists u, v. split; [exact Get|]. split.
    + eapply field_row_read; [exact L| |exact Get].
      exact (proj1 (at_field _ _ _ _ _ _ _ L G)).
    + rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
      eapply row_read_at; eassumption.
Qed.

Lemma field_row_end : forall V a g cl fs f o k t rows,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  fetch V (field_row a g f (length rows)) = None.
Proof.
  intros * L G. unfold fetch. cbn [field_row extend field_place root]. rewrite L.
  cbn [field_row extend field_place current version generation is_dynamic contents
    path app path_get step_get]. rewrite Nat.eqb_refl, G.
  cbn [path_get step_get]. now rewrite (proj2 (nth_error_None rows (length rows)) (Nat.le_refl _)).
Qed.

Theorem field_find_end : forall layout less a f key V n o k t rows d x i W m g cl fs,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,false)) ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  map_find layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W m) (RVal (VIter (field_place a (Some g) f) (length rows)))) /\
  fetch W (field_row a g f (length rows)) = None.
Proof.
  intros * P K Find L G. split.
  - exact (field_find_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Find L).
  - eapply field_row_end; eassumption.
Qed.
