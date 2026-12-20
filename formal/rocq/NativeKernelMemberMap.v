From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps.
Import ListNotations.
Local Open Scope nat_scope.

Definition field_effect E low under args V V' a g f w im :=
  assign true V (field_place a None f) w = Some V' /\
  fetch V' (field_place a None f) = Some w /\
  fetch V' (field_place a (Some g) f) = None /\
  (forall b, b <> a -> lookup b V' = lookup b V) /\
  read_image E low under (owners_of V' args) im = true.

Lemma at_field : forall V a g cl fs f x,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some x ->
  fetch V (field_place a None f) = Some x /\
  fetch V (field_place a (Some g) f) = Some x.
Proof.
  intros * L G. unfold fetch. cbn [field_place root]. rewrite L.
  cbn [field_place current version path generation contents path_get step_get].
  rewrite Nat.eqb_refl, G. split; reflexivity.
Qed.

Lemma store_field_image : forall E low under args V a g cl fs f x w im,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some x ->
  read_image E low under (field_left V a f fs ++ w :: field_right V args a f fs) im = true ->
  exists V', field_effect E low under args V V' a g f w im.
Proof.
  intros * L G R.
  destruct (structural_write V args a g cl fs f x w None L G eq_refl)
    as [V' [A [Get [Gone [Outside Image]]]]].
  exists V'. unfold field_effect. rewrite Image. auto 6.
Qed.

Theorem field_erase : forall E low under args V a g cl fs f o k t rows i old im,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of V args) im = true -> nth_error rows i = Some old ->
  exists V', field_effect E low under args V V' a g f (VMap o k t (remove_at i rows))
    (row_remove under (field_left V a f fs) o k t rows i old im).
Proof.
  intros * L G R Get. rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
  eapply store_field_image; [exact L|exact G|]. eapply erase_row_at; eassumption.
Qed.

Theorem field_insert : forall E low under args V a g cl fs f o k t rows i x y im payload p,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of V args) im = true ->
  row_grant E low under k t x y payload (allocations im) = Some p ->
  exists V', field_effect E low under args V V' a g f (VMap o k t (insert_at i (x,y) rows))
    (row_insert under (field_left V a f fs) o k t rows i (reserved_payload E p payload) im).
Proof.
  intros * L G R Grant. rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
  eapply store_field_image; [exact L|exact G|]. eapply row_grant_insert; eassumption.
Qed.

Theorem field_rebuild : forall E low under args V a g cl fs f o k t rows i old x y im payload p,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of V args) im = true -> nth_error rows i = Some old ->
  row_grant E low under k t x y payload
    (allocations (row_remove under (field_left V a f fs) o k t rows i old im)) = Some p ->
  exists V', field_effect E low under args V V' a g f (VMap o k t (replace_at i (x,y) rows))
    (row_replace under (field_left V a f fs) o k t rows i old (reserved_payload E p payload) im).
Proof.
  intros * L G R Get Grant. rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
  eapply store_field_image; [exact L|exact G|]. eapply row_grant_replace; eassumption.
Qed.
