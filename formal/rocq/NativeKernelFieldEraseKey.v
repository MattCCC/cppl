From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Definition key_operand x := match x with VIter _ _ => False | _ => True end.

Lemma erase_by_key : forall layout less p key, key_operand key ->
  map_erase layout less p key =
    (m <- as_map p ;
     let '(o, k, w, rows) := m in
     x <- of_option (coerce layout conversion_depth k key) ;
     cursor <- position less x rows 0 ;
     if snd cursor
     then store true p (VMap o k w (remove_at (fst cursor) rows)) ;; ret (RVal (VSize 1))
     else ret (RVal (VSize 0))).
Proof. intros * H. destruct key; try reflexivity. contradiction. Qed.

Theorem key_erase_miss : forall layout less p key V n o k t rows d x i s,
  key_operand key -> fetch V p = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned s (i,false)) ->
  map_erase layout less p key d (State V n) = Some (Returned s (RVal (VSize 0))).
Proof.
  intros * Key P K Find. rewrite (erase_by_key _ _ _ _ Key). unfold chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find. reflexivity.
Qed.

Theorem key_erase_hit : forall layout less p key V n o k t rows d x i W m W',
  key_operand key -> fetch V p = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  assign true W p (VMap o k t (remove_at i rows)) = Some W' ->
  map_erase layout less p key d (State V n) = Some (Returned (State W' m) (RVal (VSize 1))).
Proof.
  intros * Key P K Find A. rewrite (erase_by_key _ _ _ _ Key). unfold chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find.
  unfold store. cbn [fst snd memory]. rewrite A. reflexivity.
Qed.

Theorem member_key_erase : forall E low under args V n a f o k t rows layout less
  key d x i W m g cl fs im,
  key_operand key -> fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  lookup a W = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of W args) im = true ->
  exists W' old,
    nth_error rows i = Some old /\
    map_erase layout less (field_place a None f) key d (State V n) =
      Some (Returned (State W' m) (RVal (VSize 1))) /\
    field_effect E low under args W W' a g f (VMap o k t (remove_at i rows))
      (row_remove under (field_left W a f fs) o k t rows i old im) /\
    read_image E low under [VMap o k t [old]]
      (row_fragment under (field_left W a f fs) o k t rows i old im) = true /\
    S (length (remove_at i rows)) = length rows.
Proof.
  intros * Key P K Find L G R.
  destruct (position_at_hit _ _ _ _ _ _ _ Find) as [old Get].
  destruct (field_erase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L G R Get) as [W' Eff].
  exists W', old. split; [exact Get|]. split.
  - eapply key_erase_hit; [exact Key|exact P|exact K|exact Find|exact (proj1 Eff)].
  - split; [exact Eff|]. split.
    + rewrite (member_image _ _ _ _ _ _ _ _ _ _ _ _ L G) in R.
      eapply row_read_at; eassumption.
    + eapply erased_position_length. exact Find.
Qed.
