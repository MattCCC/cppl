From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps.
Import ListNotations.
Local Open Scope nat_scope.

(* Erase by the iterator anchored at the current object generation.
   The same iterator fails before a second erase can modify memory. *)
Theorem member_iterator_erase : forall E low under args V a g cl fs f o k t rows i old im layout less n d,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  read_image E low under (owners_of V args) im = true -> nth_error rows i = Some old ->
  let p := field_place a None f in let it := VIter (field_place a (Some g) f) i in
  exists V', map_erase layout less p it d (State V n) =
    Some (Returned (State V' n) (RVal VUnit)) /\
    field_effect E low under args V V' a g f (VMap o k t (remove_at i rows))
      (row_remove under (field_left V a f fs) o k t rows i old im) /\
    forall d', map_erase layout less p it d' (State V' n) = Some Undefined.
Proof.
  cbv zeta. intros * L G Read Get.
  destruct (at_field _ _ _ _ _ _ _ L G) as [P Q].
  destruct (field_erase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L G Read Get) as [V' Eff].
  pose proof Eff as [A [Now [Gone _]]]. exists V'. split.
  - eapply iterator_erase_step; [exact P|exact Q|reflexivity|reflexivity| |exact A].
    apply nth_error_Some. congruence.
  - split; [exact Eff|]. intro. eapply iterator_erase_stale; eassumption.
Qed.

Theorem member_erase_end : forall V a g cl fs f o k t rows i layout less n d,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  length rows <= i ->
  map_erase layout less (field_place a None f) (VIter (field_place a (Some g) f) i)
    d (State V n) = Some Undefined.
Proof.
  intros * L G Le. destruct (at_field _ _ _ _ _ _ _ L G) as [P Q].
  eapply iterator_erase_end; eassumption.
Qed.

Lemma old_field_unreadable : forall V a g v old f,
  lookup a V = Some (Cell g v) -> old <> g ->
  fetch V (field_place a (Some old) f) = None.
Proof.
  intros * L N. unfold fetch. cbn [field_place root]. rewrite L.
  cbn [current field_place version generation]. now rewrite (proj2 (Nat.eqb_neq _ _) N).
Qed.

Theorem member_erase_stale : forall V a g cl fs f o k t rows old i layout less n d,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  old <> g ->
  map_erase layout less (field_place a None f) (VIter (field_place a (Some old) f) i)
    d (State V n) = Some Undefined.
Proof.
  intros * L G N. eapply iterator_erase_stale.
  - exact (proj1 (at_field _ _ _ _ _ _ _ L G)).
  - eapply old_field_unreadable; eassumption.
Qed.

Theorem member_erase_foreign : forall V a g cl fs f o k t rows q i entry layout less n d,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some (VMap o k t rows) ->
  fetch V q = Some entry -> same_place (field_place a None f) q = false ->
  map_erase layout less (field_place a None f) (VIter q i) d (State V n) = Some Undefined.
Proof.
  intros * L G Q Other. pose proof (proj1 (at_field _ _ _ _ _ _ _ L G)) as P.
  unfold map_erase, chain. rewrite (map_at _ _ _ _ _ _ _ _ P).
  unfold load. cbn [memory]. rewrite Q, Other. destruct entry; reflexivity.
Qed.
