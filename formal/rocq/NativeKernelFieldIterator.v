From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic.
Import ListNotations.
Local Open Scope nat_scope.

Definition field_row a g f i := extend g (field_place a None f) (PRow i).

Lemma refreshed_member : forall V a g v f w,
  lookup a V = Some (Cell g v) -> fetch V (field_place a None f) = Some w ->
  fetch V (field_place a (Some g) f) = Some w.
Proof.
  intros * L H. unfold fetch in *. cbn [field_place root] in *. rewrite L in *.
  cbn [field_place current version generation path] in *. now rewrite Nat.eqb_refl.
Qed.

Lemma field_row_read : forall V a g v f o k t rows i x y,
  lookup a V = Some (Cell g v) -> fetch V (field_place a None f) = Some (VMap o k t rows) ->
  nth_error rows i = Some (x,y) -> fetch V (field_row a g f i) = Some (VPair x y).
Proof.
  intros * L H Get. unfold field_row.
  eapply (fetch_extend V _ _ _ _ (Cell g v)); [exact L|exact H|].
  cbn [step_get]. now rewrite Get.
Qed.

Theorem updated_iterator : forall E low under args V V' a g v f o k t rows im i x y,
  lookup a V = Some (Cell g v) ->
  field_effect E low under args V V' a g f (VMap o k t rows) im ->
  nth_error rows i = Some (x,y) ->
  fetch V' (field_place a (Some (S g)) f) = Some (VMap o k t rows) /\
  fetch V' (field_row a (S g) f i) = Some (VPair x y) /\
  forall j, fetch V' (field_row a g f j) = None.
Proof.
  intros * L [A [Now _]] Get.
  destruct (structural_generation V (field_place a None f) _ V' _ _ L A) as [v' U].
  change (lookup a V' = Some (Cell (S g) v')) in U.
  split; [eapply refreshed_member; eassumption|].
  split; [eapply field_row_read; eassumption|].
  intro j. unfold fetch. cbn [field_row extend field_place root]. rewrite U.
  cbn [field_row extend field_place current version is_dynamic generation].
  now rewrite (proj2 (Nat.eqb_neq g (S g)) ltac:(lia)).
Qed.

Theorem inserted_iterator : forall E low under args V V' a g v f o k t rows im i x y,
  lookup a V = Some (Cell g v) ->
  field_effect E low under args V V' a g f (VMap o k t (insert_at i (x,y) rows)) im ->
  i <= length rows ->
  fetch V' (field_row a (S g) f i) = Some (VPair x y) /\
  forall j, fetch V' (field_row a g f j) = None.
Proof.
  intros * L Eff Le.
  exact (proj2 (updated_iterator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Eff
    (nth_insert_at _ _ _ _ Le))).
Qed.

Theorem replacement_iterator : forall E low under args V V' a g v f o k t rows im i x y,
  lookup a V = Some (Cell g v) ->
  field_effect E low under args V V' a g f (VMap o k t (replace_at i (x,y) rows)) im ->
  i < length rows ->
  fetch V' (field_row a (S g) f i) = Some (VPair x y) /\
  forall j, fetch V' (field_row a g f j) = None.
Proof.
  intros * L Eff Lt.
  exact (proj2 (updated_iterator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Eff
    (nth_replace_at _ _ _ _ Lt))).
Qed.
