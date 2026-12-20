From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds.
Import ListNotations.
Local Open Scope nat_scope.

Definition field_mapped a g f i := member (field_row a g f i) s_second.

Lemma mapped_field_read : forall V a g f i x y,
  fetch V (field_row a g f i) = Some (VPair x y) ->
  fetch V (field_mapped a g f i) = Some y.
Proof.
  intros * Get. unfold field_mapped. eapply fetch_member; [exact Get|reflexivity].
Qed.

Lemma mapped_field_expired : forall V a g f i,
  fetch V (field_row a g f i) = None ->
  fetch V (field_mapped a g f i) = None.
Proof.
  intros * Gone. unfold field_mapped, member, fetch in *. cbn [root path version].
  destruct (lookup _ V) as [c|]; [|reflexivity].
  unfold current in *. cbn [version]. destruct (match version (field_row a g f i) with
    | Some j => Nat.eqb j (generation c) | None => true end); [|reflexivity].
  now rewrite path_get_app, Gone.
Qed.

Lemma field_part : forall V a g v f i d m,
  lookup a V = Some (Cell g v) ->
  part (field_place a None f) (PRow i) d (State V m) =
    Some (Returned (State V m) (field_row a g f i)).
Proof.
  intros * L. unfold part. cbn [memory field_place root]. rewrite L. reflexivity.
Qed.

Theorem subscript_hit : forall E layout less a f key V n o k t rows d x i W m g v,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  lookup a W = Some (Cell g v) ->
  map_subscript E layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W m) (RLoc (field_mapped a g f i))).
Proof.
  intros * P K Find L. unfold map_subscript, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find.
  cbn [snd fst ret]. rewrite (field_part _ _ _ _ _ _ _ _ L). reflexivity.
Qed.

Theorem subscript_refusal : forall E layout less a f key V n o k t rows d x i W m z e,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,false)) ->
  blank layout 8 t = Some z -> serve E m 0 [Row k t] = Some e ->
  map_subscript E layout less (field_place a None f) key d (State V n) =
    Some (Raised (State W (S m)) e).
Proof.
  intros * P K Find B Denied. unfold map_subscript, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find.
  cbn [snd]. rewrite B. unfold acquire. cbn [of_option ret next memory]. now rewrite Denied.
Qed.

Theorem subscript_insert : forall E layout less a f key V n o k t rows d x i W m z W' g v,
  fetch V (field_place a None f) = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,false)) ->
  blank layout 8 t = Some z -> serve E m 0 [Row k t] = None ->
  lookup a W = Some (Cell g v) ->
  assign true W (field_place a None f) (VMap o k t (insert_at i (x,z) rows)) = Some W' ->
  map_subscript E layout less (field_place a None f) key d (State V n) =
    Some (Returned (State W' (S m)) (RLoc (field_mapped a (S g) f i))).
Proof.
  intros * P K Find B Grant L A.
  destruct (structural_generation W (field_place a None f) _ W' g v L A) as [v' Updated].
  change (lookup a W' = Some (Cell (S g) v')) in Updated.
  unfold map_subscript, chain. rewrite (map_at _ _ _ _ _ _ _ _ P), K.
  cbn [of_option ret]. rewrite Find. cbn [fst snd]. rewrite B.
  unfold acquire. cbn [of_option ret next memory]. rewrite Grant.
  unfold store. cbn [memory next]. rewrite A.
  rewrite (field_part _ _ _ _ _ _ _ _ Updated). reflexivity.
Qed.
