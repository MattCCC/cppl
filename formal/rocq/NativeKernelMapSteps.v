From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxFrames NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope nat_scope.

(* Operational rules at the actual map primitive. Keep the effects of
   comparison and value construction explicit, including their counters. *)
Lemma map_at : forall V n p o k t rows d,
  fetch V p = Some (VMap o k t rows) ->
  as_map p d (State V n) = Some (Returned (State V n) (o,k,t,rows)).
Proof.
  intros * Get. unfold as_map, chain, load. cbn [memory]. rewrite Get. reflexivity.
Qed.

Lemma structural_generation : forall V p w V' g v,
  lookup (root p) V = Some (Cell g v) -> assign true V p w = Some V' ->
  exists v', lookup (root p) V' = Some (Cell (S g) v').
Proof.
  intros * L A. unfold assign in A. rewrite L in A. destruct (current p _); [|discriminate].
  destruct (path_set _ _ _) as [v'|]; [|discriminate].
  injection A as <-. exists v'. eapply lookup_update_same. exact L.
Qed.

Lemma current_iterator : forall V n p g v i d,
  version p = None -> lookup (root p) V = Some (Cell g v) ->
  iterator p i d (State V n) =
    Some (Returned (State V n) (VIter (Place (root p) (Some g) (path p)) i)).
Proof.
  intros * No L. unfold iterator, chain, anchor. cbn [memory]. rewrite L.
  unfold current. rewrite No. reflexivity.
Qed.

Theorem iterator_erase_step : forall layout less p q i V n o k t rows V' d,
  fetch V p = Some (VMap o k t rows) -> fetch V q = Some (VMap o k t rows) ->
  root p = root q -> path p = path q -> i < length rows ->
  assign true V p (VMap o k t (remove_at i rows)) = Some V' ->
  map_erase layout less p (VIter q i) d (State V n) =
    Some (Returned (State V' n) (RVal VUnit)).
Proof.
  intros * P Q Root Path Lt A. unfold map_erase, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P). unfold load. cbn [memory]. rewrite Q.
  rewrite (same_place_paths _ _ Root Path), (proj2 (Nat.ltb_lt _ _) Lt).
  unfold store. cbn [andb memory]. rewrite A. reflexivity.
Qed.

Theorem iterator_erase_stale : forall layout less p q i V n o k t rows d,
  fetch V p = Some (VMap o k t rows) -> fetch V q = None ->
  map_erase layout less p (VIter q i) d (State V n) = Some Undefined.
Proof.
  intros * P Q. unfold map_erase, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P). unfold load. cbn [memory]. now rewrite Q.
Qed.

Theorem iterator_erase_end : forall layout less p q i V n o k t rows d,
  fetch V p = Some (VMap o k t rows) -> fetch V q = Some (VMap o k t rows) ->
  length rows <= i ->
  map_erase layout less p (VIter q i) d (State V n) = Some Undefined.
Proof.
  intros * P Q Le. unfold map_erase, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P). unfold load. cbn [memory]. rewrite Q.
  rewrite (proj2 (Nat.ltb_ge _ _) Le), andb_false_r. reflexivity.
Qed.

Theorem emplace_hit_step : forall E layout less p key (row : exec value) V n o k t rows d x i W m g v,
  fetch V p = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned (State W m) (i,true)) ->
  version p = None -> lookup (root p) W = Some (Cell g v) ->
  map_emplace E layout less p key row d (State V n) =
    Some (Returned (State W m)
      (RVal (VPair (VIter (Place (root p) (Some g) (path p)) i) (VBool false)))).
Proof.
  intros * P K Find No L. unfold map_emplace, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find.
  cbn [snd fst]. rewrite (current_iterator _ _ _ _ _ _ _ No L). reflexivity.
Qed.

Theorem emplace_refusal_step : forall E layout less p key (row : exec value) V n o k t rows d x i s W m y z e,
  fetch V p = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned s (i,false)) ->
  row d s = Some (Returned (State W m) y) -> coerce layout conversion_depth t y = Some z ->
  serve E m 0 [Row k t] = Some e ->
  map_emplace E layout less p key row d (State V n) = Some (Raised (State W (S m)) e).
Proof.
  intros * P K Find Run T Denied. unfold map_emplace, chain.
  rewrite (map_at _ _ _ _ _ _ _ _ P), K. cbn [of_option ret]. rewrite Find.
  cbn [snd]. rewrite Run, T. unfold acquire. cbn [of_option ret next memory]. now rewrite Denied.
Qed.

Theorem emplace_insert_step : forall E layout less p key (row : exec value) V n o k t rows d x i s W m y z W' g v,
  fetch V p = Some (VMap o k t rows) ->
  coerce layout conversion_depth k key = Some x ->
  position less x rows 0 d (State V n) = Some (Returned s (i,false)) ->
  row d s = Some (Returned (State W m) y) -> coerce layout conversion_depth t y = Some z ->
  serve E m 0 [Row k t] = None -> version p = None ->
  lookup (root p) W = Some (Cell g v) ->
  assign true W p (VMap o k t (insert_at i (x,z) rows)) = Some W' ->
  map_emplace E layout less p key row d (State V n) =
    Some (Returned (State W' (S m))
      (RVal (VPair (VIter (Place (root p) (Some (S g)) (path p)) i) (VBool true)))).
Proof.
  intros * P K Find Run T Grant No L A.
  destruct (structural_generation _ _ _ _ _ _ L A) as [v' Updated].
  unfold map_emplace, chain. rewrite (map_at _ _ _ _ _ _ _ _ P), K.
  cbn [of_option ret]. rewrite Find. cbn [fst snd]. rewrite Run, T.
  unfold acquire. cbn [of_option ret next memory]. rewrite Grant. unfold store. cbn [memory next]. rewrite A.
  rewrite (current_iterator _ _ _ _ _ _ _ No Updated). reflexivity.
Qed.
