(* NativeCxxMachine searches the rows of a map in their order (`position`). A
   map of the program is a search tree, and these are the comparisons its
   searches issue, as computations:

   - ordered_table.hpp, in find, insert and remove, so in operator[],
     try_emplace, emplace and erase: at each node Less{}(key, node), and when
     that is false Less{}(node, key).
   - std::map: lower_bound asks comp(node, key) down the tree, and find then
     asks comp(key, row) once, of the row lower_bound gives.

   On rows sorted by a strict weak order that the comparison computes, each
   ends at the row where `position` ends, with the store as it was and no
   exception but a failed allocation. That row is the one the keys determine:
   the row equivalent to the key, or the place that keeps the rows sorted.
   Each premise is needed: rows that are not sorted part the searches
   (`unsorted_rows_part`), so does a comparison that is no strict weak order
   (`unordered_rows_part`), and on a key outside its domain the comparison is
   undefined (`outside_key_undefined`). *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeCxxMaps.
Import ListNotations.
Local Open Scope exec_scope.

(* A computation ends in one way. *)
Lemma ends_once : forall A (m : exec A) s o o', ends m s o -> ends m s o' -> o = o'.
Proof.
  intros A m s o o' [i R] [j R']. pose proof (R (i + j) ltac:(lia)) as H.
  rewrite (R' (i + j) ltac:(lia)) in H. congruence.
Qed.

(* ordered_table.hpp: the row a search ends at, counted in the order of the
   rows, and whether the key is there. *)
Fixpoint tree_position (less : precedes) (key : value) (t : ordered_tree (value * value)) (i : nat) : exec (nat * bool) :=
  match t with
  | OTEmpty => ret (i, false)
  | OTNode l (k, _) r =>
      before <- less key k ;
      if before then tree_position less key l i
      else after <- less k key ;
           if after then tree_position less key r (i + S (length (tree_rows l)))
           else ret (i + length (tree_rows l), true)
  end.

(* std::map: lower_bound, the number of rows before the key. *)
Fixpoint tree_bound (less : precedes) (key : value) (t : ordered_tree (value * value)) (i : nat) : exec nat :=
  match t with
  | OTEmpty => ret i
  | OTNode l (k, _) r =>
      before <- less k key ;
      if before then tree_bound less key r (i + S (length (tree_rows l))) else tree_bound less key l i
  end.

(* std::map::find: the row lower_bound gives, unless the key is before it. *)
Definition bound_position (less : precedes) (key : value) (t : ordered_tree (value * value)) : exec (nat * bool) :=
  j <- tree_bound less key t 0 ;
  match nth_error (tree_rows t) j with
  | Some (k, _) => after <- less key k ; ret (j, negb after)
  | None => ret (j, false)
  end.

Section Search.
Variables (K : Type) (enc : K -> value) (fits : K -> Prop) (lt : K -> K -> bool).

(* A strict weak order of the keys that fit. *)
Definition weak_order : Prop :=
  (forall a, fits a -> lt a a = false) /\
  (forall a b c, fits a -> fits b -> fits c -> lt a b = true -> lt b c = true -> lt a c = true) /\
  (forall a b c, fits a -> fits b -> fits c ->
     lt a b = false -> lt b a = false -> lt b c = false -> lt c b = false -> lt a c = false /\ lt c a = false).

Lemma weak_asymmetric : weak_order -> forall a b, fits a -> fits b -> lt a b = true -> lt b a = false.
Proof.
  intros [Irr [Tr _]] a b Fa Fb E. destruct (lt b a) eqn:F; [|reflexivity].
  pose proof (Tr a b a Fa Fb Fa E F) as H. rewrite (Irr a Fa) in H. discriminate H.
Qed.
(* A key before one equivalent to k is before k. *)
Lemma weak_before_equivalent : weak_order -> forall b a k, fits b -> fits a -> fits k ->
  lt b a = true -> lt k a = false -> lt a k = false -> lt b k = true.
Proof.
  intros [Irr [Tr Inc]] b a k Fb Fa Fk Ba Ka Ak. destruct (lt b k) eqn:Bk; [reflexivity|].
  destruct (lt k b) eqn:Kb.
  - rewrite (Tr k b a Fk Fb Fa Kb Ba) in Ka. discriminate Ka.
  - destruct (Inc b k a Fb Fk Fa Bk Kb Ka Ak) as [F _]. rewrite F in Ba. discriminate Ba.
Qed.

(* Where the search along the keys ends: past keys that are all before the
   key, or among the first keys when one of them is not. *)
Lemma seat_whole : forall k xs, Forall (fun b => lt b k = true) xs -> seat K lt k xs = (length xs, false).
Proof.
  intros k xs. induction xs as [|x xs IH]; intros F; [reflexivity|].
  apply Forall_cons_iff in F as [F1 F]. cbv beta in F1. cbn [seat length]. rewrite F1, (IH F). reflexivity.
Qed.
Lemma seat_passes : forall k xs ys, Forall (fun b => lt b k = true) xs ->
  seat K lt k (xs ++ ys) = (length xs + fst (seat K lt k ys), snd (seat K lt k ys)).
Proof.
  intros k xs ys. induction xs as [|x xs IH]; intros F.
  - cbn [app length Nat.add]. destruct (seat K lt k ys); reflexivity.
  - apply Forall_cons_iff in F as [F1 F]. cbv beta in F1. cbn [app seat length]. rewrite F1, (IH F). reflexivity.
Qed.
Lemma seat_stops : forall k xs ys, fst (seat K lt k xs) < length xs -> seat K lt k (xs ++ ys) = seat K lt k xs.
Proof.
  intros k xs ys. induction xs as [|x xs IH]; intros L; cbn [seat fst length] in L; [lia|].
  cbn [app seat]. revert L. destruct (lt x k); cbn [fst]; intros L; [|reflexivity].
  rewrite IH by lia. reflexivity.
Qed.
Lemma seat_reach : forall k xs, Forall (fun b => lt b k = true) xs \/ fst (seat K lt k xs) < length xs.
Proof.
  intros k xs. induction xs as [|x xs IH]; [left; constructor|].
  cbn [seat length]. destruct (lt x k) eqn:E; [|right; cbn [fst]; lia].
  destruct IH as [F|L]; [left; constructor; [exact E|exact F] | right; cbn [fst]; lia].
Qed.

(* The key is at the row the search ends at exactly when it is not before
   that row's key, and then neither is before the other. *)
Lemma seat_row : forall k ks, snd (seat K lt k ks) =
  match nth_error ks (fst (seat K lt k ks)) with Some a => negb (lt k a) | None => false end.
Proof.
  intros k ks. induction ks as [|x ks IH]; [reflexivity|].
  cbn [seat]. destruct (lt x k); cbn [fst snd nth_error]; [exact IH|reflexivity].
Qed.
Lemma seat_hit : forall k ks, snd (seat K lt k ks) = true ->
  exists a, nth_error ks (fst (seat K lt k ks)) = Some a /\ lt a k = false /\ lt k a = false.
Proof.
  intros k ks. induction ks as [|x ks IH]; cbn [seat]; [cbn [snd]; intros Hit; discriminate Hit|].
  destruct (lt x k) eqn:Xk; cbn [fst snd nth_error]; [exact IH|].
  intros Hit. apply negb_true_iff in Hit. exists x. split; [reflexivity|]. split; assumption.
Qed.

(* The search ends where one key of the list sends it: on its left when the
   key is before it, on its right when it is before the key, and at it when
   neither is. *)
Lemma seat_left : weak_order -> forall k xs a ys, fits k -> fits a -> lt k a = true ->
  seat K lt k (xs ++ a :: ys) = seat K lt k xs.
Proof.
  intros W k xs a ys Fk Fa Ka. pose proof (weak_asymmetric W k a Fk Fa Ka) as Ak.
  destruct (seat_reach k xs) as [F|L]; [|exact (seat_stops k xs (a :: ys) L)].
  rewrite (seat_passes k xs (a :: ys) F), (seat_whole k xs F). cbn [seat]. rewrite Ak, Ka.
  cbn [fst snd negb]. rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma seat_right : weak_order -> forall k xs a ys, Forall fits xs -> fits k -> fits a ->
  Forall (fun b => lt b a = true) xs -> lt a k = true ->
  seat K lt k (xs ++ a :: ys) = (length xs + S (fst (seat K lt k ys)), snd (seat K lt k ys)).
Proof.
  intros [_ [Tr _]] k xs a ys Fx Fk Fa Before Ak.
  assert (F : Forall (fun b => lt b k = true) xs).
  { rewrite Forall_forall in Fx, Before |- *. intros b I. exact (Tr b a k (Fx b I) Fa Fk (Before b I) Ak). }
  rewrite (seat_passes k xs (a :: ys) F). cbn [seat]. rewrite Ak. reflexivity.
Qed.
Lemma seat_here : weak_order -> forall k xs a ys, Forall fits xs -> fits k -> fits a ->
  Forall (fun b => lt b a = true) xs -> lt k a = false -> lt a k = false ->
  seat K lt k (xs ++ a :: ys) = (length xs, true).
Proof.
  intros W k xs a ys Fx Fk Fa Before Ka Ak.
  assert (F : Forall (fun b => lt b k = true) xs).
  { rewrite Forall_forall in Fx, Before |- *. intros b I.
    exact (weak_before_equivalent W b a k (Fx b I) Fa Fk (Before b I) Ka Ak). }
  rewrite (seat_passes k xs (a :: ys) F). cbn [seat]. rewrite Ak, Ka.
  cbn [fst snd negb]. rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma seat_first : forall k xs a ys, lt a k = false -> fst (seat K lt k (xs ++ a :: ys)) = fst (seat K lt k xs).
Proof.
  intros k xs a ys Ak. destruct (seat_reach k xs) as [F|L]; [|rewrite (seat_stops k xs (a :: ys) L); reflexivity].
  rewrite (seat_passes k xs (a :: ys) F), (seat_whole k xs F). cbn [seat]. rewrite Ak. cbn [fst].
  apply Nat.add_0_r.
Qed.

(* The keys on the two sides of one key of a sorted list. *)
Lemma sorted_parts : forall xs a ys, StronglySorted (fun x y => lt x y = true) (xs ++ a :: ys) ->
  StronglySorted (fun x y => lt x y = true) xs /\ StronglySorted (fun x y => lt x y = true) ys /\
  Forall (fun b => lt b a = true) xs.
Proof.
  intros xs a ys So. destruct (strong_sorted_append_parts _ _ _ _ So) as [L [R Cross]].
  apply StronglySorted_inv in R. destruct R as [R _].
  split; [exact L|]. split; [exact R|].
  apply Forall_forall. intros b I. cbv beta. apply (Cross b a I). simpl. left. reflexivity.
Qed.

(* The row the keys determine, whatever comparisons find it: the row
   equivalent to the key, or the place between the keys before the key and
   the keys it is before. *)
Lemma seat_found : weak_order -> forall k xs a ys, Forall fits (xs ++ a :: ys) -> fits k ->
  StronglySorted (fun x y => lt x y = true) (xs ++ a :: ys) -> lt k a = false -> lt a k = false ->
  seat K lt k (xs ++ a :: ys) = (length xs, true).
Proof.
  intros W k xs a ys F Fk So Ka Ak. apply Forall_app in F as [Fx Fa]. apply Forall_cons_iff in Fa as [Fa _].
  destruct (sorted_parts xs a ys So) as [_ [_ Before]].
  exact (seat_here W k xs a ys Fx Fk Fa Before Ka Ak).
Qed.
Lemma seat_absent : weak_order -> forall k xs ys, Forall fits ys -> fits k ->
  Forall (fun b => lt b k = true) xs -> Forall (fun b => lt k b = true) ys ->
  seat K lt k (xs ++ ys) = (length xs, false).
Proof.
  intros W k xs ys Fy Fk Bx Ay. rewrite (seat_passes k xs ys Bx). destruct ys as [|b ys].
  - cbn [seat fst snd]. rewrite Nat.add_0_r. reflexivity.
  - apply Forall_cons_iff in Fy as [Fb _]. apply Forall_cons_iff in Ay as [Kb _]. cbv beta in Kb.
    cbn [seat]. rewrite (weak_asymmetric W k b Fk Fb Kb), Kb. cbn [fst snd negb]. rewrite Nat.add_0_r. reflexivity.
Qed.

(* The keys of rows, split at one row. *)
Lemma split_keys : forall (ks : list K) (us : list value) (k : value) (vs : list value),
  map enc ks = us ++ k :: vs ->
  exists xs a ys, ks = xs ++ a :: ys /\ map enc xs = us /\ enc a = k /\ map enc ys = vs.
Proof.
  intros ks us. revert ks. induction us as [|u us IH]; intros [|a ks] k vs H; cbn [map app] in H; try discriminate H.
  - injection H as Ha Hr. exists [], a, ks. split; [reflexivity|]. split; [reflexivity|]. split; assumption.
  - injection H as Ha Hr. destruct (IH ks k vs Hr) as (xs & b & ys & -> & Hx & Hb & Hy).
    exists (a :: xs), b, ys. split; [reflexivity|]. split; [cbn [map]; rewrite Ha, Hx; reflexivity|]. split; assumption.
Qed.
Lemma keyed_row : forall (rows : list (value * value)) ks j, map fst rows = map enc ks ->
  match nth_error ks j with
  | Some a => exists v, nth_error rows j = Some (enc a, v)
  | None => nth_error rows j = None
  end.
Proof.
  intros rows. induction rows as [|[k0 v0] rows IH]; intros [|a ks] j H; cbn [map fst] in H; try discriminate H.
  - destruct j; cbn [nth_error]; reflexivity.
  - injection H as -> H. destruct j as [|j]; cbn [nth_error]; [exists v0; reflexivity | exact (IH ks j H)].
Qed.

(* The search of ordered_table.hpp ends where the search along the rows does. *)
Lemma wp_tree_position : weak_order -> forall less t ks k i (Q : state -> nat * bool -> Prop) E M n,
  compares_by K enc fits lt less -> below n M -> map fst (tree_rows t) = map enc ks -> Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks ->
  (forall n', n <= n' -> Q (State M n') (i + fst (seat K lt k ks), snd (seat K lt k ks))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (tree_position less (enc k) t i) Q E (State M n).
Proof.
  intros W less t. induction t as [|l IHl [k0 v0] r IHr]; intros ks k i Q E M n C B Hm F Fk So HQ HE.
  - destruct ks as [|a ks]; cbn [tree_rows map] in Hm; [|discriminate Hm]. cbn [tree_position]. apply wp_ret.
    specialize (HQ n (le_n n)). cbn [seat fst snd] in HQ. rewrite Nat.add_0_r in HQ. exact HQ.
  - cbn [tree_rows] in Hm. rewrite map_app in Hm. cbn [map fst] in Hm. symmetry in Hm.
    destruct (split_keys ks _ _ _ Hm) as (xs & a & ys & -> & Hl & <- & Hr).
    apply Forall_app in F as [Fx Fa]. apply Forall_cons_iff in Fa as [Fa Fy].
    destruct (sorted_parts xs a ys So) as [Sx [Sy Before]].
    assert (Len : length (tree_rows l) = length xs).
    { pose proof (f_equal (@length value) Hl) as H. rewrite !length_map in H. symmetry. exact H. }
    cbn [tree_position]. apply wp_chain. eapply wp_pure; [exact (C k a M n B Fk Fa) | |].
    2: { intros n' e L X. apply HE; assumption. }
    intros n' x L ->. cbv beta. destruct (lt k a) eqn:Ka.
    + apply (IHl xs k i Q E M n'); [exact C | eapply below_later; eauto | symmetry; exact Hl | exact Fx | exact Fk | exact Sx | |].
      * intros m L'. specialize (HQ m ltac:(lia)). rewrite (seat_left W k xs a ys Fk Fa Ka) in HQ. exact HQ.
      * intros m x' L' X. apply HE; [lia | exact X].
    + apply wp_chain. eapply wp_pure; [exact (C a k M n' (below_later _ _ _ B L) Fa Fk) | |].
      2: { intros n'' e L' X. apply HE; [lia | exact X]. }
      intros n'' y L' ->. cbv beta. destruct (lt a k) eqn:Ak.
      * apply (IHr ys k (i + S (length (tree_rows l))) Q E M n'');
          [exact C | eapply below_later; [exact B | lia] | symmetry; exact Hr | exact Fy | exact Fk | exact Sy | |].
        -- intros m L''. specialize (HQ m ltac:(lia)).
           rewrite (seat_right W k xs a ys Fx Fk Fa Before Ak) in HQ. cbn [fst snd] in HQ.
           match goal with |- Q _ (?u, _) => replace u with (i + (length xs + S (fst (seat K lt k ys)))) by lia end.
           exact HQ.
        -- intros m x' L'' X. apply HE; [lia | exact X].
      * apply wp_ret. specialize (HQ n'' ltac:(lia)).
        rewrite (seat_here W k xs a ys Fx Fk Fa Before Ka Ak) in HQ. cbn [fst snd] in HQ.
        rewrite Len. exact HQ.
Qed.

(* lower_bound ends at the number of rows before the key. *)
Lemma wp_tree_bound : weak_order -> forall less t ks k i (Q : state -> nat -> Prop) E M n,
  compares_by K enc fits lt less -> below n M -> map fst (tree_rows t) = map enc ks -> Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks ->
  (forall n', n <= n' -> Q (State M n') (i + fst (seat K lt k ks))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (tree_bound less (enc k) t i) Q E (State M n).
Proof.
  intros W less t. induction t as [|l IHl [k0 v0] r IHr]; intros ks k i Q E M n C B Hm F Fk So HQ HE.
  - destruct ks as [|a ks]; cbn [tree_rows map] in Hm; [|discriminate Hm]. cbn [tree_bound]. apply wp_ret.
    specialize (HQ n (le_n n)). cbn [seat fst] in HQ. rewrite Nat.add_0_r in HQ. exact HQ.
  - cbn [tree_rows] in Hm. rewrite map_app in Hm. cbn [map fst] in Hm. symmetry in Hm.
    destruct (split_keys ks _ _ _ Hm) as (xs & a & ys & -> & Hl & <- & Hr).
    apply Forall_app in F as [Fx Fa]. apply Forall_cons_iff in Fa as [Fa Fy].
    destruct (sorted_parts xs a ys So) as [Sx [Sy Before]].
    assert (Len : length (tree_rows l) = length xs).
    { pose proof (f_equal (@length value) Hl) as H. rewrite !length_map in H. symmetry. exact H. }
    cbn [tree_bound]. apply wp_chain. eapply wp_pure; [exact (C a k M n B Fa Fk) | |].
    2: { intros n' e L X. apply HE; assumption. }
    intros n' x L ->. cbv beta. destruct (lt a k) eqn:Ak.
    + apply (IHr ys k (i + S (length (tree_rows l))) Q E M n');
        [exact C | eapply below_later; eauto | symmetry; exact Hr | exact Fy | exact Fk | exact Sy | |].
      * intros m L'. specialize (HQ m ltac:(lia)).
        rewrite (seat_right W k xs a ys Fx Fk Fa Before Ak) in HQ. cbn [fst] in HQ.
        match goal with |- Q _ ?u => replace u with (i + (length xs + S (fst (seat K lt k ys)))) by lia end.
        exact HQ.
      * intros m x' L' X. apply HE; [lia | exact X].
    + apply (IHl xs k i Q E M n'); [exact C | eapply below_later; eauto | symmetry; exact Hl | exact Fx | exact Fk | exact Sx | |].
      * intros m L'. specialize (HQ m ltac:(lia)). rewrite (seat_first k xs a ys Ak) in HQ. exact HQ.
      * intros m x' L' X. apply HE; [lia | exact X].
Qed.

(* find of std::map ends where the search along the rows does. *)
Lemma wp_bound_position : weak_order -> forall less t ks k (Q : state -> nat * bool -> Prop) E M n,
  compares_by K enc fits lt less -> below n M -> map fst (tree_rows t) = map enc ks -> Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks ->
  (forall n', n <= n' -> Q (State M n') (seat K lt k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (bound_position less (enc k) t) Q E (State M n).
Proof.
  intros W less t ks k Q E M n C B Hm F Fk So HQ HE. unfold bound_position. apply wp_chain.
  apply (wp_tree_bound W less t ks k 0 _ E M n C B Hm F Fk So); [|exact HE].
  intros n' L. cbv beta. cbn [Nat.add].
  pose proof (keyed_row (tree_rows t) ks (fst (seat K lt k ks)) Hm) as Row.
  pose proof (seat_row k ks) as Flag. revert Row Flag.
  destruct (nth_error ks (fst (seat K lt k ks))) as [a|] eqn:At; cbv beta iota; intros Row Flag.
  - destruct Row as [v Row]. rewrite Row. cbv beta iota.
    assert (Fa : fits a). { rewrite Forall_forall in F. exact (F a (nth_error_In _ _ At)). }
    apply wp_chain. eapply wp_pure; [exact (C k a M n' (below_later _ _ _ B L) Fk Fa) | |].
    2: { intros n'' e L' X. apply HE; [lia | exact X]. }
    intros n'' y L' ->. cbv beta. apply wp_ret. specialize (HQ n'' ltac:(lia)).
    match goal with |- Q _ ?u => replace u with (seat K lt k ks) end; [exact HQ|].
    revert Flag. destruct (seat K lt k ks) as [j hit]. cbn [fst snd]. intros Flag. rewrite Flag. reflexivity.
  - rewrite Row. cbv beta iota. apply wp_ret. specialize (HQ n' L).
    match goal with |- Q _ ?u => replace u with (seat K lt k ks) end; [exact HQ|].
    revert Flag. destruct (seat K lt k ks) as [j hit]. cbn [fst snd]. intros Flag. rewrite Flag. reflexivity.
Qed.

(* Searches that return report one row, whichever comparisons they issue. *)
Theorem positions_agree : weak_order -> forall less t ks k i M n n' s s' a b,
  compares_by K enc fits lt less -> below n M -> below n' M ->
  map fst (tree_rows t) = map enc ks -> Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks ->
  ends (position less (enc k) (tree_rows t) i) (State M n) (Returned s a) ->
  ends (tree_position less (enc k) t i) (State M n') (Returned s' b) ->
  a = (i + fst (seat K lt k ks), snd (seat K lt k ks)) /\ b = a /\ memory s = M /\ memory s' = M.
Proof.
  intros W less t ks k i M n n' s s' a b C B B' Hm F Fk So P T.
  assert (X : wp (position less (enc k) (tree_rows t) i)
      (fun u r => memory u = M /\ r = (i + fst (seat K lt k ks), snd (seat K lt k ks)))
      (fun _ _ => True) (State M n)).
  { apply (wp_position K enc fits lt less (tree_rows t) ks k i _ _ M n C B Hm F Fk).
    - intros m L. cbv beta. split; reflexivity.
    - intros m e L Bad. exact I. }
  assert (Y : wp (tree_position less (enc k) t i)
      (fun u r => memory u = M /\ r = (i + fst (seat K lt k ks), snd (seat K lt k ks)))
      (fun _ _ => True) (State M n')).
  { apply (wp_tree_position W less t ks k i _ _ M n' C B' Hm F Fk So).
    - intros m L. cbv beta. split; reflexivity.
    - intros m e L Bad. exact I. }
  destruct X as [o [R H]]. pose proof (ends_once _ _ _ _ _ R P) as Eo. subst o.
  destruct Y as [o [R' H']]. pose proof (ends_once _ _ _ _ _ R' T) as Eo. subst o.
  cbv beta iota in H, H'. destruct H as [Ms ->]. destruct H' as [Ms' ->].
  split; [reflexivity|]. split; [reflexivity|]. split; assumption.
Qed.

(* A row put where the search for its key ends leaves the keys sorted. *)
Lemma seat_insert : weak_order -> forall k ks, Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks -> snd (seat K lt k ks) = false ->
  StronglySorted (fun x y => lt x y = true) (insert_at (fst (seat K lt k ks)) k ks).
Proof.
  intros [_ [Tr _]] k ks. induction ks as [|x ks IH]; intros F Fk So Miss.
  - change (StronglySorted (fun x y => lt x y = true) [k]). repeat constructor.
  - apply Forall_cons_iff in F as [Fx F]. apply StronglySorted_inv in So. destruct So as [So Hd].
    cbn [seat] in Miss |- *. revert Miss. destruct (lt x k) eqn:Xk; cbn [fst snd]; intros Miss.
    + change (StronglySorted (fun x y => lt x y = true) (x :: insert_at (fst (seat K lt k ks)) k ks)).
      constructor; [exact (IH F Fk So Miss)|].
      apply Forall_forall. intros y I. apply in_insert_at in I. destruct I as [->|I]; [exact Xk|].
      rewrite Forall_forall in Hd. exact (Hd y I).
    + apply negb_false_iff in Miss.
      change (StronglySorted (fun x y => lt x y = true) (k :: x :: ks)).
      constructor; [constructor; assumption|]. constructor; [exact Miss|].
      rewrite Forall_forall in F, Hd |- *. intros y I. exact (Tr k x y Fk Fx (F y I) Miss (Hd y I)).
Qed.
End Search.

(* A row taken out leaves the keys sorted. *)
Lemma remove_sorted : forall A (R : A -> A -> Prop) i (l : list A), StronglySorted R l -> StronglySorted R (remove_at i l).
Proof.
  intros A R i. induction i as [|i IH]; intros [|x l] So; try exact So.
  - apply StronglySorted_inv in So. exact (proj1 So).
  - apply StronglySorted_inv in So. destruct So as [So Hd].
    change (StronglySorted R (x :: remove_at i l)). constructor; [exact (IH l So)|].
    apply Forall_forall. intros y I. rewrite Forall_forall in Hd. apply Hd. eapply in_remove_at. exact I.
Qed.

(* Rows that are not sorted: the table finds the key at its root, and the
   search along the rows stops at the row before it and reports no key. *)
Definition unsorted : ordered_tree (value * value) :=
  OTNode (OTNode OTEmpty (VInt (KU 32) 2, VUnit) OTEmpty) (VInt (KU 32) 1, VUnit) OTEmpty.

Example unsorted_rows_part : forall d s,
  tree_position natural_order (VInt (KU 32) 1) unsorted 0 d s = Some (Returned s (1, true)) /\
  position natural_order (VInt (KU 32) 1) (tree_rows unsorted) 0 d s = Some (Returned s (0, false)).
Proof. intros d s. split; reflexivity. Qed.

(* A comparison that is not irreflexive: the table looks for the key before
   its own row, and the search along the rows passes that row. *)
Example unordered_rows_part : forall d s,
  tree_position (fun _ _ => ret true) (VInt (KU 32) 1) (OTNode OTEmpty (VInt (KU 32) 1, VUnit) OTEmpty) 0 d s =
    Some (Returned s (0, false)) /\
  position (fun _ _ => ret true) (VInt (KU 32) 1) [(VInt (KU 32) 1, VUnit)] 0 d s = Some (Returned s (1, false)).
Proof. intros d s. split; reflexivity. Qed.

(* A key outside the domain of the comparison: comparing it is undefined, and
   so is either search. *)
Example outside_key_undefined : forall d s,
  tree_position natural_order VUnit (OTNode OTEmpty (VInt (KU 32) 1, VUnit) OTEmpty) 0 d s = Some Undefined /\
  position natural_order VUnit [(VInt (KU 32) 1, VUnit)] 0 d s = Some Undefined.
Proof. intros d s. split; reflexivity. Qed.
