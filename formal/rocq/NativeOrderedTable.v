(* Executable tree algorithm for ordered_table.hpp. The row carries its node
   identity and payload together: a rotation cannot duplicate, discard or
   replace either. This is the source-level shape/ownership projection;
   actual C++ allocator and object-representation correspondence is separate. *)
From Stdlib Require Import List Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeContainers NativeMapOrder NativeBoxSource NativeExecution.
Import ListNotations.
Local Open Scope nat_scope.

Inductive ordered_tree (A : Type) :=
| OTEmpty
| OTNode (left : ordered_tree A) (row : A) (right : ordered_tree A).
Arguments OTEmpty {A}.
Arguments OTNode {A} _ _ _.
Fixpoint tree_rows {A} (t : ordered_tree A) : list A :=
  match t with OTEmpty => [] | OTNode l x r => tree_rows l ++ x :: tree_rows r end.
Fixpoint tree_height {A} (t : ordered_tree A) : nat :=
  match t with OTEmpty => 0 | OTNode l _ r => S (Nat.max (tree_height l) (tree_height r)) end.
Definition height_gap {A} (l r : ordered_tree A) (n : nat) :=
  tree_height l <= tree_height r+n /\ tree_height r <= tree_height l+n.
Fixpoint avl_balanced {A} (t : ordered_tree A) : Prop :=
  match t with OTEmpty => True | OTNode l _ r => avl_balanced l /\ avl_balanced r /\ height_gap l r 1 end.

Definition tree_rotate_left {A} (t : ordered_tree A) : ordered_tree A :=
  match t with
  | OTNode l x (OTNode m y r) => OTNode (OTNode l x m) y r
  | _ => t end.
Definition tree_rotate_right {A} (t : ordered_tree A) : ordered_tree A :=
  match t with
  | OTNode (OTNode l x m) y r => OTNode l x (OTNode m y r)
  | _ => t end.
Definition left_taller {A} (t : ordered_tree A) :=
  match t with OTEmpty => false | OTNode l _ r => tree_height r <? tree_height l end.
Definition right_taller {A} (t : ordered_tree A) :=
  match t with OTEmpty => false | OTNode l _ r => tree_height l <? tree_height r end.
Definition tree_rebalance {A} (t : ordered_tree A) : ordered_tree A :=
  match t with
  | OTEmpty => OTEmpty
  | OTNode l x r =>
      if S (tree_height r) <? tree_height l then
        tree_rotate_right (OTNode (if right_taller l then tree_rotate_left l else l) x r)
      else if S (tree_height l) <? tree_height r then
        tree_rotate_left (OTNode l x (if left_taller r then tree_rotate_right r else r))
      else t
  end.
Lemma rotate_left_rows : forall A (t : ordered_tree A), tree_rows (tree_rotate_left t) = tree_rows t.
Proof. intros A [|l x [|m y r]]; cbn [tree_rotate_left tree_rows]; auto. now rewrite <- app_assoc. Qed.
Lemma rotate_right_rows : forall A (t : ordered_tree A), tree_rows (tree_rotate_right t) = tree_rows t.
Proof. intros A [|[|l x m] y r]; cbn [tree_rotate_right tree_rows]; auto. now rewrite <- app_assoc. Qed.
Theorem rebalance_rows : forall A (t : ordered_tree A), tree_rows (tree_rebalance t) = tree_rows t.
Proof.
  intros A [|l x r]; [reflexivity|]. cbn [tree_rebalance].
  destruct (S (tree_height r) <? tree_height l).
  - rewrite rotate_right_rows. destruct (right_taller l); cbn [tree_rows]; [now rewrite rotate_left_rows|reflexivity].
  - destruct (S (tree_height l) <? tree_height r); [|reflexivity].
    rewrite rotate_left_rows. destruct (left_taller r); cbn [tree_rows]; [now rewrite rotate_right_rows|reflexivity].
Qed.
(* Every identity in the tree is carried unchanged by all four rotation
   paths. The actual owners remain the very same nodes, not copied rows. *)
Corollary rebalance_ids : forall A (id : A -> nat) t,
  map id (tree_rows (tree_rebalance t)) = map id (tree_rows t).
Proof. intros. now rewrite rebalance_rows. Qed.
Corollary rebalance_ordered : forall A (R : A -> A -> Prop) t,
  StronglySorted R (tree_rows t) -> StronglySorted R (tree_rows (tree_rebalance t)).
Proof. intros. now rewrite rebalance_rows. Qed.

(* The tree computes height recursively. The native cached height field is
   the same value after refresh, including on both children of a rotation. *)
Lemma rotate_left_height : forall A (l m r : ordered_tree A) x y,
  tree_height (tree_rotate_left (OTNode l x (OTNode m y r))) =
  S (Nat.max (S (Nat.max (tree_height l) (tree_height m))) (tree_height r)).
Proof. reflexivity. Qed.
Lemma rotate_right_height : forall A (l m r : ordered_tree A) x y,
  tree_height (tree_rotate_right (OTNode (OTNode l x m) y r)) =
  S (Nat.max (tree_height l) (S (Nat.max (tree_height m) (tree_height r)))).
Proof. reflexivity. Qed.

(* A structural sortedness split, used to prove binary search against the
   existing ordered-list map, rather than assuming a map result as a leaf. *)
Lemma strong_sorted_append_parts : forall A (R : A -> A -> Prop) xs ys,
  StronglySorted R (xs ++ ys) ->
  StronglySorted R xs /\ StronglySorted R ys /\
  (forall x y, In x xs -> In y ys -> R x y).
Proof.
  intros A R xs. induction xs as [|a xs IH]; intros ys H.
  - simpl in *. split; [constructor|]. split; [exact H|tauto].
  - simpl in H. inversion H as [|? ? Tail All]; subst.
    destruct (IH ys Tail) as [L [M Cross]]. split.
    + constructor; [exact L|]. apply Forall_forall. intros x X.
      rewrite Forall_forall in All. apply All. apply in_or_app. now left.
    + split; [exact M|]. intros x y X Y. simpl in X. destruct X as [<-|X].
      * rewrite Forall_forall in All. apply All. apply in_or_app. now right.
      * eapply Cross; eauto.
Qed.

Section OrderedTree.
Context {K V : Type}.
Variable cmp : K -> K -> comparison.
Hypothesis cmp_eq : forall a b, cmp a b = Eq <-> a = b.
Hypothesis cmp_reverse : forall a b, cmp a b = Gt -> cmp b a = Lt.
Hypothesis cmp_trans : forall a b c, cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
Definition table_tree := ordered_tree (K * V).
Definition table_ordered (t : table_tree) := @key_ordered K cmp V (tree_rows t).
Lemma compare_lt_reverse : forall a b, cmp a b = Lt -> cmp b a = Gt.
Proof.
  intros a b H. destruct (cmp b a) eqn:E; [| |reflexivity].
  - apply cmp_eq in E. subst b. assert (cmp a a = Eq) by (apply cmp_eq; reflexivity). congruence.
  - pose proof (cmp_trans a b a H E) as C. assert (cmp a a = Eq) by (apply cmp_eq; reflexivity). congruence.
Qed.
Lemma table_ordered_parts : forall l k v r,
  table_ordered (OTNode l (k,v) r) ->
  table_ordered l /\ table_ordered r /\
  Forall (fun p => cmp (fst p) k = Lt) (tree_rows l) /\
  Forall (fun p => cmp k (fst p) = Lt) (tree_rows r).
Proof.
  intros l k v r H. unfold table_ordered, key_ordered, key_lt in *.
  cbn [tree_rows] in H. rewrite map_app in H. cbn [map fst] in H.
  destruct (strong_sorted_append_parts _ _ _ _ H) as [L [R Cross]].
  inversion R as [|? ? Tail All]; subst. split; [exact L|]. split; [exact Tail|]. split.
  - apply Forall_forall. intros p I. apply Cross; [apply in_map; exact I|simpl; auto].
  - apply Forall_forall. intros p I. rewrite Forall_forall in All. apply All. apply in_map. exact I.
Qed.

Fixpoint tree_find (key : K) (t : table_tree) : option V :=
  match t with
  | OTEmpty => None
  | OTNode l (k,v) r => match cmp key k with Eq => Some v | Lt => tree_find key l | Gt => tree_find key r end
  end.
Lemma list_find_append : forall k xs ys,
  @ordered_find K cmp V k (xs++ys) =
  match @ordered_find K cmp V k xs with Some v => Some v | None => @ordered_find K cmp V k ys end.
Proof. intros k xs. induction xs as [|[q v] xs IH]; intros ys; cbn [app ordered_find]; auto. destruct (cmp k q); auto. Qed.
Lemma list_find_absent : forall k xs,
  Forall (fun p => cmp k (fst p) <> Eq) xs -> @ordered_find K cmp V k xs = None.
Proof. intros k xs H. induction H as [|[q v] xs H _ IH]; cbn [ordered_find fst] in *; auto. destruct (cmp k q); congruence. Qed.
Lemma left_keys_absent : forall xs k q,
  Forall (fun p => cmp (fst p) q = Lt) xs -> (cmp k q = Eq \/ cmp k q = Gt) ->
  @ordered_find K cmp V k xs = None.
Proof.
  intros xs k q H C. apply list_find_absent. eapply Forall_impl; [|exact H].
  intros [p v] L E. cbn [fst] in *. apply cmp_eq in E. subst p.
  destruct C; congruence.
Qed.
Lemma right_keys_absent : forall xs k q,
  Forall (fun p => cmp q (fst p) = Lt) xs -> (cmp k q = Eq \/ cmp k q = Lt) ->
  @ordered_find K cmp V k xs = None.
Proof.
  intros xs k q H C. apply list_find_absent. eapply Forall_impl; [|exact H].
  intros [p v] R E. cbn [fst] in *. apply cmp_eq in E. subst p.
  destruct C as [C|C]; [apply cmp_eq in C; subst q; assert (cmp k k = Eq) by (apply cmp_eq; reflexivity); congruence|].
  pose proof (cmp_trans k q k C R) as X. assert (cmp k k = Eq) by (apply cmp_eq; reflexivity). congruence.
Qed.
Theorem tree_find_rows : forall k t, table_ordered t -> tree_find k t = @ordered_find K cmp V k (tree_rows t).
Proof.
  intros k t. induction t as [|l IHl [q v] r IHr]; intro O; [reflexivity|].
  destruct (table_ordered_parts l q v r O) as [L [R [Left Right]]].
  cbn [tree_find tree_rows]. rewrite list_find_append. cbn [ordered_find].
  destruct (cmp k q) eqn:C.
  - now rewrite (left_keys_absent _ _ _ Left (or_introl C)).
  - rewrite IHl by exact L. destruct (@ordered_find K cmp V k (tree_rows l)); [reflexivity|].
    now rewrite (right_keys_absent _ _ _ Right (or_intror C)).
  - rewrite (left_keys_absent _ _ _ Left (or_intror C)). now apply IHr.
Qed.

(* The native try_emplace never overwrites an existing value. This differs
   from ordered_put when the key is present. Both the return flag and rows
   are modeled, so a failed recursive insertion cannot be treated as new. *)
Fixpoint list_insert (k : K) (v : V) (xs : list (K*V)) : list (K*V) :=
  match xs with [] => [(k,v)] | (q,u)::rest =>
    match cmp k q with Eq => xs | Lt => (k,v)::xs | Gt => (q,u)::list_insert k v rest end end.
Fixpoint tree_insert (k : K) (v : V) (t : table_tree) : table_tree * bool :=
  match t with
  | OTEmpty => (OTNode OTEmpty (k,v) OTEmpty,true)
  | OTNode l (q,u) r =>
      match cmp k q with
      | Eq => (t,false)
      | Lt => let '(l',added) := tree_insert k v l in
          if added then (tree_rebalance (OTNode l' (q,u) r),true) else (t,false)
      | Gt => let '(r',added) := tree_insert k v r in
          if added then (tree_rebalance (OTNode l (q,u) r'),true) else (t,false)
      end
  end.
Lemma list_insert_before_tail : forall k v xs ys,
  Forall (fun p => cmp k (fst p) = Lt) ys ->
  list_insert k v (xs++ys) = list_insert k v xs ++ ys.
Proof.
  intros k v xs. induction xs as [|[q u] xs IH]; intros ys H; cbn [app list_insert].
  - destruct ys as [|[q u] ys]; [reflexivity|]. inversion H as [|? ? E _]; subst. cbn [fst] in E. cbn [list_insert]. now rewrite E.
  - destruct (cmp k q); cbn [app]; [reflexivity|reflexivity|now rewrite IH].
Qed.
Lemma list_insert_after_prefix : forall k v xs ys,
  Forall (fun p => cmp k (fst p) = Gt) xs ->
  list_insert k v (xs++ys) = xs ++ list_insert k v ys.
Proof.
  intros k v xs ys H. induction H as [|[q u] xs E _ IH]; [reflexivity|].
  cbn [app list_insert fst] in *. now rewrite E, IH.
Qed.
Lemma insert_hit_unchanged : forall k v t,
  snd (tree_insert k v t) = false -> fst (tree_insert k v t) = t.
Proof.
  intros k v [|l [q u] r] E; [discriminate|]. cbn [tree_insert] in *.
  destruct (cmp k q); [reflexivity|destruct (tree_insert k v l) as [l' b]|destruct (tree_insert k v r) as [r' b]];
    try destruct b; cbn [fst snd] in *; congruence.
Qed.
Theorem tree_insert_rows : forall k v t,
  table_ordered t -> tree_rows (fst (tree_insert k v t)) = list_insert k v (tree_rows t).
Proof.
  intros k v t. induction t as [|l IHl [q u] r IHr]; intro O; [reflexivity|].
  destruct (table_ordered_parts l q u r O) as [L [R [Left Right]]].
  cbn [tree_insert]. destruct (cmp k q) eqn:C.
  - apply cmp_eq in C. subst q.
    assert (All : Forall (fun p => cmp k (fst p) = Gt) (tree_rows l)).
    { eapply Forall_impl; [|exact Left]. intros p H. now apply compare_lt_reverse. }
    cbn [fst tree_rows]. rewrite list_insert_after_prefix by exact All.
    cbn [list_insert]. assert (E : cmp k k = Eq) by (apply cmp_eq; reflexivity). now rewrite E.
  - assert (All : Forall (fun p => cmp k (fst p) = Lt) ((q,u)::tree_rows r)).
    { constructor; [exact C|]. eapply Forall_impl; [|exact Right]. intros p H. eapply cmp_trans; eauto. }
    pose proof (IHl L) as I. destruct (tree_insert k v l) as [l' b] eqn:E. try rewrite E in I. cbn [fst] in I.
    destruct b.
    + cbn [fst]. rewrite rebalance_rows. cbn [tree_rows]. rewrite list_insert_before_tail by exact All. now rewrite I.
    + assert (Q : l'=l) by (pose proof (insert_hit_unchanged k v l) as H; rewrite E in H; apply H; reflexivity).
      subst l'. cbn [fst tree_rows]. rewrite list_insert_before_tail by exact All. now rewrite <- I.
  - assert (All : Forall (fun p => cmp k (fst p) = Gt) (tree_rows l)).
    { eapply Forall_impl; [|exact Left]. intros p H. apply compare_lt_reverse. eapply cmp_trans; [exact H|now apply cmp_reverse]. }
    pose proof (IHr R) as I. destruct (tree_insert k v r) as [r' b] eqn:E. try rewrite E in I. cbn [fst] in I.
    destruct b.
    + cbn [fst]. rewrite rebalance_rows. cbn [tree_rows]. rewrite list_insert_after_prefix by exact All. cbn [list_insert]. now rewrite C, I.
    + assert (Q : r'=r) by (pose proof (insert_hit_unchanged k v r) as H; rewrite E in H; apply H; reflexivity).
      subst r'. cbn [fst tree_rows]. rewrite list_insert_after_prefix by exact All. cbn [list_insert]. now rewrite C, <- I.
Qed.
Lemma list_insert_map_exact : forall k v xs,
  @key_ordered K cmp V xs ->
  list_insert k v xs =
    match @ordered_find K cmp V k xs with Some _ => xs | None => @ordered_put K cmp V k v xs end.
Proof.
  intros k v xs. induction xs as [|[q u] xs IH]; intro O; [reflexivity|].
  unfold key_ordered, key_lt in O. cbn [map fst] in O.
  inversion O as [|? ? Tail All]; subst.
  cbn [list_insert ordered_find ordered_put]. destruct (cmp k q) eqn:C.
  - reflexivity.
  - assert (R : Forall (fun p => cmp q (fst p) = Lt) xs).
    { apply Forall_forall. intros p I. rewrite Forall_forall in All. apply All. apply in_map. exact I. }
    now rewrite (right_keys_absent xs k q R (or_intror C)).
  - rewrite (IH Tail). destruct (@ordered_find K cmp V k xs); reflexivity.
Qed.
Theorem tree_insert_map_refines : forall k v t,
  table_ordered t ->
  tree_rows (fst (tree_insert k v t)) =
    match @ordered_find K cmp V k (tree_rows t) with Some _ => tree_rows t
      | None => @ordered_put K cmp V k v (tree_rows t) end.
Proof.
  intros k v t O. rewrite tree_insert_rows by exact O.
  apply list_insert_map_exact. exact O.
Qed.
Theorem tree_insert_ordered : forall k v t,
  table_ordered t -> table_ordered (fst (tree_insert k v t)).
Proof.
  intros k v t O. unfold table_ordered. rewrite tree_insert_map_refines by exact O.
  destruct (@ordered_find K cmp V k (tree_rows t)); [exact O|].
  eapply ordered_put_sorted; eauto.
Qed.

Fixpoint tree_detach_first (t : table_tree) : option ((K*V)*table_tree) :=
  match t with
  | OTEmpty => None
  | OTNode OTEmpty row r => Some (row,r)
  | OTNode l row r => match tree_detach_first l with
       Some (old,rest) => Some (old,tree_rebalance (OTNode rest row r)) | None => None end
  end.
Theorem detach_first_rows : forall t row rest,
  tree_detach_first t = Some (row,rest) -> tree_rows t = row :: tree_rows rest.
Proof.
  induction t as [|l IH x r _]; intros row rest E; [discriminate|].
  destruct l as [|ll a lr].
  - cbn [tree_detach_first] in E. inversion E; reflexivity.
  - change ((match tree_detach_first (OTNode ll a lr) with
      | Some (old,tail) => Some (old,tree_rebalance (OTNode tail x r)) | None => None end) = Some (row,rest)) in E.
    destruct (tree_detach_first (OTNode ll a lr)) as [[old tail]|] eqn:F; [|discriminate].
    (* Keep the recursive call folded, since the nonempty left child is the
       argument of the induction hypothesis. *)
    injection E as E1 E2. subst old rest. change (tree_rows (OTNode (OTNode ll a lr) x r) =
      row :: tree_rows (tree_rebalance (OTNode tail x r))). rewrite rebalance_rows.
    change (tree_rows (OTNode ll a lr) ++ x :: tree_rows r = row :: tree_rows tail ++ x :: tree_rows r).
    now rewrite (IH row tail eq_refl).
Qed.
Fixpoint tree_remove (k : K) (t : table_tree) : table_tree * bool :=
  match t with
  | OTEmpty => (OTEmpty,false)
  | OTNode l (q,u) r => match cmp k q with
      | Lt => let '(l',removed) := tree_remove k l in if removed then (tree_rebalance (OTNode l' (q,u) r),true) else (t,false)
      | Gt => let '(r',removed) := tree_remove k r in if removed then (tree_rebalance (OTNode l (q,u) r'),true) else (t,false)
      | Eq => match l,r with
          | OTEmpty,_ => (tree_rebalance r,true)
          | _,OTEmpty => (tree_rebalance l,true)
          | _,_ => match tree_detach_first r with
            | Some (row,tail) => (tree_rebalance (OTNode l row tail),true)
            | None => (t,false) end
          end
      end
  end.
Lemma tree_detach_nonempty : forall t, t <> OTEmpty -> exists row rest, tree_detach_first t = Some (row,rest).
Proof.
  induction t as [|l IH row r _]; intro N; [contradiction|]. destruct l as [|ll a lr].
  - exists row, r. reflexivity.
  - destruct (IH ltac:(discriminate)) as [old [rest E]].
    change (exists row0 rest0, (match tree_detach_first (OTNode ll a lr) with
      | Some (old0,tail) => Some (old0,tree_rebalance (OTNode tail row r)) | None => None end) = Some (row0,rest0)).
    rewrite E. eauto.
Qed.
Lemma remove_missing_unchanged : forall k t,
  snd (tree_remove k t) = false -> fst (tree_remove k t) = t.
Proof.
  intros k [|l [q u] r] E; [reflexivity|]. cbn [tree_remove] in *.
  destruct (cmp k q).
  - destruct l as [|ll a lr], r as [|rl b rr]; try discriminate.
    change (snd (match tree_detach_first (OTNode rl b rr) with
      | Some (row,tail) => (tree_rebalance (OTNode (OTNode ll a lr) row tail),true)
      | None => (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr),false) end) = false) in E.
    destruct (tree_detach_first (OTNode rl b rr)) as [[row tail]|]; cbn [fst snd] in *; congruence.
  - destruct (tree_remove k l) as [l' b]. destruct b; cbn [fst snd] in *; congruence.
  - destruct (tree_remove k r) as [r' b]. destruct b; cbn [fst snd] in *; congruence.
Qed.
Lemma erase_append : forall k xs ys,
  @ordered_erase K cmp V k (xs++ys) = @ordered_erase K cmp V k xs ++ @ordered_erase K cmp V k ys.
Proof. intros k xs. induction xs as [|[q u] xs IH]; intros ys; cbn [app ordered_erase]; auto. destruct (cmp k q); cbn [app]; now rewrite IH. Qed.
Lemma erase_absent : forall k xs,
  Forall (fun p => cmp k (fst p) <> Eq) xs -> @ordered_erase K cmp V k xs = xs.
Proof. intros k xs H. induction H as [|[q u] xs H _ IH]; cbn [ordered_erase fst] in *; auto. destruct (cmp k q); try congruence. Qed.
Lemma erase_left_absent : forall xs k q,
  Forall (fun p => cmp (fst p) q = Lt) xs -> (cmp k q = Eq \/ cmp k q = Gt) ->
  @ordered_erase K cmp V k xs = xs.
Proof.
  intros xs k q H C. apply erase_absent. eapply Forall_impl; [|exact H].
  intros [p v] L E. cbn [fst] in *. apply cmp_eq in E. subst p. destruct C; congruence.
Qed.
Lemma erase_right_absent : forall xs k q,
  Forall (fun p => cmp q (fst p) = Lt) xs -> (cmp k q = Eq \/ cmp k q = Lt) ->
  @ordered_erase K cmp V k xs = xs.
Proof.
  intros xs k q H C. apply erase_absent. eapply Forall_impl; [|exact H].
  intros [p v] R E. cbn [fst] in *. apply cmp_eq in E. subst p.
  destruct C as [C|C]; [apply cmp_eq in C; subst q; assert (cmp k k = Eq) by (apply cmp_eq; reflexivity); congruence|].
  pose proof (cmp_trans k q k C R) as X. assert (cmp k k = Eq) by (apply cmp_eq; reflexivity). congruence.
Qed.
Theorem tree_remove_rows : forall k t, table_ordered t ->
  tree_rows (fst (tree_remove k t)) = @ordered_erase K cmp V k (tree_rows t).
Proof.
  intros k t. induction t as [|l IHl [q u] r IHr]; intro O; [reflexivity|].
  destruct (table_ordered_parts l q u r O) as [L [R [Left Right]]].
  cbn [tree_remove tree_rows]. rewrite erase_append. cbn [ordered_erase].
  destruct (cmp k q) eqn:C.
  - rewrite (erase_left_absent _ _ _ Left (or_introl C)), (erase_right_absent _ _ _ Right (or_introl C)).
    destruct l as [|ll a lr], r as [|rl b rr]; cbn [fst].
    + reflexivity.
    + rewrite rebalance_rows. reflexivity.
    + rewrite rebalance_rows, app_nil_r. reflexivity.
    + change (tree_rows (fst (match tree_detach_first (OTNode rl b rr) with
        | Some (row,tail) => (tree_rebalance (OTNode (OTNode ll a lr) row tail),true)
        | None => (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr),false) end)) =
        tree_rows (OTNode ll a lr) ++ tree_rows (OTNode rl b rr)).
      destruct (tree_detach_nonempty (OTNode rl b rr) ltac:(discriminate)) as [row [rest E]].
      rewrite E. cbn [fst]. rewrite rebalance_rows.
      now rewrite (detach_first_rows _ _ _ E).
  - rewrite (erase_right_absent _ _ _ Right (or_intror C)).
    pose proof (IHl L) as I. destruct (tree_remove k l) as [l' b] eqn:E. try rewrite E in I. cbn [fst] in I.
    destruct b.
    + cbn [fst]. rewrite rebalance_rows. cbn [tree_rows]. now rewrite I.
    + assert (Q : l'=l) by (pose proof (remove_missing_unchanged k l) as H; rewrite E in H; apply H; reflexivity).
      subst l'. cbn [fst tree_rows]. now rewrite <- I.
  - rewrite (erase_left_absent _ _ _ Left (or_intror C)).
    pose proof (IHr R) as I. destruct (tree_remove k r) as [r' b] eqn:E. try rewrite E in I. cbn [fst] in I.
    destruct b.
    + cbn [fst]. rewrite rebalance_rows. cbn [tree_rows]. now rewrite I.
    + assert (Q : r'=r) by (pose proof (remove_missing_unchanged k r) as H; rewrite E in H; apply H; reflexivity).
      subst r'. cbn [fst tree_rows]. now rewrite <- I.
Qed.
Theorem tree_remove_ordered : forall k t,
  table_ordered t -> table_ordered (fst (tree_remove k t)).
Proof. intros k t O. unfold table_ordered. rewrite tree_remove_rows by exact O. eapply ordered_erase_sorted; eauto. Qed.

(* This convenience projection represents construction failure only, after
   successful comparison. On a hit no allocation is needed. The budgeted
   comparison and exception semantics are in NativeOrderedSearch.
   These actions extend the concrete tree, not the abstract map alone. *)
Definition tree_try_emplace k v (failure : option exception_kind) : computation table_tree bool :=
  fun t => match tree_find k t with
    | Some _ => Returned t false
    | None => match failure with Some ex => Raised t ex
         | None => let '(t',added) := tree_insert k v t in Returned t' added end
    end.
Theorem tree_try_emplace_failure_atomic : forall k v f t t' ex,
  tree_try_emplace k v f t = Raised t' ex -> t'=t.
Proof. intros. unfold tree_try_emplace in H. destruct (tree_find k t); [discriminate|]. destruct f; [now inversion H|]. destruct (tree_insert k v t); discriminate. Qed.
Theorem tree_try_emplace_hit : forall k v f t old,
  tree_find k t = Some old -> tree_try_emplace k v f t = Returned t false.
Proof. intros. unfold tree_try_emplace. now rewrite H. Qed.
Theorem tree_try_emplace_refines : forall k v f t t' added,
  table_ordered t -> tree_try_emplace k v f t = Returned t' added ->
  table_ordered t' /\ tree_rows t' =
    match @ordered_find K cmp V k (tree_rows t) with Some _ => tree_rows t
      | None => @ordered_put K cmp V k v (tree_rows t) end.
Proof.
  intros k v f t t' added O E. unfold tree_try_emplace in E.
  rewrite tree_find_rows in E by exact O. destruct (@ordered_find K cmp V k (tree_rows t)) eqn:F.
  - inversion E; subst. auto.
  - destruct f; [discriminate|]. destruct (tree_insert k v t) as [u b] eqn:I. inversion E; subst.
    pose proof (tree_insert_ordered k v t O) as W. rewrite I in W. cbn [fst] in W.
    pose proof (tree_insert_map_refines k v t O) as R. rewrite I,F in R. cbn [fst] in R. auto.
Qed.
(* operator[] followed by assignment to a scalar is a write, not a
   try_emplace. The equal case changes only the mapped payload. *)
Fixpoint tree_write (k : K) (v : V) (t : table_tree) : table_tree :=
  match t with
  | OTEmpty => OTNode OTEmpty (k,v) OTEmpty
  | OTNode l (q,u) r => match cmp k q with
    | Eq => OTNode l (q,v) r
    | Lt => tree_rebalance (OTNode (tree_write k v l) (q,u) r)
    | Gt => tree_rebalance (OTNode l (q,u) (tree_write k v r)) end
  end.
Lemma list_put_before_tail : forall k v xs ys,
  Forall (fun p => cmp k (fst p) = Lt) ys ->
  @ordered_put K cmp V k v (xs++ys) = @ordered_put K cmp V k v xs ++ ys.
Proof.
  intros k v xs. induction xs as [|[q u] xs IH]; intros ys H; cbn [app ordered_put].
  - destruct ys as [|[q u] ys]; [reflexivity|]. inversion H as [|? ? E _]; subst.
    cbn [fst] in E. cbn [ordered_put]. now rewrite E.
  - destruct (cmp k q); cbn [app]; [reflexivity|reflexivity|now rewrite IH].
Qed.
Lemma list_put_after_prefix : forall k v xs ys,
  Forall (fun p => cmp k (fst p) = Gt) xs ->
  @ordered_put K cmp V k v (xs++ys) = xs ++ @ordered_put K cmp V k v ys.
Proof.
  intros k v xs ys H. induction H as [|[q u] xs E _ IH]; [reflexivity|].
  cbn [app ordered_put fst] in *. now rewrite E, IH.
Qed.
Theorem tree_write_rows : forall k v t,
  table_ordered t -> tree_rows (tree_write k v t) = @ordered_put K cmp V k v (tree_rows t).
Proof.
  intros k v t. induction t as [|l IHl [q u] r IHr]; intro O; [reflexivity|].
  destruct (table_ordered_parts l q u r O) as [L [R [Left Right]]].
  cbn [tree_write]. destruct (cmp k q) eqn:C.
  - apply cmp_eq in C. subst q.
    assert (All : Forall (fun p => cmp k (fst p) = Gt) (tree_rows l)).
    { eapply Forall_impl; [|exact Left]. intros p H. now apply compare_lt_reverse. }
    cbn [tree_rows]. rewrite list_put_after_prefix by exact All.
    cbn [ordered_put]. assert (E : cmp k k = Eq) by (apply cmp_eq; reflexivity). now rewrite E.
  - assert (All : Forall (fun p => cmp k (fst p) = Lt) ((q,u)::tree_rows r)).
    { constructor; [exact C|]. eapply Forall_impl; [|exact Right]. intros p H. eapply cmp_trans; eauto. }
    rewrite rebalance_rows. cbn [tree_rows]. rewrite list_put_before_tail by exact All. now rewrite IHl.
  - assert (All : Forall (fun p => cmp k (fst p) = Gt) (tree_rows l)).
    { eapply Forall_impl; [|exact Left]. intros p H. apply compare_lt_reverse. eapply cmp_trans; [exact H|now apply cmp_reverse]. }
    rewrite rebalance_rows. cbn [tree_rows]. rewrite list_put_after_prefix by exact All.
    cbn [ordered_put]. now rewrite C, IHr.
Qed.
Theorem tree_write_ordered : forall k v t,
  table_ordered t -> table_ordered (tree_write k v t).
Proof. intros k v t O. unfold table_ordered. rewrite tree_write_rows by exact O. eapply ordered_put_sorted; eauto. Qed.

(* Finite sequences preserve the invariant without an assumed library-map
   result. Lookup and duplicate insertion have no observable write. *)
Inductive tree_action := TreeFind (k : K) | TreeEmplace (k : K) (v : V)
  | TreeWrite (k : K) (v : V) | TreeErase (k : K).
Definition tree_action_run (a : tree_action) (t : table_tree) : table_tree :=
  match a with TreeFind _ => t | TreeEmplace k v => fst (tree_insert k v t)
  | TreeWrite k v => tree_write k v t | TreeErase k => fst (tree_remove k t) end.
Definition list_action_run (a : tree_action) (xs : list (K*V)) : list (K*V) :=
  match a with TreeFind _ => xs | TreeEmplace k v => list_insert k v xs
  | TreeWrite k v => @ordered_put K cmp V k v xs | TreeErase k => @ordered_erase K cmp V k xs end.
Theorem tree_action_refines : forall a t, table_ordered t ->
  table_ordered (tree_action_run a t) /\ tree_rows (tree_action_run a t) = list_action_run a (tree_rows t).
Proof.
  intros [k|k v|k v|k] t O; cbn [tree_action_run list_action_run]; split;
    eauto using tree_insert_ordered, tree_insert_rows, tree_write_ordered, tree_write_rows, tree_remove_ordered, tree_remove_rows.
Qed.
Theorem tree_trace_refines : forall actions t, table_ordered t ->
  table_ordered (fold_left (fun t a => tree_action_run a t) actions t) /\
  tree_rows (fold_left (fun t a => tree_action_run a t) actions t) =
  fold_left (fun xs a => list_action_run a xs) actions (tree_rows t).
Proof.
  induction actions as [|a rest IH]; intros t O; cbn [fold_left]; [auto|].
  destruct (tree_action_refines a t O) as [W E].
  destruct (IH (tree_action_run a t) W) as [F G]. split; [exact F|now rewrite G,E].
Qed.
End OrderedTree.

(* In-order traversal via a parent-path stack. The stack contains exactly the
   not-yet-visited ancestors; no earlier node may be visited twice. *)
Fixpoint tree_iteration {A} (t : ordered_tree A) (tail : list A) : list A :=
  match t with OTEmpty => tail | OTNode l x r => tree_iteration l (x::tree_iteration r tail) end.
Theorem tree_iteration_exact : forall A (t : ordered_tree A) tail,
  tree_iteration t tail = tree_rows t ++ tail.
Proof. intros A t. induction t as [|l IHl x r IHr]; intros tail; [reflexivity|]. cbn [tree_iteration tree_rows]. rewrite IHl, IHr. now rewrite <- app_assoc. Qed.

(* Concrete numeric key instantiation used by coefficients and ranges. *)
Corollary uint_tree_lookup : forall V (t : ordered_tree (nat*V)) k,
  @table_ordered nat V Nat.compare t ->
  @tree_find nat V Nat.compare k t = @ordered_find nat Nat.compare V k (tree_rows t).
Proof. intros. eapply tree_find_rows; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.
Corollary uint_tree_insert : forall V (t : ordered_tree (nat*V)) k v,
  @table_ordered nat V Nat.compare t ->
  @table_ordered nat V Nat.compare (fst (@tree_insert nat V Nat.compare k v t)).
Proof. intros. eapply tree_insert_ordered; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.
Corollary uint_tree_remove : forall V (t : ordered_tree (nat*V)) k,
  @table_ordered nat V Nat.compare t ->
  @table_ordered nat V Nat.compare (fst (@tree_remove nat V Nat.compare k t)).
Proof. intros. eapply tree_remove_ordered; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.

(* Height arithmetic for the actual four rotation paths. The two child
   subtrees are balanced and the maximum temporary difference is two, as
   after a single insertion or erasure in one of them. *)
Ltac split_avl_hypotheses :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac avl_height_arithmetic :=
  cbn [avl_balanced height_gap tree_height] in *;
  try unfold height_gap in *; split_avl_hypotheses; cbn [tree_height] in *;
  repeat split; try assumption;
  repeat match goal with
  | H : context [Nat.max ?a ?b] |- _ =>
      let C := fresh "Max" in destruct (le_ge_dec a b) as [C|C];
      [rewrite (Nat.max_r _ _ C) in *|rewrite (Nat.max_l _ _ C) in *]
  | |- context [Nat.max ?a ?b] =>
      let C := fresh "Max" in destruct (le_ge_dec a b) as [C|C];
      [rewrite (Nat.max_r _ _ C) in *|rewrite (Nat.max_l _ _ C) in *]
  end; try lia.
Theorem rebalance_local_avl : forall A (l r : ordered_tree A) x,
  avl_balanced l -> avl_balanced r -> height_gap l r 2 ->
  avl_balanced (tree_rebalance (OTNode l x r)) /\
  Nat.max (tree_height l) (tree_height r) <= tree_height (tree_rebalance (OTNode l x r)) /\
  tree_height (tree_rebalance (OTNode l x r)) <= S (Nat.max (tree_height l) (tree_height r)).
Proof.
  intros A l r x L R Gap. unfold tree_rebalance.
  destruct (S (tree_height r) <? tree_height l) eqn:HeavyL.
  - apply Nat.ltb_lt in HeavyL. destruct l as [|a y b]; [simpl in HeavyL; lia|].
    cbn [right_taller]. destruct (tree_height a <? tree_height b) eqn:Inner.
    + apply Nat.ltb_lt in Inner. destruct b as [|bl z br]; [simpl in Inner; lia|].
      cbn [tree_rotate_left tree_rotate_right]. avl_height_arithmetic.
    + apply Nat.ltb_ge in Inner. cbn [tree_rotate_right]. avl_height_arithmetic.
  - apply Nat.ltb_ge in HeavyL. destruct (S (tree_height l) <? tree_height r) eqn:HeavyR.
    + apply Nat.ltb_lt in HeavyR. destruct r as [|a y b]; [simpl in HeavyR; lia|].
      cbn [left_taller]. destruct (tree_height b <? tree_height a) eqn:Inner.
      * apply Nat.ltb_lt in Inner. destruct a as [|al z ar]; [simpl in Inner; lia|].
        cbn [tree_rotate_right tree_rotate_left]. avl_height_arithmetic.
      * apply Nat.ltb_ge in Inner. cbn [tree_rotate_left]. avl_height_arithmetic.
    + apply Nat.ltb_ge in HeavyR. avl_height_arithmetic.
Qed.
Theorem balanced_node_not_rotated : forall A (l r : ordered_tree A) x,
  height_gap l r 1 -> tree_rebalance (OTNode l x r) = OTNode l x r.
Proof.
  intros A l r x [L R]. cbn [tree_rebalance].
  rewrite (proj2 (Nat.ltb_ge (S (tree_height r)) (tree_height l)) ltac:(lia)),
          (proj2 (Nat.ltb_ge (S (tree_height l)) (tree_height r)) ltac:(lia)). reflexivity.
Qed.
