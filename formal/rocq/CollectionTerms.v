(* RFC 0068, COLLTERM-001 to COLLTERM-012. The denotations of the
   collection terms of a typed Law certificate and the computation rules
   the reader applies to them. A sequence term is a list of segments, each
   a length and a read function defined below that length; a set term is
   the predicate of its membership; a map term is a domain predicate with
   its decision procedure and a value function defined on the domain.
   Stdlib only: no axiom, no extensionality, no classical logic, no choice
   and no inhabitant of any carrier is assumed. *)
From Stdlib Require Import List Arith Lia PeanoNat Peano_dec.
Import ListNotations.

Section Reads.
  Context {A : Type}.

  (* COLLTERM-002. The read of a sequence at an index below its length,
     the `at(s, i, w)` of a certificate with `w : i < size(s)`. *)
  Fixpoint read (x : list A) : forall i, i < length x -> A :=
    match x return forall i, i < length x -> A with
    | [] => fun i h => False_rect A (Nat.nlt_0_r i h)
    | a :: r => fun i =>
        match i return i < S (length r) -> A with
        | 0 => fun _ => a
        | S k => fun h => read r k (proj2 (Nat.succ_lt_mono k (length r)) h)
        end
    end.

  Theorem read_nth : forall x i (h : i < length x) d, read x i h = nth i x d.
  Proof.
    induction x as [|a r IH]; intros i h d.
    - exfalso. exact (Nat.nlt_0_r i h).
    - destruct i as [|k]; cbn; [reflexivity | apply IH].
  Qed.

  (* A read does not depend on the proof of its bound. *)
  Theorem read_irrelevant : forall x i (h h' : i < length x), read x i h = read x i h'.
  Proof.
    intros x i h h'. transitivity (nth i x (read x i h)); [apply read_nth |].
    symmetry. apply read_nth.
  Qed.

  Theorem read_transport : forall x y i (hx : i < length x) (hy : i < length y),
      x = y -> read x i hx = read y i hy.
  Proof. intros x y i hx hy E. subst y. apply read_irrelevant. Qed.

  Theorem list_read_ext : forall x y, length x = length y ->
      (forall i (hx : i < length x) (hy : i < length y), read x i hx = read y i hy) -> x = y.
  Proof.
    intros [|a r] y L E.
    - destruct y; [reflexivity | discriminate].
    - apply (nth_ext _ _ a a L). intros i h.
      assert (h' : i < length y) by (rewrite <- L; exact h).
      rewrite <- (read_nth _ i h a), <- (read_nth y i h' a). apply E.
  Qed.

  (* COLLTERM-009. Equality of sequences is equal length and equal reads,
     in both directions. *)
  Theorem sequence_equal : forall x y, x = y <-> length x = length y /\
      forall i (hx : i < length x) (hy : i < length y), read x i hx = read y i hy.
  Proof.
    split.
    - intros ->. split; [reflexivity | apply read_irrelevant].
    - intros [L E]. exact (list_read_ext x y L E).
  Qed.

  (* COLLTERM-001. The list of the values of a read function defined below
     a length. *)
  Fixpoint tab (n : nat) : (forall j, j < n -> A) -> list A :=
    match n return (forall j, j < n -> A) -> list A with
    | 0 => fun _ => []
    | S m => fun f => tab m (fun j h => f j (Nat.lt_lt_succ_r j m h)) ++ [f m (Nat.lt_succ_diag_r m)]
    end.

  Theorem tab_length : forall n f, length (tab n f) = n.
  Proof.
    induction n as [|m IH]; intros f; [reflexivity |]. cbn [tab].
    rewrite length_app, IH. cbn. lia.
  Qed.

  Theorem tab_nth : forall n f j (h : j < n) d, nth j (tab n f) d = f j h.
  Proof.
    induction n as [|m IH]; intros f j h d; [lia |]. cbn [tab].
    destruct (Nat.lt_ge_cases j m) as [L|G].
    - rewrite app_nth1 by (rewrite tab_length; exact L).
      rewrite (IH _ j L d). cbv beta. f_equal. apply le_unique.
    - assert (j = m) as -> by lia.
      rewrite app_nth2 by (rewrite tab_length; lia).
      rewrite tab_length, Nat.sub_diag. cbn. f_equal. apply le_unique.
  Qed.

  Theorem tab_read : forall n f j (h : j < length (tab n f)) (h' : j < n), read (tab n f) j h = f j h'.
  Proof. intros n f j h h'. rewrite (read_nth _ j h (f j h')). apply tab_nth. Qed.

  (* Pointwise equal read functions give one list, by induction on the
     length: no functional extensionality. *)
  Theorem tab_ext : forall n f g, (forall j h, f j h = g j h) -> tab n f = tab n g.
  Proof.
    induction n as [|m IH]; intros f g E; [reflexivity |]. cbn [tab].
    rewrite (IH (fun j h => f j (Nat.lt_lt_succ_r j m h)) (fun j h => g j (Nat.lt_lt_succ_r j m h)))
      by (intros; apply E).
    rewrite E. reflexivity.
  Qed.

  (* COLLTERM-001. A segment: a length and a read function below it. *)
  Definition segment : Type := { n : nat & forall j, j < n -> A }.
  Definition segment_list (s : segment) : list A := tab (projT1 s) (projT2 s).

  Fixpoint seq_of (ss : list segment) : list A :=
    match ss with
    | [] => []
    | s :: r => segment_list s ++ seq_of r
    end.

  (* The size the reader computes: the right-nested sum of the segment
     lengths, `0` for no segment and the length itself for one. *)
  Fixpoint total (ss : list segment) : nat :=
    match ss with
    | [] => 0
    | [s] => projT1 s
    | s :: r => projT1 s + total r
    end.

  (* COLLTERM-004. *)
  Theorem seq_of_length : forall ss, length (seq_of ss) = total ss.
  Proof.
    induction ss as [|s r IH]; [reflexivity |]. cbn [seq_of].
    rewrite length_app, IH. unfold segment_list. rewrite tab_length.
    destruct r as [|s' r']; cbn; lia.
  Qed.

  Theorem seq_of_app : forall a b, seq_of (a ++ b) = seq_of a ++ seq_of b.
  Proof.
    induction a as [|s r IH]; intros b; [reflexivity |]. cbn [seq_of app].
    rewrite IH, app_assoc. reflexivity.
  Qed.

  (* COLLTERM-005. A read of one segment is its read function. *)
  Theorem read_first : forall s r i (h : i < length (seq_of (s :: r))) (h1 : i < projT1 s),
      read (seq_of (s :: r)) i h = projT2 s i h1.
  Proof.
    intros s r i h h1. rewrite (read_nth _ i h (projT2 s i h1)). cbn [seq_of]. unfold segment_list.
    rewrite app_nth1 by (rewrite tab_length; exact h1). apply tab_nth.
  Qed.

  Theorem read_single : forall s i (h : i < length (seq_of [s])) (h1 : i < projT1 s),
      read (seq_of [s]) i h = projT2 s i h1.
  Proof. intros. apply read_first. Qed.

  Theorem read_rest : forall s r i (h : i < length (seq_of (s :: r))) (h2 : i - projT1 s < length (seq_of r)),
      ~ i < projT1 s -> read (seq_of (s :: r)) i h = read (seq_of r) (i - projT1 s) h2.
  Proof.
    intros s r i h h2 N. rewrite (read_nth _ i h (read (seq_of r) (i - projT1 s) h2)).
    cbn [seq_of]. unfold segment_list.
    rewrite app_nth2 by (rewrite tab_length; lia). rewrite tab_length.
    symmetry. apply read_nth.
  Qed.

  (* COLLTERM-006. A proposition about a read of several segments holds
     exactly when it holds in each case of the index: below the first
     length the read is the first read function, beyond it the read of the
     rest at the index less that length. Each case carries its bound. *)
  Theorem read_cases : forall (Q : A -> Prop) s r i (h : i < length (seq_of (s :: r))),
      Q (read (seq_of (s :: r)) i h) <->
      (forall h1 : i < projT1 s, Q (projT2 s i h1)) /\
      (forall (n : ~ i < projT1 s) (h2 : i - projT1 s < length (seq_of r)),
          Q (read (seq_of r) (i - projT1 s) h2)).
  Proof.
    intros Q s r i h. split.
    - intros q. split.
      + intros h1. rewrite <- (read_first s r i h h1). exact q.
      + intros n h2. rewrite <- (read_rest s r i h h2 n). exact q.
    - intros [F G]. destruct (lt_dec i (projT1 s)) as [L|L].
      + rewrite (read_first s r i h L). apply F.
      + assert (h2 : i - projT1 s < length (seq_of r)).
        { pose proof h as H. cbn [seq_of] in H. rewrite length_app in H.
          unfold segment_list in H. rewrite tab_length in H. lia. }
        rewrite (read_rest s r i h h2 L). exact (G L h2).
  Qed.

  (* COLLTERM-007. A segment of length 0 contributes nothing. *)
  Theorem seq_of_empty_segment : forall f r, seq_of (existT _ 0 f :: r) = seq_of r.
  Proof. reflexivity. Qed.

  Theorem seq_of_replace : forall pre s mid post,
      segment_list s = seq_of mid -> seq_of (pre ++ s :: post) = seq_of (pre ++ mid ++ post).
  Proof.
    intros pre s mid post E. rewrite !seq_of_app. cbn [seq_of]. rewrite E. reflexivity.
  Qed.

  (* The view of a sequence: its length and its own read. *)
  Definition view (x : list A) : segment := existT _ (length x) (read x).
End Reads.

Arguments segment A : clear implicits.

Section Composition.
  Context {A B : Type}.

  Theorem read_map : forall (g : A -> B) x i (h : i < length (map g x)) (h' : i < length x),
      read (map g x) i h = g (read x i h').
  Proof.
    intros g x i h h'. rewrite (read_nth _ i h (g (read x i h'))), map_nth.
    f_equal. symmetry. apply read_nth.
  Qed.

  (* A read function that applies `g` to each read of `x` lists `map g x`. *)
  Theorem view_map : forall (g : A -> B) x, tab (length x) (fun j h => g (read x j h)) = map g x.
  Proof.
    intros g x. apply list_read_ext.
    - rewrite tab_length, length_map. reflexivity.
    - intros i hx hy. assert (h : i < length x) by (rewrite length_map in hy; exact hy).
      rewrite (tab_read _ _ i hx h), (read_map g x i hy h). reflexivity.
  Qed.

  Theorem map_tab : forall (g : A -> B) n f, map g (tab n f) = tab n (fun j h => g (f j h)).
  Proof.
    intros g. induction n as [|m IH]; intros f; [reflexivity |]. cbn [tab].
    rewrite map_app, IH. reflexivity.
  Qed.

  Definition compose_segment (g : A -> B) (s : segment A) : segment B :=
    existT _ (projT1 s) (fun j h => g (projT2 s j h)).

  Theorem map_seq_of : forall (g : A -> B) ss, map g (seq_of ss) = seq_of (map (compose_segment g) ss).
  Proof.
    intros g. induction ss as [|s r IH]; [reflexivity |]. cbn [seq_of map].
    rewrite map_app, IH. unfold segment_list, compose_segment. cbn [projT1 projT2].
    rewrite map_tab. reflexivity.
  Qed.

  (* COLLTERM-007. A segment whose read function reads a segmented sequence
     only at its own index, below exactly that sequence's length, is the
     segments of that sequence with the function composed. *)
  Theorem segment_split : forall (ss : list (segment A)) (g : A -> B) n (f : forall j, j < n -> B),
      n = length (seq_of ss) ->
      (forall j (h : j < n) (h' : j < length (seq_of ss)), f j h = g (read (seq_of ss) j h')) ->
      segment_list (existT _ n f) = seq_of (map (compose_segment g) ss).
  Proof.
    intros ss g n f E F. subst n. unfold segment_list. cbn [projT1 projT2].
    rewrite <- map_seq_of, <- view_map. apply tab_ext. intros j h. apply F.
  Qed.
End Composition.

(* COLLTERM-007. A single view segment is the sequence it views. *)
Theorem view_eta : forall {A} (x : list A), segment_list (view x) = x.
Proof.
  intros A x. unfold segment_list, view. cbn [projT1 projT2].
  transitivity (map (fun v => v) x); [exact (view_map (fun v => v) x) | apply map_id].
Qed.

Theorem view_single : forall {A} (x : list A) (f : forall j, j < length x -> A),
    (forall j h, f j h = read x j h) -> seq_of [existT _ (length x) f] = x.
Proof.
  intros A x f F. cbn [seq_of]. rewrite app_nil_r. unfold segment_list. cbn [projT1 projT2].
  rewrite (tab_ext _ f (read x) F). exact (view_eta x).
Qed.

(* COLLTERM-003. The terms the encoder writes for `concat` and `transform`
   denote the list operations. *)
Theorem concat_term : forall {A} (x y : list A), seq_of [view x; view y] = x ++ y.
Proof.
  intros A x y. cbn [seq_of]. rewrite !view_eta, app_nil_r. reflexivity.
Qed.

Theorem transform_term : forall {A B} (g : A -> B) (x : list A),
    seq_of [existT _ (length x) (fun j h => g (read x j h))] = map g x.
Proof.
  intros A B g x. cbn [seq_of]. rewrite app_nil_r. unfold segment_list. cbn [projT1 projT2].
  apply view_map.
Qed.

(* The free-monoid laws of the term: concatenation of views reassociates
   and the empty term is a unit, as equalities of denotations. *)
Theorem concat_term_associative : forall {A} (x y z : list A),
    seq_of [view (seq_of [view x; view y]); view z] = seq_of [view x; view (seq_of [view y; view z])].
Proof.
  intros A x y z. rewrite !concat_term, app_assoc. reflexivity.
Qed.

Theorem concat_term_unit : forall {A} (x : list A),
    seq_of [view (seq_of []); view x] = x /\ seq_of [view x; view (seq_of [])] = x.
Proof.
  intros A x. rewrite !concat_term. cbn. rewrite app_nil_r. split; reflexivity.
Qed.

Section Sets.
  Context {K : Type}.

  (* COLLTERM-008. A set term denotes its membership predicate. *)
  Definition set_of (P : K -> Prop) : K -> Prop := P.

  Theorem set_of_member : forall P k, set_of P k <-> P k.
  Proof. intros. reflexivity. Qed.

  Theorem set_of_equal : forall P Q,
      (forall k, set_of P k <-> set_of Q k) <-> (forall k, P k <-> Q k).
  Proof. intros. reflexivity. Qed.

  (* SCHEMA-014. A finite set is covered by a list. *)
  Definition covered (P : K -> Prop) := exists l : list K, forall k, P k -> In k l.

  (* CXXTYPE-015, SCHEMA-014. A finite domain supplies exactly the
     bounded reads requested by a sequence witness. The key itself is
     available below the membership guard, even for an empty carrier. *)
  Theorem covered_reads : forall P, covered P <->
      exists l : list K, forall k, P k -> exists i (h : i < length l), read l i h = k.
  Proof.
    intros P. split.
    - intros [l C]. exists l. intros k H.
      destruct (In_nth l k k (C k H)) as [i [h E]].
      exists i, h. rewrite (read_nth l i h k). exact E.
    - intros [l C]. exists l. intros k H.
      destruct (C k H) as [i [h E]].
      rewrite (read_nth l i h k) in E. rewrite <- E. apply nth_In. exact h.
  Qed.

  (* The three local slots in order are the sequence, key and index.
     The collection comes from the outer context. Keep the two index and
     sequence occurrences separate until the check has linked them. *)
  Definition listing_check slots subject member bound size sequence index result :=
    ((subject <? slots) && (member =? S slots) && (bound =? S (S slots)) &&
     (size =? slots) && (sequence =? slots) && (index =? S (S slots)) && (result =? S slots))%bool.

  Definition local_value {A : Type} (fallback : nat -> A -> A) name slot (value : A) :=
    if slot =? name then value else fallback slot value.

  Theorem listing_check_sound : forall slots subject member bound size sequence index result,
    listing_check slots subject member bound size sequence index result = true ->
    forall (domains : nat -> K -> Prop), (forall s, s < slots -> covered (domains s)) ->
    forall keys lists indices,
    exists l : list K, forall k, domains subject (local_value keys (S slots) member k) ->
      exists i, local_value indices (S (S slots)) bound i < length (local_value lists slots size l) /\
      exists h, read (local_value lists slots sequence l) (local_value indices (S (S slots)) index i) h =
                local_value keys (S slots) result k.
  Proof.
    intros slots subject member bound size sequence index result H domains C keys lists indices.
    unfold listing_check in H. repeat rewrite Bool.andb_true_iff in H.
    repeat rewrite Nat.eqb_eq in H. rewrite Nat.ltb_lt in H.
    destruct H as [[[[[[B ->] ->] ->] ->] ->] ->].
    unfold local_value. repeat rewrite Nat.eqb_refl.
    destruct (proj1 (covered_reads _) (C subject B)) as [l E].
    exists l. intros k M. destruct (E k M) as [i [h R]].
    exists i. split. exact h. exists h. exact R.
  Qed.

  (* COLLTERM-008. The predicates the reader accepts as bounded. *)
  Inductive bounded : (K -> Prop) -> Prop :=
  | bounded_member : forall S, covered S -> bounded S
  | bounded_eq : forall t, bounded (fun k => k = t)
  | bounded_eq_left : forall t, bounded (fun k => t = k)
  | bounded_bottom : bounded (fun _ => False)
  | bounded_and_left : forall P Q, bounded P -> bounded (fun k => P k /\ Q k)
  | bounded_and_right : forall P Q, bounded Q -> bounded (fun k => P k /\ Q k)
  | bounded_or : forall P Q, bounded P -> bounded Q -> bounded (fun k => P k \/ Q k).

  Theorem bounded_covered : forall P, bounded P -> covered P.
  Proof.
    intros P B. induction B as [S C|t|t| |P Q _ [l C]|P Q _ [l C]|P Q _ [l C] _ [l' C']].
    - exact C.
    - exists [t]. intros k ->. left. reflexivity.
    - exists [t]. intros k <-. left. reflexivity.
    - exists []. intros k [].
    - exists l. intros k [p _]. exact (C k p).
    - exists l. intros k [_ q]. exact (C k q).
    - exists (l ++ l'). intros k [p|q]; apply in_or_app; [left; exact (C k p) | right; exact (C' k q)].
  Qed.

  (* COLLTERM-002, COLLTERM-003. The reader distinguishes membership
     in a fixed collection and equality with a fixed key from arbitrary
     tests on the binder. An arbitrary test can restrict a finite side
     of a conjunction but cannot supply a missing bound in a union. *)
  Inductive domain_form :=
  | DomainEmpty
  | DomainMember
  | DomainEqual
  | DomainOther
  | DomainAnd (a b : domain_form)
  | DomainOr (a b : domain_form).

  Fixpoint domain_check (d : domain_form) : bool :=
    match d with
    | DomainEmpty | DomainMember | DomainEqual => true
    | DomainOther => false
    | DomainAnd a b => domain_check a || domain_check b
    | DomainOr a b => domain_check a && domain_check b
    end.

  Inductive domain_denotes : domain_form -> (K -> Prop) -> Prop :=
  | dom_empty : domain_denotes DomainEmpty (fun _ => False)
  | dom_member : forall S, covered S -> domain_denotes DomainMember S
  | dom_eq : forall t, domain_denotes DomainEqual (fun k => k = t)
  | dom_eq_left : forall t, domain_denotes DomainEqual (fun k => t = k)
  | dom_other : forall P, domain_denotes DomainOther P
  | dom_and : forall a b P Q, domain_denotes a P -> domain_denotes b Q ->
      domain_denotes (DomainAnd a b) (fun k => P k /\ Q k)
  | dom_or : forall a b P Q, domain_denotes a P -> domain_denotes b Q ->
      domain_denotes (DomainOr a b) (fun k => P k \/ Q k).

  Theorem domain_check_sound : forall d P,
      domain_denotes d P -> domain_check d = true -> covered P.
  Proof.
    intros d P D E. apply bounded_covered. revert E.
    induction D as [|S C|t|t|P|a b P Q Da IHa Db IHb|a b P Q Da IHa Db IHb];
      simpl; intros E.
    - apply bounded_bottom.
    - now apply bounded_member.
    - apply bounded_eq.
    - apply bounded_eq_left.
    - discriminate.
    - apply Bool.orb_true_iff in E. destruct E as [L|R].
      + apply bounded_and_left. now apply IHa.
      + apply bounded_and_right. now apply IHb.
    - apply Bool.andb_true_iff in E. destruct E as [L R].
      apply bounded_or; [now apply IHa|now apply IHb].
  Qed.

  (* A bounded set with decidable membership is exactly a finite list. *)
  Theorem bounded_listing : forall P, bounded P -> (forall k, {P k} + {~ P k}) ->
      exists l : list K, forall k, P k <-> In k l.
  Proof.
    intros P B dec. destruct (bounded_covered P B) as [l C].
    exists (filter (fun k => if dec k then true else false) l). intros k. rewrite filter_In. split.
    - intros p. split; [exact (C k p) |]. destruct (dec k); [reflexivity | contradiction].
    - intros [_ T]. destruct (dec k); [assumption | discriminate].
  Qed.
End Sets.

Section Maps.
  Context {K V : Type}.

  (* COLLTERM-002. The read of a map at a key of its domain. *)
  Definition lookup (m : K -> option V) (k : K) : m k <> None -> V :=
    match m k as o return o <> None -> V with
    | Some v => fun _ => v
    | None => fun h => False_rect V (h eq_refl)
    end.

  Theorem lookup_some : forall m k v (h : m k <> None), m k = Some v -> lookup m k h = v.
  Proof.
    intros m k v h E. unfold lookup. revert h. rewrite E. intros _. reflexivity.
  Qed.

  Theorem lookup_irrelevant : forall m k (h h' : m k <> None), lookup m k h = lookup m k h'.
  Proof.
    intros m k. unfold lookup. destruct (m k) as [v|]; intros h h'.
    - reflexivity.
    - exfalso. apply h. reflexivity.
  Qed.

  (* COLLTERM-010. A map term: a domain with its decision and a value
     function on the domain. The decision is the hypothesis of every choice
     guard, `forall k, {D k} + {~ D k}`; nothing else is assumed. *)
  Definition map_of (D : K -> Prop) (dec : forall k, {D k} + {~ D k}) (F : forall k, D k -> V) : K -> option V :=
    fun k => match dec k with
             | left h => Some (F k h)
             | right _ => None
             end.

  Theorem map_of_member : forall D dec F k, map_of D dec F k <> None <-> D k.
  Proof.
    intros D dec F k. unfold map_of. destruct (dec k) as [h|n]; split; intros H.
    - exact h.
    - discriminate.
    - exfalso. apply H. reflexivity.
    - contradiction.
  Qed.

  (* COLLTERM-011. The value at a key of the domain. The value function
     reads only through irrelevant witnesses (read_irrelevant,
     lookup_irrelevant), so it does not depend on the proof. *)
  Theorem map_of_some : forall D dec F k (h : D k),
      (forall h1 h2 : D k, F k h1 = F k h2) -> map_of D dec F k = Some (F k h).
  Proof.
    intros D dec F k h I. unfold map_of. destruct (dec k) as [h'|n].
    - f_equal. apply I.
    - contradiction.
  Qed.

  Theorem map_of_read : forall D dec F k (h : D k) (w : map_of D dec F k <> None),
      (forall h1 h2 : D k, F k h1 = F k h2) -> lookup (map_of D dec F) k w = F k h.
  Proof.
    intros D dec F k h w I. apply lookup_some. apply map_of_some. exact I.
  Qed.

  Theorem map_of_finite : forall D dec F, bounded D -> covered (fun k => map_of D dec F k <> None).
  Proof.
    intros D dec F B. destruct (bounded_covered D B) as [l C].
    exists l. intros k M. apply C. exact (proj1 (map_of_member D dec F k) M).
  Qed.

  (* COLLTERM-009. Equality of maps is the same domain and the same value at
     every common key, in both directions. *)
  Theorem map_equal : forall m n : K -> option V,
      (forall k, m k = n k) <->
      (forall k, (m k <> None <-> n k <> None) /\ forall v w, m k = Some v -> n k = Some w -> v = w).
  Proof.
    intros m n. split.
    - intros E k. rewrite (E k). split; [reflexivity |]. intros v w X Y. rewrite X in Y. now inversion Y.
    - intros E k. destruct (E k) as [D S]. revert D S.
      destruct (m k) as [v|], (n k) as [w|]; intros D S.
      + f_equal. exact (S v w eq_refl eq_refl).
      + exfalso. apply (proj1 D); [discriminate | reflexivity].
      + exfalso. apply (proj2 D); [discriminate | reflexivity].
      + reflexivity.
  Qed.
End Maps.

(* CXXTYPE-016. Decode a universally guarded map comparison as oriented
   pairs of slots. Inclusion is directional. Equal reads are symmetric
   but never supply membership, even for an empty domain. *)
Definition table_edge (pairs : list (nat * nat)) a b :=
  existsb (fun p => ((fst p =? a) && (snd p =? b))%bool) pairs.

Lemma table_edge_sound : forall pairs a b,
    table_edge pairs a b = true -> In (a, b) pairs.
Proof.
  intros pairs a b H. unfold table_edge in H. apply existsb_exists in H.
  destruct H as [[x y] [M E]]. cbn in E. apply Bool.andb_true_iff in E.
  destruct E as [A B]. apply Nat.eqb_eq in A. apply Nat.eqb_eq in B. now subst.
Qed.

(* SCHEMA-060. The same two inclusions compare sets and map domains.
   The conclusion is pointwise, including when K has no inhabitants. *)
Definition set_check slots domains a b :=
  ((a <? slots) && (b <? slots) && table_edge domains a b && table_edge domains b a)%bool.

Theorem set_check_sound : forall {K : Type} slots domains a b,
    set_check slots domains a b = true ->
    forall p : nat -> K -> Prop,
    (forall x y, In (x, y) domains -> forall k, p x k -> p y k) ->
    forall k, p a k <-> p b k.
Proof.
  intros K slots domains a b H p D k. unfold set_check in H.
  repeat rewrite Bool.andb_true_iff in H. destruct H as [[_ F] B].
  split. exact (D a b (table_edge_sound _ _ _ F) k). exact (D b a (table_edge_sound _ _ _ B) k).
Qed.

Definition map_check slots domains reads a b :=
  (set_check slots domains a b && (table_edge reads a b || table_edge reads b a))%bool.

Theorem map_check_sound : forall {K V : Type} slots domains reads a b,
    map_check slots domains reads a b = true ->
    forall m : nat -> K -> option V,
    (forall x y, In (x, y) domains -> forall k, m x k <> None -> m y k <> None) ->
    (forall x y, In (x, y) reads -> forall k v w, m x k = Some v -> m y k = Some w -> v = w) ->
    forall k, m a k = m b k.
Proof.
  intros K V slots domains reads a b H m D R. unfold map_check in H.
  apply Bool.andb_true_iff in H. destruct H as [S E].
  apply (proj2 (map_equal (m a) (m b))). intros k. split.
  - exact (set_check_sound slots domains a b S (fun x i => m x i <> None) D k).
  - intros v w X Y. apply Bool.orb_true_iff in E. destruct E as [L|L].
    + exact (R a b (table_edge_sound _ _ _ L) k v w X Y).
    + symmetry. exact (R b a (table_edge_sound _ _ _ L) k w v Y X).
Qed.
