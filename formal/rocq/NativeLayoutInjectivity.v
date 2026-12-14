(* Unambiguous logical payload representation.  The existing layout functions
   are the encoders: this module does not introduce another term/proof syntax.
   Injectivity of a logical layout is not a statement about C++ ABI bytes. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Checker Certificate Normalize NativeRecursiveValue
  NativeRecursiveLifetime NativeComparatorLaws NativeExecution.
Import ListNotations.
Local Open Scope nat_scope.

Definition layout_injective {A : Type} (f : A -> value_tree) : Prop :=
  forall a b, f a = f b -> a = b.

Lemma fields_injective : forall xs ys, fields xs = fields ys -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] E; cbn [fields fold_right] in E;
    try discriminate; [reflexivity|].
  assert (X : x = y) by congruence.
  assert (R : fields xs = fields ys) by (unfold fields; congruence).
  subst y. f_equal. now apply IH.
Qed.
Lemma vector_field_injective : forall xs ys,
  vector_field xs = vector_field ys -> xs = ys.
Proof.
  intros xs ys E. apply fields_injective. unfold vector_field in E. congruence.
Qed.
Lemma tagged_injective : forall k l xs ys,
  tagged k xs = tagged l ys -> k = l /\ xs = ys.
Proof.
  intros k l xs ys E. unfold tagged in E. split; [congruence|].
  apply fields_injective. congruence.
Qed.
Lemma int_fields_injective : forall w s w' s',
  int_fields w s = int_fields w' s' -> w = w' /\ s = s'.
Proof.
  intros w s w' s' E. unfold int_fields in E. apply fields_injective in E.
  unfold vn in E. assert (W : w = w') by congruence.
  assert (Sg : signed_tag s = signed_tag s') by congruence.
  split; [exact W|]. destruct s,s'; simpl in Sg; congruence.
Qed.

(* The left-side induction hypotheses are sufficient for injection of a vector
   of recursively encoded values. No equality decision or extensionality
   principle is needed. *)
Lemma layout_map_injective_on : forall A (f : A -> value_tree) xs,
  Forall (fun a => forall b, f a = f b -> a = b) xs ->
  forall ys, map f xs = map f ys -> xs = ys.
Proof.
  intros A f xs H. induction H as [|x xs X Xs IH]; intros [|y ys] E;
    cbn [map] in E; try discriminate; [reflexivity|].
  assert (XY : f x = f y) by congruence.
  assert (RS : map f xs = map f ys) by congruence.
  f_equal; [now apply X|now apply IH].
Qed.

(* These equations expose the local nested list recursions in the pre-existing
   encoders without modifying their definitions or their guarded recursion. *)
Lemma type_rows_layout : forall ts,
  (fix go (l : list ty) : value_tree :=
    match l with [] => VNil | x::xs => VPair (type_layout x) (go xs) end) ts =
  fields (map type_layout ts).
Proof.
  induction ts as [|x xs IH]; cbn [map fields fold_right]; [reflexivity|].
  now rewrite IH.
Qed.
Lemma term_rows_layout : forall ts,
  (fix go (l : list term) : value_tree :=
    match l with [] => VNil | x::xs => VPair (term_layout x) (go xs) end) ts =
  fields (map term_layout ts).
Proof.
  induction ts as [|x xs IH]; cbn [map fields fold_right]; [reflexivity|].
  now rewrite IH.
Qed.
Definition arithmetic_fact_layout (fe : prop * evid certificate) : value_tree :=
  fields [prop_layout (fst fe); VBox (evid_layout (snd fe))].
Lemma evidence_rows_layout : forall fs,
  (fix go (l : list (prop * evid certificate)) : value_tree :=
    match l with [] => VNil | (P,p)::xs =>
      VPair (fields [prop_layout P; VBox (evid_layout p)]) (go xs) end) fs =
  fields (map arithmetic_fact_layout fs).
Proof.
  induction fs as [|[P p] fs IH]; cbn [map fields fold_right arithmetic_fact_layout fst snd];
    [reflexivity|]. f_equal. exact IH.
Qed.

(* Inversion on finite constructor fields. Keep vector-field equalities
   available for the recursive induction hypotheses rather than treating
   equal tags as equal payloads. *)
Ltac unpack_layout :=
  repeat match goal with
  | E : tagged _ _ = tagged _ _ |- _ =>
      apply tagged_injective in E; destruct E as [? E]; try discriminate
  | E : vector_field _ = vector_field _ |- _ => apply vector_field_injective in E
  | E : fields _ = fields _ |- _ => apply fields_injective in E
  | E : int_fields _ _ = int_fields _ _ |- _ =>
      apply int_fields_injective in E; destruct E
  | E : vn _ = vn _ |- _ => unfold vn in E; injection E as E
  | E : vz _ = vz _ |- _ => unfold vz in E; injection E as E
  | E : vb _ = vb _ |- _ => unfold vb in E; injection E as E
  | E : vs _ = vs _ |- _ => unfold vs in E; injection E as E
  | E : VBox ?x = VBox ?y |- _ =>
      let X := fresh "BoxField" in assert (X : x=y) by congruence; clear E
  | E : VVector ?x = VVector ?y |- _ =>
      let X := fresh "VectorField" in assert (X : x=y) by congruence; clear E
  | E : VVariant ?k ?x = VVariant ?l ?y |- _ =>
      let K := fresh "Tag" in let P := fresh "Fields" in
      assert (K : k=l) by congruence; assert (P : x=y) by congruence; clear E; try discriminate K
  | E : (?x :: ?xs) = (?y :: ?ys) |- _ =>
      let X := fresh "Head" in let R := fresh "Tail" in
      assert (X : x=y) by congruence; assert (R : xs=ys) by congruence; clear E
  | E : op_rank _ = op_rank _ |- _ => apply op_rank_injective in E
  | E : fop_rank _ = fop_rank _ |- _ => apply fop_rank_injective in E
  | E : fmt_rank _ = fmt_rank _ |- _ => apply fmt_rank_injective in E
  | E : signed_tag _ = signed_tag _ |- _ =>
      let S := fresh "Signed" in assert (S : forall s t, signed_tag s = signed_tag t -> s = t)
        by (intros [] [] X; cbn [signed_tag] in X; congruence); apply S in E; clear S
  | E : Z.of_nat _ = Z.of_nat _ |- _ => apply Nat2Z.inj in E
  end.

Theorem type_layout_injective : layout_injective type_layout.
Proof.
  unfold layout_injective.
  induction a using ty_ind'; destruct b; intro E; cbn [type_layout] in E;
    try rewrite !type_rows_layout in E;
    unfold tagged in E; try discriminate E;
    unpack_layout; subst; try reflexivity;
    f_equal; eauto using layout_map_injective_on.
Qed.

Lemma type_layout_list_injective : forall xs ys,
  map type_layout xs = map type_layout ys -> xs = ys.
Proof.
  intros xs ys E. eapply layout_map_injective_on; [|exact E].
  apply Forall_forall. intros x _ y H. now apply type_layout_injective in H.
Qed.

Theorem term_layout_injective : layout_injective term_layout.
Proof.
  unfold layout_injective.
  induction a using term_ind'; destruct b; intro E; cbn [term_layout] in E;
    try rewrite !term_rows_layout in E;
    unfold tagged in E; try discriminate E;
    unpack_layout; subst; try reflexivity;
    f_equal; eauto using layout_map_injective_on, type_layout_injective.
Qed.

Theorem prop_layout_injective : layout_injective prop_layout.
Proof.
  unfold layout_injective.
  induction a; destruct b; intro E; cbn [prop_layout] in E;
    unfold tagged in E; try discriminate E;
    unpack_layout; subst; try reflexivity;
    f_equal; eauto using type_layout_injective, term_layout_injective.
Qed.

Lemma coefficient_pair_injective : forall a b : nat * Z,
  fields [vn (fst a); vz (snd a)] = fields [vn (fst b); vz (snd b)] -> a = b.
Proof.
  intros [i c] [j d] E. cbn [fst snd] in E. apply fields_injective in E.
  unfold vn, vz in E. assert (i=j) by congruence. assert (c=d) by congruence.
  now subst.
Qed.
Lemma coefficients_layout_injective : layout_injective coefficients_layout.
Proof.
  unfold layout_injective, coefficients_layout. intros xs ys E.
  apply vector_field_injective in E.
  eapply layout_map_injective_on; [|exact E].
  apply Forall_forall. intros x _ y H. now apply coefficient_pair_injective in H.
Qed.
Theorem certificate_layout_injective : layout_injective cert_layout.
Proof.
  unfold layout_injective.
  induction a; destruct b; intro E; cbn [cert_layout] in E;
    unfold tagged in E; try discriminate E;
    unpack_layout; subst; try reflexivity;
    f_equal; eauto using coefficients_layout_injective.
Qed.

Lemma arithmetic_fact_layout_injective_on : forall fs,
  Forall (fun fe => forall q, evid_layout (snd fe) = evid_layout q -> snd fe = q) fs ->
  forall gs, map arithmetic_fact_layout fs = map arithmetic_fact_layout gs -> fs = gs.
Proof.
  intros fs H gs E. eapply layout_map_injective_on; [|exact E].
  clear E gs.
  induction H as [|[P p] fs IH1 IHs IH2]; constructor; auto.
  intros [Q q] E. unfold arithmetic_fact_layout in E. cbn [fst snd] in E.
  apply fields_injective in E.
  assert (PQ : prop_layout P = prop_layout Q) by congruence.
  assert (pq : evid_layout p = evid_layout q) by congruence.
  apply prop_layout_injective in PQ. cbn [snd] in IH1.
  apply IH1 in pq. now subst.
Qed.
Theorem evidence_layout_injective : layout_injective evid_layout.
Proof.
  unfold layout_injective.
  induction a using evid_ind'; intros rhs E; destruct rhs; cbn [evid_layout] in E;
    try rewrite !evidence_rows_layout in E;
    unfold tagged in E; try discriminate E;
    unpack_layout; subst; try reflexivity;
    f_equal; eauto using type_layout_injective, term_layout_injective,
      prop_layout_injective, certificate_layout_injective,
      arithmetic_fact_layout_injective_on, type_layout_list_injective, layout_map_injective_on.
Qed.

(* A live owned representation cannot be reinterpreted as a different
   proposition or proof, irrespective of how it was allocated. *)
Theorem representation_unique : forall A (f : A -> value_tree),
  layout_injective f -> forall t a b,
  represents f t a -> represents f t b -> a = b.
Proof.
  intros A f I t a b [_ R] [_ S]. apply I. congruence.
Qed.
Corollary represented_type_unique : forall t a b,
  represents type_layout t a -> represents type_layout t b -> a = b.
Proof. apply representation_unique. exact type_layout_injective. Qed.
Corollary represented_term_unique : forall t a b,
  represents term_layout t a -> represents term_layout t b -> a = b.
Proof. apply representation_unique. exact term_layout_injective. Qed.
Corollary represented_prop_unique : forall t a b,
  represents prop_layout t a -> represents prop_layout t b -> a = b.
Proof. apply representation_unique. exact prop_layout_injective. Qed.
Corollary represented_certificate_unique : forall t a b,
  represents cert_layout t a -> represents cert_layout t b -> a = b.
Proof. apply representation_unique. exact certificate_layout_injective. Qed.
Corollary represented_evidence_unique : forall t a b,
  represents evid_layout t a -> represents evid_layout t b -> a = b.
Proof. apply representation_unique. exact evidence_layout_injective. Qed.

Theorem materialized_representation_exact : forall A (f : A -> value_tree),
  layout_injective f -> forall base a b,
  represents f (allocate_tree base (f a)) b <-> a = b.
Proof.
  intros A f I base a b. split.
  - intro H. eapply representation_unique; [exact I|apply materialize_representation|exact H].
  - intros ->. apply materialize_representation.
Qed.
Theorem recursive_copy_payload_exact : forall A (f : A -> value_tree),
  layout_injective f -> forall a b h t budget after u,
  recursive_heap_wf h -> recursive_root h t -> represents f t a ->
  recursive_copy budget t h = Returned after u -> represents f u b -> a = b.
Proof.
  intros A f I a b h t budget after u W R A0 C B0.
  destruct (recursive_copy_representation A f a h t budget after u W R A0 C) as [A1 _].
  eapply representation_unique; eauto.
Qed.

(* read_tree is a shape projection, not a dereference. The memory-sensitive
   boundary must additionally check the live ownership tokens. The existing
   recursive allocator/copy operation is reused only after this check. *)
Definition address_present (h : recursive_heap) (a : nat) : bool :=
  existsb (Nat.eqb a) (recursive_live h).
Lemma address_present_spec : forall h a,
  address_present h a = true <-> In a (recursive_live h).
Proof.
  intros h a. unfold address_present. rewrite existsb_exists. split.
  - intros [x [I E]]. apply Nat.eqb_eq in E. now subst x.
  - intro I. exists a. split; [exact I|apply Nat.eqb_refl].
Qed.
Fixpoint distinct_tokens (xs : list nat) : bool :=
  match xs with
  | [] => true
  | a::rest => negb (existsb (Nat.eqb a) rest) && distinct_tokens rest
  end.
Lemma token_membership : forall a xs,
  existsb (Nat.eqb a) xs = true <-> In a xs.
Proof.
  intros a xs. rewrite existsb_exists. split.
  - intros [x [I E]]. apply Nat.eqb_eq in E. now subst x.
  - intro I. exists a. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma distinct_tokens_spec : forall xs, distinct_tokens xs = true <-> NoDup xs.
Proof.
  induction xs as [|a xs IH]; cbn [distinct_tokens].
  - split; [intro; constructor|intro; reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [A D]. constructor; [|exact D]. intro I.
      apply token_membership in I. congruence.
    + intro D. inversion D as [|? ? N R]; subst. split; [|exact R].
      destruct (existsb (Nat.eqb a) xs) eqn:E; [|reflexivity].
      apply token_membership in E. contradiction.
Qed.
Definition root_present (h : recursive_heap) (t : owned_tree) : bool :=
  distinct_tokens (tree_addresses t) && forallb (address_present h) (tree_addresses t).
Lemma root_present_spec : forall h t, root_present h t = true <-> recursive_root h t.
Proof.
  intros h t. unfold root_present, recursive_root, tree_wf.
  rewrite andb_true_iff, distinct_tokens_spec, forallb_forall.
  split; intros [D P]; split; [exact D| |exact D|].
  - intros a I. apply address_present_spec. now apply P.
  - intros a I. apply address_present_spec. now apply P.
Qed.
Definition read_live_tree (h : recursive_heap) (t : owned_tree) : option value_tree :=
  if root_present h t then read_tree t else None.
Theorem live_read_exact : forall h t v,
  read_live_tree h t = Some v <-> recursive_root h t /\ read_tree t = Some v.
Proof.
  intros h t v. unfold read_live_tree. destruct (root_present h t) eqn:E.
  - apply root_present_spec in E. split; [intro; auto|intros [_ R]; exact R].
  - split; [discriminate|intros [R _]; apply root_present_spec in R; congruence].
Qed.
Theorem live_read_payload_unique : forall A (f : A -> value_tree),
  layout_injective f -> forall h t a b,
  read_live_tree h t = Some (f a) -> read_live_tree h t = Some (f b) -> a=b.
Proof. intros A f I h t a b R S. apply I. congruence. Qed.
Theorem live_read_after_destroy_refused : forall h t a,
  In a (tree_addresses t) -> read_live_tree (destroy_root h t) t = None.
Proof.
  intros h t a I. unfold read_live_tree.
  destruct (root_present (destroy_root h t) t) eqn:R; [|reflexivity].
  apply root_present_spec in R as [_ L]. exfalso.
  apply (destroy_root_invalidates h t a I). now apply L.
Qed.
Theorem live_read_disjoint_destroy : forall h t u,
  recursive_root h u -> trees_disjoint t u ->
  read_live_tree (destroy_root h t) u = read_live_tree h u.
Proof.
  intros h t u R D. unfold read_live_tree.
  pose proof (destroy_root_preserves_other h t u R D) as R'.
  apply root_present_spec in R, R'. now rewrite R, R'.
Qed.

Definition checked_recursive_copy budget t : computation recursive_heap owned_tree := fun h =>
  if root_present h t then recursive_copy budget t h else Undefined.
Theorem checked_copy_live_equivalence : forall h t budget,
  recursive_root h t -> checked_recursive_copy budget t h = recursive_copy budget t h.
Proof. intros h t budget R. unfold checked_recursive_copy. apply root_present_spec in R. now rewrite R. Qed.
Theorem checked_copy_dead_refused : forall h t budget a,
  In a (tree_addresses t) -> ~ In a (recursive_live h) ->
  checked_recursive_copy budget t h = Undefined.
Proof.
  intros h t budget a I N. unfold checked_recursive_copy.
  destruct (root_present h t) eqn:R; [|reflexivity].
  apply root_present_spec in R as [_ L]. exfalso. apply N. now apply L.
Qed.
Theorem checked_copy_payload_exact : forall A (f : A -> value_tree),
  layout_injective f -> forall h t budget after u a b,
  recursive_heap_wf h -> read_live_tree h t = Some (f a) ->
  checked_recursive_copy budget t h = Returned after u ->
  read_live_tree after u = Some (f b) -> a=b /\ trees_disjoint t u.
Proof.
  intros A f I h t budget after u a b W T C U.
  apply live_read_exact in T as [R A0]. apply live_read_exact in U as [_ B0].
  rewrite checked_copy_live_equivalence in C by exact R.
  destruct (recursive_copy_success h t budget after u W R C) as [_ [_ [_ [D V]]]].
  split; [apply I; congruence|exact D].
Qed.
Theorem checked_copy_failure_preserves_reads : forall h t budget after e,
  recursive_heap_wf h -> checked_recursive_copy budget t h = Raised after e ->
  forall u, read_live_tree after u = read_live_tree h u.
Proof.
  intros h t budget after e W C u. unfold checked_recursive_copy in C.
  destruct (root_present h t); [|discriminate].
  destruct (recursive_copy_failure_clean h t budget after e W C) as [_ [_ [L _]]].
  unfold read_live_tree, root_present, address_present. now rewrite L.
Qed.

(* The stale tree still has a mathematical shape, but it no longer has a
   dereferenceable owning cell. A scalar-only object has no such token in this
   model; the lifetime of its enclosing C++ object is a separate premise. *)
Example stale_owned_tree_is_not_readable :
  read_live_tree (destroy_root nested_heap nested_owned) nested_owned = None.
Proof. reflexivity. Qed.
Example stale_owned_tree_is_not_copyable :
  checked_recursive_copy 3 nested_owned (destroy_root nested_heap nested_owned) = Undefined.
Proof. reflexivity. Qed.
Example live_owned_tree_is_readable : read_live_tree nested_heap nested_owned = Some nested_layout.
Proof. reflexivity. Qed.
Example moved_from_box_is_not_readable : read_live_tree nested_heap ONullBox = None.
Proof. reflexivity. Qed.
Example duplicate_owner_token_refused :
  read_live_tree nested_heap (OPair (OBox 0 ONil) (OBox 0 ONil)) = None.
Proof. reflexivity. Qed.
