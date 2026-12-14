(* Constructive ownership realization of the existing recursive payload layout.
   Tokens identify abstract owning cells, not physical addresses. In particular
   a vector token is not a claim that an empty vector allocates, and strings
   are scalar byte values here. The C++ allocator and STL realization remain
   separate obligations. No failure is treated as an accepted checker result. *)
From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import NativeExecution NativeRecursiveValue.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint allocation_count (v : value_tree) : nat :=
  match v with
  | VAtom _ | VNil => 0
  | VPair x y => allocation_count x + allocation_count y
  | VVariant _ x => allocation_count x
  | VVector x | VBox x => S (allocation_count x)
  end.

(* Allocate in preorder; a pair constructs its left field before its right.
   The interval for each subtree is disjoint from all previously built fields. *)
Fixpoint allocate_tree (base : nat) (v : value_tree) {struct v} : owned_tree :=
  match v with
  | VAtom a => OAtom a
  | VNil => ONil
  | VPair x y => OPair (allocate_tree base x)
      (allocate_tree (base + allocation_count x) y)
  | VVariant k x => OVariant k (allocate_tree base x)
  | VVector x => OVector base (allocate_tree (S base) x)
  | VBox x => OBox base (allocate_tree (S base) x)
  end.

Lemma allocation_seq_app : forall n m base,
  seq base (n + m) = seq base n ++ seq (base + n) m.
Proof.
  induction n as [|n IH]; intros m base; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IH. replace (S base + n) with (base + S n) by lia. reflexivity.
Qed.
Theorem allocated_tree_read : forall v base,
  read_tree (allocate_tree base v) = Some v.
Proof.
  induction v as [a| |x IHx y IHy|k x IH|x IH|x IH]; intros base;
    cbn [allocate_tree read_tree]; try reflexivity; try (now rewrite IH).
  now rewrite IHx, IHy.
Qed.
Theorem allocated_tree_addresses : forall v base,
  tree_addresses (allocate_tree base v) = seq base (allocation_count v).
Proof.
  induction v as [a| |x IHx y IHy|k x IH|x IH|x IH]; intros base;
    cbn [allocate_tree tree_addresses allocation_count]; try reflexivity.
  - rewrite IHx, IHy. symmetry. apply allocation_seq_app.
  - apply IH.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
Qed.
Theorem allocated_tree_wf : forall v base, tree_wf (allocate_tree base v).
Proof. intros. unfold tree_wf. rewrite allocated_tree_addresses. apply seq_NoDup. Qed.
Theorem allocated_tree_interval : forall v base a,
  In a (tree_addresses (allocate_tree base v)) <-> base <= a < base + allocation_count v.
Proof. intros. rewrite allocated_tree_addresses. apply in_seq. Qed.
Theorem allocated_tree_below : forall v base,
  tree_below (base + allocation_count v) (allocate_tree base v).
Proof.
  intros. unfold tree_below. apply Forall_forall. intros a A.
  apply allocated_tree_interval in A. lia.
Qed.
Theorem allocated_tree_disjoint : forall t v base,
  tree_below base t -> trees_disjoint t (allocate_tree base v).
Proof.
  intros t v base B a A F. unfold tree_below in B. rewrite Forall_forall in B.
  specialize (B a A). apply allocated_tree_interval in F. lia.
Qed.
Theorem materialize_representation : forall A (layout : A -> value_tree) a base,
  represents layout (allocate_tree base (layout a)) a.
Proof. intros. split; [apply allocated_tree_wf|apply allocated_tree_read]. Qed.

(* Allocation-budget interpreter. Unlike relocate_tree, this builds a copy
   field by field and can fail before constructing all the owned subobjects.
   The right field is never visited if the left field fails. *)
Fixpoint bounded_allocate (base budget : nat) (v : value_tree) {struct v} : option owned_tree :=
  match v with
  | VAtom a => Some (OAtom a)
  | VNil => Some ONil
  | VPair x y =>
      match bounded_allocate base budget x with
      | None => None
      | Some a => option_map (OPair a)
          (bounded_allocate (base + allocation_count x) (budget - allocation_count x) y)
      end
  | VVariant k x => option_map (OVariant k) (bounded_allocate base budget x)
  | VVector x => match budget with O => None | S b =>
      option_map (OVector base) (bounded_allocate (S base) b x) end
  | VBox x => match budget with O => None | S b =>
      option_map (OBox base) (bounded_allocate (S base) b x) end
  end.
Theorem bounded_allocate_exact : forall v base budget,
  bounded_allocate base budget v =
  if allocation_count v <=? budget then Some (allocate_tree base v) else None.
Proof.
  induction v as [a| |x IHx y IHy|k x IH|x IH|x IH]; intros base budget;
    cbn [bounded_allocate allocation_count allocate_tree]; try reflexivity.
  - rewrite IHx. destruct (allocation_count x <=? budget) eqn:X.
    + rewrite IHy. destruct (allocation_count y <=? budget - allocation_count x) eqn:Y;
        destruct (allocation_count x + allocation_count y <=? budget) eqn:Z;
        try reflexivity;
        apply Nat.leb_le in X;
        first [apply Nat.leb_le in Y | apply Nat.leb_gt in Y];
        first [apply Nat.leb_le in Z | apply Nat.leb_gt in Z]; lia.
    + apply Nat.leb_gt in X.
      destruct (allocation_count x + allocation_count y <=? budget) eqn:Z; [|reflexivity].
      apply Nat.leb_le in Z. lia.
  - rewrite IH. destruct (allocation_count x <=? budget); reflexivity.
  - destruct budget as [|b]; [reflexivity|]. cbn [Nat.leb]. rewrite IH.
    destruct (allocation_count x <=? b); reflexivity.
  - destruct budget as [|b]; [reflexivity|]. cbn [Nat.leb]. rewrite IH.
    destruct (allocation_count x <=? b); reflexivity.
Qed.
Theorem bounded_allocate_success : forall v base budget t,
  bounded_allocate base budget v = Some t <->
  allocation_count v <= budget /\ t = allocate_tree base v.
Proof.
  intros. rewrite bounded_allocate_exact.
  destruct (allocation_count v <=? budget) eqn:E.
  - apply Nat.leb_le in E. split; [intros H; inversion H; auto|intros [_ ->]; reflexivity].
  - apply Nat.leb_gt in E. split; [discriminate|intros [H _]; lia].
Qed.
Theorem bounded_allocate_failure : forall v base budget,
  bounded_allocate base budget v = None <-> budget < allocation_count v.
Proof.
  intros. rewrite bounded_allocate_exact.
  destruct (allocation_count v <=? budget) eqn:E.
  - apply Nat.leb_le in E. split; [discriminate|lia].
  - apply Nat.leb_gt in E. split; auto.
Qed.

(* Scope cleanup only frees newly created tokens. Allocation IDs do not get
   reused after an exception; already-live payloads retain their identities. *)
Record recursive_heap := mkRecursiveHeap {
  recursive_next : nat;
  recursive_live : list nat
}.
Definition recursive_heap_wf h :=
  NoDup (recursive_live h) /\ Forall (fun a => a < recursive_next h) (recursive_live h).
Definition recursive_root h t := tree_wf t /\
  (forall a, In a (tree_addresses t) -> In a (recursive_live h)).
Definition release_since (base : nat) (live : list nat) := filter (fun a => a <? base) live.
Lemma release_old : forall base old,
  Forall (fun a => a < base) old -> release_since base old = old.
Proof.
  intros base old H. induction H as [|a old A H IH]; cbn [release_since filter]; [reflexivity|].
  apply Nat.ltb_lt in A. rewrite A. f_equal. exact IH.
Qed.
Lemma release_fresh : forall n base start, base <= start -> release_since base (seq start n) = [].
Proof.
  induction n as [|n IH]; intros base start H; cbn [seq release_since filter]; [reflexivity|].
  assert (E : (start <? base) = false) by (apply Nat.ltb_ge; lia).
  rewrite E. apply IH. lia.
Qed.
Theorem release_partial_copy : forall base old n,
  Forall (fun a => a < base) old ->
  release_since base (old ++ seq base n) = old.
Proof.
  intros. unfold release_since. rewrite filter_app.
  change (release_since base old ++ release_since base (seq base n) = old).
  rewrite release_old by assumption. rewrite release_fresh by lia. apply app_nil_r.
Qed.
Lemma recursive_nodup_app : forall xs ys : list nat,
  NoDup xs -> NoDup ys -> (forall a, In a xs -> ~ In a ys) -> NoDup (xs ++ ys).
Proof.
  intros xs ys H. induction H as [|a xs N W IH]; intros Y D; simpl; auto.
  constructor.
  - intro I. apply in_app_iff in I as [I|I]; [contradiction|].
    exact (D a (or_introl eq_refl) I).
  - apply IH; [exact Y|]. intros b B. apply D. now right.
Qed.
Lemma append_fresh_heap_wf : forall h n, recursive_heap_wf h ->
  recursive_heap_wf (mkRecursiveHeap (recursive_next h + n)
    (recursive_live h ++ seq (recursive_next h) n)).
Proof.
  intros [base live] n [N B]. simpl in *. split; simpl.
  - apply recursive_nodup_app; [exact N|apply seq_NoDup|].
    rewrite Forall_forall in B. intros a A F. specialize (B a A). apply in_seq in F. lia.
  - apply Forall_forall. rewrite Forall_forall in B. intros a A.
    apply in_app_iff in A as [A|A]; [specialize (B a A)|apply in_seq in A]; lia.
Qed.

Definition recursive_copy (budget : nat) (t : owned_tree) : computation recursive_heap owned_tree := fun h =>
  match read_tree t with
  | None => Undefined
  | Some v =>
      let base := recursive_next h in
      match bounded_allocate base budget v with
      | Some u => Returned (mkRecursiveHeap (base + allocation_count v)
            (recursive_live h ++ tree_addresses u)) u
      | None =>
          (* Every earlier token was constructed, and scope exit releases it.
             Allocation failure itself has not consumed an allocation ID. *)
          Raised (mkRecursiveHeap (base + budget)
            (release_since base (recursive_live h ++ seq base budget))) AllocationFailure
      end
  end.

Theorem recursive_copy_success : forall h t budget after u,
  recursive_heap_wf h -> recursive_root h t ->
  recursive_copy budget t h = Returned after u ->
  recursive_heap_wf after /\ recursive_root after t /\ recursive_root after u /\
  trees_disjoint t u /\ read_tree u = read_tree t.
Proof.
  intros h t budget after u W [TW TR] E. unfold recursive_copy in E.
  destruct (read_tree t) as [v|] eqn:R; [|discriminate].
  destruct (bounded_allocate (recursive_next h) budget v) as [z|] eqn:A; [|discriminate].
  apply bounded_allocate_success in A as [_ ->]. inversion E; subst after u.
  assert (B : tree_below (recursive_next h) t).
  { unfold tree_below. apply Forall_forall. intros a I. apply TR in I.
    destruct W as [_ W]. rewrite Forall_forall in W. now apply W. }
  split.
  - rewrite allocated_tree_addresses. now apply append_fresh_heap_wf.
  - split.
    + split; [exact TW|]. simpl. intros a I. apply in_app_iff. left. now apply TR.
    + split.
      * split; [apply allocated_tree_wf|]. simpl. intros a I. apply in_app_iff. now right.
      * split; [now apply allocated_tree_disjoint|apply allocated_tree_read].
Qed.
Theorem recursive_copy_failure_clean : forall h t budget after e,
  recursive_heap_wf h -> recursive_copy budget t h = Raised after e ->
  e = AllocationFailure /\ recursive_heap_wf after /\
  recursive_live after = recursive_live h /\ recursive_next after = recursive_next h + budget.
Proof.
  intros h t budget after e [N B] E. unfold recursive_copy in E.
  destruct (read_tree t) as [v|] eqn:R; [|discriminate].
  destruct (bounded_allocate (recursive_next h) budget v); [discriminate|].
  inversion E; subst after e. simpl. rewrite release_partial_copy by exact B.
  split; [reflexivity|]. split.
  - split; [exact N|]. apply Forall_forall. rewrite Forall_forall in B.
    intros a I. cbn in I |- *. specialize (B a I). lia.
  - auto.
Qed.
Theorem recursive_copy_invalid : forall h t budget,
  read_tree t = None -> recursive_copy budget t h = Undefined.
Proof. intros. unfold recursive_copy. now rewrite H. Qed.
Theorem recursive_copy_representation : forall A (layout : A -> value_tree) a h t budget after u,
  recursive_heap_wf h -> recursive_root h t -> represents layout t a ->
  recursive_copy budget t h = Returned after u ->
  represents layout u a /\ trees_disjoint t u.
Proof.
  intros A layout a h t budget after u W T [_ R] E.
  destruct (recursive_copy_success h t budget after u W T E) as [_ [_ [[U _] [D V]]]].
  split; [split; [exact U|now rewrite V, R]|exact D].
Qed.
Theorem recursive_copy_agrees_with_relocation : forall h t budget after u relocated,
  recursive_heap_wf h -> recursive_root h t ->
  recursive_copy budget t h = Returned after u ->
  deep_copy (recursive_next h) t = Some relocated ->
  read_tree u = read_tree relocated.
Proof.
  intros h t budget after u relocated W T E C.
  destruct (recursive_copy_success h t budget after u W T E) as [_ [_ [_ [_ R]]]].
  unfold deep_copy in C. destruct (read_tree t) as [v|] eqn:V; [|discriminate].
  inversion C; subst relocated. now rewrite relocate_read, V.
Qed.

(* Finite failure injections at each allocation prefix of a nested payload. *)
Definition nested_layout := VBox (VVector (VPair (VBox (VAtom (ANat 42))) VNil)).
Definition nested_owned := allocate_tree 0 nested_layout.
Definition nested_heap := mkRecursiveHeap 3 [0;1;2].
Example nested_allocation_failure_zero : recursive_copy 0 nested_owned nested_heap =
  Raised (mkRecursiveHeap 3 [0;1;2]) AllocationFailure.
Proof. reflexivity. Qed.
Example nested_allocation_failure_one : recursive_copy 1 nested_owned nested_heap =
  Raised (mkRecursiveHeap 4 [0;1;2]) AllocationFailure.
Proof. reflexivity. Qed.
Example nested_allocation_failure_two : recursive_copy 2 nested_owned nested_heap =
  Raised (mkRecursiveHeap 5 [0;1;2]) AllocationFailure.
Proof. reflexivity. Qed.
Example nested_allocation_success_three : recursive_copy 3 nested_owned nested_heap =
  Returned (mkRecursiveHeap 6 [0;1;2;3;4;5]) (allocate_tree 3 nested_layout).
Proof. reflexivity. Qed.

(* Destroy a single owning tree. The logical cell identities, not the C++
   allocator's reusable addresses, determine which observations stay live. *)
Definition tree_contains (t : owned_tree) (a : nat) : bool :=
  existsb (Nat.eqb a) (tree_addresses t).
Lemma tree_contains_spec : forall t a, tree_contains t a = true <-> In a (tree_addresses t).
Proof.
  intros t a. unfold tree_contains. rewrite existsb_exists.
  split.
  - intros [x [I E]]. apply Nat.eqb_eq in E. now subst x.
  - intros I. exists a. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma tree_contains_false : forall t a, tree_contains t a = false <-> ~ In a (tree_addresses t).
Proof.
  intros t a. destruct (tree_contains t a) eqn:E.
  - apply tree_contains_spec in E. split; [discriminate|intros N; contradiction].
  - split; [|intros _; reflexivity]. intros _ I. apply tree_contains_spec in I. congruence.
Qed.
Definition destroy_root (h : recursive_heap) (t : owned_tree) : recursive_heap :=
  mkRecursiveHeap (recursive_next h)
    (filter (fun a => negb (tree_contains t a)) (recursive_live h)).
Theorem destroy_root_live : forall h t a,
  In a (recursive_live (destroy_root h t)) <->
  In a (recursive_live h) /\ ~ In a (tree_addresses t).
Proof.
  intros. unfold destroy_root. cbn [recursive_live].
  rewrite filter_In, negb_true_iff, tree_contains_false. reflexivity.
Qed.
Theorem destroy_root_wf : forall h t, recursive_heap_wf h -> recursive_heap_wf (destroy_root h t).
Proof.
  intros h t [N B]. split.
  - simpl. now apply NoDup_filter.
  - apply Forall_forall. intros a A. apply destroy_root_live in A as [I _].
    rewrite Forall_forall in B. now apply B.
Qed.
Theorem destroy_root_invalidates : forall h t a,
  In a (tree_addresses t) -> ~ In a (recursive_live (destroy_root h t)).
Proof. intros h t a A I. apply destroy_root_live in I as [_ N]. contradiction. Qed.
Lemma trees_disjoint_symmetric : forall a b, trees_disjoint a b -> trees_disjoint b a.
Proof. intros a b H x X Y. exact (H x Y X). Qed.
Theorem destroy_root_preserves_other : forall h t u,
  recursive_root h u -> trees_disjoint t u -> recursive_root (destroy_root h t) u.
Proof.
  intros h t u [W R] D. split; [exact W|]. intros a A.
  apply destroy_root_live. split; [now apply R|].
  exact (trees_disjoint_symmetric t u D a A).
Qed.

(* Model the distinct-owner branch of Box copy assignment: construction of
   the replacement may throw, so release of the destination must follow a
   successful copy. Self-assignment bypasses construction entirely. *)
Definition recursive_box_assign (same_owner : bool) (budget : nat)
    (source destination : owned_tree) : computation recursive_heap owned_tree := fun h =>
  if same_owner then Returned h destination else
  match recursive_copy budget source h with
  | Returned after copy => Returned (destroy_root after destination) copy
  | Raised after e => Raised after e
  | Undefined => Undefined
  | Terminated => Terminated
  end.
Theorem recursive_box_assign_self : forall budget t h,
  recursive_box_assign true budget t t h = Returned h t.
Proof. reflexivity. Qed.
Theorem recursive_box_assign_failure : forall h t old budget after e,
  recursive_heap_wf h -> recursive_root h old ->
  recursive_box_assign false budget t old h = Raised after e ->
  e = AllocationFailure /\ recursive_heap_wf after /\ recursive_root after old /\
  recursive_live after = recursive_live h.
Proof.
  intros h t old budget after e W [O I] E. unfold recursive_box_assign in E.
  destruct (recursive_copy budget t h) as [s u|s ex| |] eqn:C; try discriminate.
  inversion E; subst after e.
  destruct (recursive_copy_failure_clean h t budget s ex W C) as [F [S [L _]]].
  split; [exact F|]. split; [exact S|]. split.
  - split; [exact O|]. intros a A. rewrite L. now apply I.
  - exact L.
Qed.
Theorem recursive_box_assign_success : forall h t old budget after u,
  recursive_heap_wf h -> recursive_root h t -> recursive_root h old ->
  trees_disjoint t old -> recursive_box_assign false budget t old h = Returned after u ->
  recursive_heap_wf after /\ recursive_root after t /\ recursive_root after u /\
  read_tree u = read_tree t /\
  (forall a, In a (tree_addresses old) -> ~ In a (recursive_live after)).
Proof.
  intros h t old budget after u W T [OW OR] D E. unfold recursive_box_assign in E.
  destruct (recursive_copy budget t h) as [s copy|s ex| |] eqn:C; try discriminate.
  inversion E; subst after u.
  destruct (recursive_copy_success h t budget s copy W T C) as [SW [ST [SC [DC V]]]].
  assert (DO : trees_disjoint old copy).
  { unfold recursive_copy in C. destruct (read_tree t) as [v|] eqn:R; [|discriminate].
    destruct (bounded_allocate (recursive_next h) budget v) as [z|] eqn:A; [|discriminate].
    apply bounded_allocate_success in A as [_ ->]. inversion C; subst s copy.
    apply allocated_tree_disjoint. unfold tree_below. apply Forall_forall.
    intros a A. apply OR in A. destruct W as [_ B]. rewrite Forall_forall in B. now apply B. }
  split; [now apply destroy_root_wf|]. split.
  - apply destroy_root_preserves_other; [exact ST|now apply trees_disjoint_symmetric].
  - split.
    + now apply destroy_root_preserves_other.
    + split; [exact V|]. intros a A. now apply destroy_root_invalidates.
Qed.

(* Cleanup through the common C++ outcome interpreter. This specialization
   requires a live, exclusively owned root; no claim about arbitrary object
   bytes or user-defined throwing destructors is made. *)
Definition destroy_recursive_scope (t : owned_tree) : computation recursive_heap unit :=
  fun h => Returned (destroy_root h t) tt.
Theorem recursive_scope_return : forall A (body : computation recursive_heap A) t h after v,
  body h = Returned after v ->
  scoped body (destroy_recursive_scope t) h = Returned (destroy_root after t) v.
Proof. intros. unfold scoped. now rewrite H. Qed.
Theorem recursive_scope_unwind : forall A (body : computation recursive_heap A) t h after e,
  body h = Raised after e ->
  scoped body (destroy_recursive_scope t) h = Raised (destroy_root after t) e.
Proof. intros. eapply unwind_runs_destructor; [exact H|reflexivity]. Qed.

Theorem destroy_last_root_empty : forall h t,
  (forall a, In a (recursive_live h) -> In a (tree_addresses t)) ->
  recursive_live (destroy_root h t) = [].
Proof.
  intros h t H. destruct (recursive_live (destroy_root h t)) as [|a rest] eqn:E; [reflexivity|].
  assert (I : In a (recursive_live (destroy_root h t))) by (rewrite E; simpl; auto).
  apply destroy_root_live in I as [L N]. exfalso. apply N. now apply H.
Qed.
Definition assignment_old := allocate_tree 3 (VBox (VAtom (ANat 7))).
Definition assignment_heap := mkRecursiveHeap 4 [0;1;2;3].
Example nested_assignment_failure_preserves_destination :
  recursive_box_assign false 2 nested_owned assignment_old assignment_heap =
  Raised (mkRecursiveHeap 6 [0;1;2;3]) AllocationFailure.
Proof. reflexivity. Qed.
Example nested_assignment_success_retires_destination :
  recursive_box_assign false 3 nested_owned assignment_old assignment_heap =
  Returned (mkRecursiveHeap 7 [0;1;2;4;5;6]) (allocate_tree 4 nested_layout).
Proof. reflexivity. Qed.
Example nested_self_assignment_uses_no_allocation :
  recursive_box_assign true 0 nested_owned nested_owned nested_heap = Returned nested_heap nested_owned.
Proof. reflexivity. Qed.
