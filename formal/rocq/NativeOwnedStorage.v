(* Lifetime and unique ownership semantics for the kernel's Box<T>.
   Addresses are abstract allocation identities, never mathematical values.
   T denotes a value whose successful copy preserves its abstract value and
   whose destruction is non-observable and cannot throw. These are explicit
   obligations of the kernel's recursive payload types, not C++ axioms.
   Allocation/copy failures leave the original object unchanged. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution.
Import ListNotations.

Definition update {A} (f : nat -> A) (i : nat) (v : A) : nat -> A :=
  fun j => if Nat.eqb j i then v else f j.
Lemma update_same : forall A (f : nat -> A) i v, update f i v i = v.
Proof. intros. unfold update. now rewrite Nat.eqb_refl. Qed.
Lemma update_other : forall A (f : nat -> A) i j v,
  j <> i -> update f i v j = f j.
Proof. intros. unfold update. apply Nat.eqb_neq in H. now rewrite H. Qed.

(* None slot = no live Box object; Some None = live moved-from Box;
   Some (Some a) = unique owner of live heap cell a. Heap addresses are never
   reused in this semantics; this is a valid abstraction only when addresses
   of payloads do not escape their lifetime. *)
Record memory (A : Type) := {
  next_address : nat;
  cells : nat -> option A;
  slots : nat -> option (option nat)
}.
Arguments next_address {A} _.
Arguments cells {A} _ _.
Arguments slots {A} _ _.
Definition empty_memory {A} : memory A :=
  {| next_address := 0; cells := fun _ => None; slots := fun _ => None |}.
Definition owns {A} (s : memory A) i a := slots s i = Some (Some a).
Record memory_wf {A} (s : memory A) : Prop := {
  fresh_addresses : forall a, next_address s <= a -> cells s a = None;
  owner_has_cell : forall i a, owns s i a -> exists x, cells s a = Some x;
  cell_has_owner : forall a x, cells s a = Some x -> exists i, owns s i a;
  unique_owner : forall i j a, owns s i a -> owns s j a -> i = j
}.
Arguments fresh_addresses {A s} _ _ _.
Arguments owner_has_cell {A s} _ _ _ _.
Arguments cell_has_owner {A s} _ _ _ _.
Arguments unique_owner {A s} _ _ _ _ _ _.
Lemma empty_memory_wf : forall A, @memory_wf A empty_memory.
Proof.
  intros A. constructor; try unfold owns; simpl; intros; try reflexivity; discriminate.
Qed.

Definition read_owned {A} (s : memory A) i : option A :=
  match slots s i with Some (Some a) => cells s a | _ => None end.
Lemma read_owned_live : forall A (s : memory A) i x,
  read_owned s i = Some x -> exists a, owns s i a /\ cells s a = Some x.
Proof.
  intros A s i x E. unfold read_owned in E.
  destruct (slots s i) as [[a|]|] eqn:O; try discriminate.
  exists a. split; [exact O|exact E].
Qed.
Lemma owner_below_next : forall A (s : memory A) i a,
  memory_wf s -> owns s i a -> a < next_address s.
Proof.
  intros A s i a W O. destruct (owner_has_cell W i a O) as [v V].
  destruct (Nat.lt_ge_cases a (next_address s)) as [L|L]; [exact L|].
  rewrite (fresh_addresses W a L) in V. discriminate.
Qed.

(* Destruction of an owner removes its heap cell, not a cell belonging to
   another object. Destruction of a moved-from slot releases nothing. *)
Definition drop {A} (s : memory A) i : memory A :=
  {| next_address := next_address s;
     cells := match slots s i with
       | Some (Some a) => update (cells s) a None | _ => cells s end;
     slots := update (slots s) i None |}.
Lemma drop_slot_same : forall A (s : memory A) i, slots (drop s i) i = None.
Proof. intros. simpl. apply update_same. Qed.
Lemma drop_slot_other : forall A (s : memory A) i j,
  j <> i -> slots (drop s i) j = slots s j.
Proof. intros. simpl. now apply update_other. Qed.
Lemma drop_owner_old : forall A (s : memory A) i j a,
  owns (drop s i) j a -> j <> i /\ owns s j a.
Proof.
  intros A s i j a O. unfold owns in *.
  destruct (Nat.eq_dec j i) as [E|E].
  - subst. rewrite drop_slot_same in O. discriminate.
  - split; [exact E|]. now rewrite drop_slot_other in O.
Qed.
Lemma drop_cell_other : forall A (s : memory A) i j a,
  memory_wf s -> j <> i -> owns s j a -> cells (drop s i) a = cells s a.
Proof.
  intros A s i j a W N O. simpl. destruct (slots s i) as [[b|]|] eqn:S; auto.
  apply update_other. intro E. subst b. apply N. exact (unique_owner W j i a O S).
Qed.
Lemma drop_cell_dead : forall A (s : memory A) i a,
  owns s i a -> cells (drop s i) a = None.
Proof. intros A s i a O. unfold owns in O. simpl. rewrite O. apply update_same. Qed.
Lemma drop_cell_old : forall A (s : memory A) i a x,
  cells (drop s i) a = Some x -> cells s a = Some x.
Proof.
  intros A s i a x E. simpl in E. destruct (slots s i) as [[b|]|]; auto.
  unfold update in E. destruct (Nat.eqb a b); [discriminate|exact E].
Qed.
Theorem drop_preserves_wf : forall A (s : memory A) i,
  memory_wf s -> memory_wf (drop s i).
Proof.
  intros A s i W. constructor.
  - intros a B. change (next_address s <= a) in B. simpl.
    destruct (slots s i) as [[b|]|].
    + unfold update. destruct (Nat.eqb a b); [reflexivity|exact (fresh_addresses W a B)].
    + exact (fresh_addresses W a B).
    + exact (fresh_addresses W a B).
  - intros j a O. apply drop_owner_old in O as [N O].
    rewrite (drop_cell_other _ _ _ _ _ W N O). exact (owner_has_cell W j a O).
  - intros a x E. pose proof (drop_cell_old _ _ _ _ _ E) as Old.
    destruct (cell_has_owner W a x Old) as [j O].
    assert (j <> i) as N.
    { intro Q. subst j. rewrite (drop_cell_dead _ _ _ _ O) in E. discriminate. }
    exists j. unfold owns in *. now rewrite drop_slot_other.
  - intros j k a O P. apply drop_owner_old in O as [_ O].
    apply drop_owner_old in P as [_ P]. exact (unique_owner W j k a O P).
Qed.
Theorem drop_preserves_other_value : forall A (s : memory A) i j,
  memory_wf s -> j <> i -> read_owned (drop s i) j = read_owned s j.
Proof.
  intros A s i j W N. unfold read_owned. rewrite drop_slot_other by exact N.
  destruct (slots s j) as [[a|]|] eqn:O; auto.
  apply drop_cell_other with (j := j); assumption.
Qed.

(* Successful allocation of a value constructs a fresh owner. The caller
   checks that the destination slot is not already alive. *)
Definition allocate {A} (s : memory A) i (x : A) : memory A :=
  {| next_address := S (next_address s);
     cells := update (cells s) (next_address s) (Some x);
     slots := update (slots s) i (Some (Some (next_address s))) |}.
Lemma allocate_owns : forall A (s : memory A) i x, owns (allocate s i x) i (next_address s).
Proof. intros. unfold owns. simpl. apply update_same. Qed.
Lemma allocate_reads : forall A (s : memory A) i x, read_owned (allocate s i x) i = Some x.
Proof. intros. unfold read_owned. simpl. now rewrite !update_same. Qed.
Lemma allocate_owner_other : forall A (s : memory A) i j a x,
  j <> i -> (owns (allocate s i x) j a <-> owns s j a).
Proof. intros. unfold owns. simpl. now rewrite update_other. Qed.
Lemma allocate_cell_other : forall A (s : memory A) i a x,
  a <> next_address s -> cells (allocate s i x) a = cells s a.
Proof. intros. simpl. now rewrite update_other. Qed.
Theorem allocate_preserves_wf : forall A (s : memory A) i x,
  memory_wf s -> slots s i = None -> memory_wf (allocate s i x).
Proof.
  intros A s i x W Empty. constructor.
  - intros a L. simpl in L. rewrite allocate_cell_other by lia.
    apply (fresh_addresses W). lia.
  - intros j a O. destruct (Nat.eq_dec j i) as [E|E].
    + subst j. pose proof (allocate_owns A s i x) as Q. unfold owns in *.
      rewrite Q in O. inversion O; subst a. exists x. simpl. apply update_same.
    + apply (proj1 (allocate_owner_other A s i j a x E)) in O.
      rewrite allocate_cell_other by (pose proof (owner_below_next A s j a W O); lia).
      exact (owner_has_cell W j a O).
  - intros a v V. destruct (Nat.eq_dec a (next_address s)) as [E|E].
    + subst a. exists i. apply allocate_owns.
    + rewrite allocate_cell_other in V by exact E. destruct (cell_has_owner W a v V) as [j O].
      assert (j <> i) as N by (intro N; subst j; unfold owns in O; rewrite Empty in O; discriminate).
      exists j. apply (proj2 (allocate_owner_other A s i j a x N)). exact O.
  - intros j k a J K. destruct (Nat.eq_dec j i) as [J'|J']; destruct (Nat.eq_dec k i) as [K'|K']; try congruence.
    + subst j. pose proof (allocate_owns A s i x) as Q. unfold owns in J,Q.
      rewrite Q in J. inversion J; subst a. apply (proj1 (allocate_owner_other A s i k (next_address s) x K')) in K.
      pose proof (owner_below_next A s k (next_address s) W K). lia.
    + subst k. pose proof (allocate_owns A s i x) as Q. unfold owns in K,Q.
      rewrite Q in K. inversion K; subst a. apply (proj1 (allocate_owner_other A s i j (next_address s) x J')) in J.
      pose proof (owner_below_next A s j (next_address s) W J). lia.
    + apply (proj1 (allocate_owner_other A s i j a x J')) in J. apply (proj1 (allocate_owner_other A s i k a x K')) in K.
      exact (unique_owner W j k a J K).
Qed.
Theorem allocate_preserves_other_value : forall A (s : memory A) i j x,
  memory_wf s -> j <> i -> read_owned (allocate s i x) j = read_owned s j.
Proof.
  intros A s i j x W N. unfold read_owned. simpl. rewrite update_other by exact N.
  destruct (slots s j) as [[a|]|] eqn:O; auto.
  apply update_other. pose proof (owner_below_next A s j a W O). lia.
Qed.

(* Transfer a pointer (possibly null), without cloning its pointee. Source
   and destination are distinct; destination is unoccupied. *)
Definition transfer {A} (s : memory A) src dst (p : option nat) : memory A :=
  {| next_address := next_address s; cells := cells s;
     slots := update (update (slots s) src (Some None)) dst (Some p) |}.
Lemma transfer_dst : forall A (s : memory A) src dst p,
  slots (transfer s src dst p) dst = Some p.
Proof. intros. simpl. apply update_same. Qed.
Lemma transfer_src : forall A (s : memory A) src dst p,
  src <> dst -> slots (transfer s src dst p) src = Some None.
Proof. intros. simpl. rewrite update_other by exact H. apply update_same. Qed.
Lemma transfer_other : forall A (s : memory A) src dst p j,
  j <> src -> j <> dst -> slots (transfer s src dst p) j = slots s j.
Proof. intros. simpl. now rewrite !update_other. Qed.
Lemma transfer_owner_origin : forall A (s : memory A) src dst p j a,
  src <> dst -> slots s src = Some p -> owns (transfer s src dst p) j a ->
  (j = dst /\ owns s src a) \/ (j <> src /\ j <> dst /\ owns s j a).
Proof.
  intros A s src dst p j a N O E. unfold owns in *.
  destruct (Nat.eq_dec j dst) as [D|D].
  - subst j. rewrite transfer_dst in E. injection E as P. subst p. left. auto.
  - destruct (Nat.eq_dec j src) as [S|S].
    + subst j. rewrite transfer_src in E by exact N. discriminate.
    + right. rewrite transfer_other in E by assumption. auto.
Qed.
Theorem transfer_preserves_wf : forall A (s : memory A) src dst p,
  memory_wf s -> src <> dst -> slots s src = Some p -> slots s dst = None ->
  memory_wf (transfer s src dst p).
Proof.
  intros A s src dst p W N O D. constructor.
  - simpl. exact (fresh_addresses W).
  - intros j a E. apply transfer_owner_origin in E; try assumption.
    destruct E as [[_ E]|[_ [_ E]]]; simpl; eapply owner_has_cell; eauto.
  - intros a x V. simpl in V. destruct (cell_has_owner W a x V) as [j J].
    destruct (Nat.eq_dec j src) as [S|S].
    + subst j. exists dst. unfold owns in *. rewrite O in J. injection J as P. subst p. apply transfer_dst.
    + assert (j <> dst) as K by (intro K; subst j; unfold owns in J; rewrite D in J; discriminate).
      exists j. unfold owns in *. now rewrite transfer_other.
  - intros j k a J K.
    apply transfer_owner_origin in J; try assumption. apply transfer_owner_origin in K; try assumption.
    destruct J as [[J Jown]|[Js [Jd Jown]]]; destruct K as [[K Kown]|[Ks [Kd Kown]]].
    + congruence.
    + exfalso. apply Ks. exact (unique_owner W k src a Kown Jown).
    + exfalso. apply Js. exact (unique_owner W j src a Jown Kown).
    + exact (unique_owner W j k a Jown Kown).
Qed.
Theorem transfer_reads : forall A (s : memory A) src dst p,
  slots s src = Some p -> read_owned (transfer s src dst p) dst = read_owned s src.
Proof. intros. unfold read_owned. rewrite transfer_dst, H. destruct p; reflexivity. Qed.
Theorem transfer_source_empty : forall A (s : memory A) src dst p,
  src <> dst -> read_owned (transfer s src dst p) src = None.
Proof. intros. unfold read_owned. rewrite transfer_src by exact H. reflexivity. Qed.

(* Semantics of the actual Box constructors and assignment operations. The
   allocation outcome is nondeterministic at the language level: callers may
   supply success or the exception that occurred before publishing the new
   pointer. This parameter is not a proof of allocator correctness. *)
Definition allocation_outcome := option exception_kind.
Definition box_make {A} dst (v : A) (failure : allocation_outcome) : computation (memory A) unit :=
  fun s => match slots s dst with
  | Some _ => Undefined
  | None => match failure with Some e => Raised s e | None => Returned (allocate s dst v) tt end
  end.
Definition box_copy {A} src dst (failure : allocation_outcome) : computation (memory A) unit :=
  fun s => match read_owned s src with
  | Some v => box_make dst v failure s | None => Undefined end.
Definition box_copy_assign {A} src dst (failure : allocation_outcome) : computation (memory A) unit :=
  fun s => match slots s src, slots s dst with
  | Some _, Some _ =>
      if Nat.eqb src dst then Returned s tt else
      match read_owned s src with
      | None => Undefined
      | Some v => match failure with Some e => Raised s e
          | None => Returned (allocate (drop s dst) dst v) tt end
      end
  | _, _ => Undefined
  end.
Definition box_move {A} src dst : computation (memory A) unit := fun s =>
  match slots s src, slots s dst with
  | Some p, None => if Nat.eqb src dst then Undefined else Returned (transfer s src dst p) tt
  | _, _ => Undefined
  end.
Definition box_move_assign {A} src dst : computation (memory A) unit := fun s =>
  match slots s src, slots s dst with
  | Some p, Some _ => if Nat.eqb src dst then Returned s tt
                     else Returned (transfer (drop s dst) src dst p) tt
  | _, _ => Undefined
  end.
Definition box_destroy {A} i : computation (memory A) unit := fun s =>
  match slots s i with Some _ => Returned (drop s i) tt | None => Undefined end.
Definition box_deref {A} i : computation (memory A) A := fun s =>
  match read_owned s i with Some x => Returned s x | None => Undefined end.
Definition box_arrow {A} i : computation (memory A) (option nat) := fun s =>
  match slots s i with Some p => Returned s p | None => Undefined end.
Definition box_equal {A} (eqb : A -> A -> bool) i j : computation (memory A) bool :=
  bind (box_deref i) (fun x => bind (box_deref j) (fun y => pure (eqb x y))).

Theorem box_make_wf : forall A (s t : memory A) i v f,
  memory_wf s -> box_make i v f s = Returned t tt -> memory_wf t.
Proof.
  intros A s t i v f W E. unfold box_make in E. destruct (slots s i) eqn:S; [discriminate|].
  destruct f; [discriminate|]. inversion E; subst t. now apply allocate_preserves_wf.
Qed.
Theorem box_copy_wf : forall A (s t : memory A) src dst f,
  memory_wf s -> box_copy src dst f s = Returned t tt -> memory_wf t.
Proof.
  intros A s t src dst f W E. unfold box_copy in E. destruct (read_owned s src); [|discriminate].
  eapply box_make_wf; eauto.
Qed.
Theorem box_copy_assign_wf : forall A (s t : memory A) src dst f,
  memory_wf s -> box_copy_assign src dst f s = Returned t tt -> memory_wf t.
Proof.
  intros A s t src dst f W E. unfold box_copy_assign in E.
  destruct (slots s src), (slots s dst); try discriminate.
  destruct (Nat.eqb src dst); [inversion E; subst; exact W|].
  destruct (read_owned s src); [|discriminate]. destruct f; [discriminate|].
  inversion E; subst t. apply allocate_preserves_wf; [now apply drop_preserves_wf|apply drop_slot_same].
Qed.
Theorem box_move_wf : forall A (s t : memory A) src dst,
  memory_wf s -> box_move src dst s = Returned t tt -> memory_wf t.
Proof.
  intros A s t src dst W E. unfold box_move in E.
  destruct (slots s src) as [p|] eqn:S; destruct (slots s dst) eqn:D; try discriminate.
  destruct (Nat.eqb src dst) eqn:N; [discriminate|]. apply Nat.eqb_neq in N.
  inversion E; subst t. eapply transfer_preserves_wf; eauto.
Qed.
Theorem box_move_assign_wf : forall A (s t : memory A) src dst,
  memory_wf s -> box_move_assign src dst s = Returned t tt -> memory_wf t.
Proof.
  intros A s t src dst W E. unfold box_move_assign in E.
  destruct (slots s src) as [p|] eqn:S; destruct (slots s dst) eqn:D; try discriminate.
  destruct (Nat.eqb src dst) eqn:N; [inversion E; subst; exact W|]. apply Nat.eqb_neq in N.
  inversion E; subst t. apply transfer_preserves_wf.
  - now apply drop_preserves_wf.
  - exact N.
  - now rewrite drop_slot_other.
  - apply drop_slot_same.
Qed.
Theorem box_destroy_wf : forall A (s t : memory A) i,
  memory_wf s -> box_destroy i s = Returned t tt -> memory_wf t.
Proof.
  intros A s t i W E. unfold box_destroy in E. destruct (slots s i); [|discriminate].
  inversion E; subst t. now apply drop_preserves_wf.
Qed.
Theorem copy_assign_exception_unchanged : forall A (s t : memory A) src dst f e,
  box_copy_assign src dst f s = Raised t e -> s = t.
Proof.
  intros A s t src dst f e E. unfold box_copy_assign in E.
  destruct (slots s src), (slots s dst); try discriminate.
  destruct (Nat.eqb src dst); [discriminate|]. destruct (read_owned s src); [|discriminate].
  destruct f; inversion E; reflexivity.
Qed.
Theorem copy_assign_self : forall A (s : memory A) i p f,
  slots s i = Some p -> box_copy_assign i i f s = Returned s tt.
Proof. intros. unfold box_copy_assign. now rewrite H, Nat.eqb_refl. Qed.
Theorem box_copy_value : forall A (s t : memory A) src dst f,
  memory_wf s -> box_copy src dst f s = Returned t tt ->
  read_owned t dst = read_owned s src /\ read_owned t src = read_owned s src.
Proof.
  intros A s t src dst f W E. unfold box_copy in E.
  destruct (read_owned s src) as [v|] eqn:R; [|discriminate].
  unfold box_make in E. destruct (slots s dst) eqn:D; [discriminate|].
  destruct f; [discriminate|]. inversion E; subst t. split.
  - apply allocate_reads.
  - assert (src <> dst) as N.
    { intro N. subst src. unfold read_owned in R. rewrite D in R. discriminate. }
    rewrite (allocate_preserves_other_value A s dst src v W N), R. reflexivity.
Qed.
Theorem box_copy_assign_value : forall A (s t : memory A) src dst f,
  memory_wf s -> box_copy_assign src dst f s = Returned t tt ->
  read_owned t dst = read_owned s src /\ read_owned t src = read_owned s src.
Proof.
  intros A s t src dst f W E. unfold box_copy_assign in E.
  destruct (slots s src) eqn:S, (slots s dst) eqn:D; try discriminate.
  destruct (Nat.eqb src dst) eqn:N.
  - apply Nat.eqb_eq in N. subst dst. inversion E; subst. auto.
  - apply Nat.eqb_neq in N. destruct (read_owned s src) as [v|] eqn:R; [|discriminate].
    destruct f; [discriminate|]. inversion E; subst t. split.
    + apply allocate_reads.
    + rewrite allocate_preserves_other_value by (auto using drop_preserves_wf).
      rewrite drop_preserves_other_value by assumption. exact R.
Qed.
Theorem box_move_value : forall A (s t : memory A) src dst,
  box_move src dst s = Returned t tt -> read_owned t dst = read_owned s src /\ read_owned t src = None.
Proof.
  intros A s t src dst E. unfold box_move in E.
  destruct (slots s src) as [p|] eqn:S; destruct (slots s dst); try discriminate.
  destruct (Nat.eqb src dst) eqn:N; [discriminate|]. apply Nat.eqb_neq in N.
  inversion E; subst t. split; [now apply transfer_reads|now apply transfer_source_empty].
Qed.
Theorem box_move_assign_value : forall A (s t : memory A) src dst,
  memory_wf s -> src <> dst -> box_move_assign src dst s = Returned t tt ->
  read_owned t dst = read_owned s src /\ read_owned t src = None.
Proof.
  intros A s t src dst W N E. unfold box_move_assign in E.
  destruct (slots s src) as [p|] eqn:S; destruct (slots s dst); try discriminate.
  assert (Nat.eqb src dst = false) as B by now apply Nat.eqb_neq. rewrite B in E. inversion E; subst t. split.
  - rewrite transfer_reads; [now apply drop_preserves_other_value|now rewrite drop_slot_other].
  - now apply transfer_source_empty.
Qed.
Theorem moved_from_deref_undefined : forall A (s : memory A) i,
  slots s i = Some None -> box_deref i s = Undefined.
Proof. intros. unfold box_deref, read_owned. now rewrite H. Qed.
Theorem moved_from_arrow_null : forall A (s : memory A) i,
  slots s i = Some None -> box_arrow i s = Returned s None.
Proof. intros. unfold box_arrow. now rewrite H. Qed.
Theorem box_equality_value : forall A (eqb : A -> A -> bool) (s t : memory A) i j b,
  box_equal eqb i j s = Returned t b ->
  exists x y, read_owned s i = Some x /\ read_owned s j = Some y /\ s = t /\ b = eqb x y.
Proof.
  intros A eqb s t i j b E. unfold box_equal, bind, box_deref, pure in E.
  destruct (read_owned s i) as [x|] eqn:X; [|discriminate].
  destruct (read_owned s j) as [y|] eqn:Y; [|discriminate].
  inversion E; subst. exists x,y. auto.
Qed.
Theorem box_equality_structural : forall A (eqb : A -> A -> bool),
  (forall x y, eqb x y = true <-> x = y) -> forall (s t : memory A) i j,
  box_equal eqb i j s = Returned t true ->
  exists x, read_owned s i = Some x /\ read_owned s j = Some x /\ s = t.
Proof.
  intros A eqb R s t i j E. apply box_equality_value in E as [x [y [X [Y [S B]]]]].
  symmetry in B. apply R in B. subst y. exists x. auto.
Qed.

(* Raw reference acquisition returns addresses, not copies of T. Any later
   access must re-establish lifetime. The checked Box wrapper in NativeBoxSource
   guards live empty slots; the raw nullable pointer operation models get_if. *)
Definition reference_to {A} i : computation (memory A) nat := fun s =>
  match slots s i with
  | Some (Some a) => match cells s a with Some _ => Returned s a | None => Undefined end
  | _ => Undefined
  end.
Definition dereference_pointer {A} (p : option nat) : computation (memory A) A := fun s =>
  match p with Some a => match cells s a with Some v => Returned s v | None => Undefined end
               | None => Undefined end.
Theorem reference_denotes_value : forall A (s t : memory A) i a,
  reference_to i s = Returned t a -> s = t /\ owns s i a /\
  exists v, read_owned s i = Some v /\ dereference_pointer (Some a) s = Returned s v.
Proof.
  intros A s t i a E. unfold reference_to in E.
  destruct (slots s i) as [[p|]|] eqn:O; try discriminate.
  destruct (cells s p) as [v|] eqn:V; [|discriminate]. inversion E; subst.
  split; [reflexivity|]. split; [exact O|]. exists v.
  unfold read_owned, dereference_pointer. rewrite O, V. auto.
Qed.
Theorem destroyed_pointer_undefined : forall A (s : memory A) i a,
  owns s i a -> dereference_pointer (Some a) (drop s i) = Undefined.
Proof. intros. unfold dereference_pointer. now rewrite (drop_cell_dead _ _ _ _ H). Qed.
