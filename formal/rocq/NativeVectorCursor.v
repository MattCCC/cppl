(* Iterator operations over NativeContainers, including past-the-end
   invalidation. An element cursor reuses the already proved reference
   representation; a separate monotone boundary stamp records operations
   that invalidate end() without reallocating the vector. This is a
   represented-value STL contract, not an implementation of libc++. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.

Record tracked_vector (A : Type) := {
  tracked_values : vector_state A;
  tracked_boundary : nat
}.
Arguments tracked_values {A} _.
Arguments tracked_boundary {A} _.
Definition tracked_empty {A} id : tracked_vector A :=
  {| tracked_values := vector_empty id; tracked_boundary := 0 |}.
Definition tracked_wf {A} (v : tracked_vector A) := vector_wf (tracked_values v).
Definition tracked_size {A} (v : tracked_vector A) := vector_size (tracked_values v).
Definition tracked_replace {A} (v : tracked_vector A) (w : vector_state A) (invalidate : bool) :=
  {| tracked_values := w;
     tracked_boundary := if invalidate then S (tracked_boundary v) else tracked_boundary v |}.
Definition tracked_mutation {A} (op : computation (vector_state A) unit) (invalidate : vector_state A -> vector_state A -> bool)
    : computation (tracked_vector A) unit := fun v =>
  match op (tracked_values v) with
  | Returned w _ => Returned (tracked_replace v w (invalidate (tracked_values v) w)) tt
  | Raised w ex => Raised (tracked_replace v w false) ex
  | Undefined => Undefined | Terminated => Terminated end.
Definition tracked_push {A} (x : A) capacity failure :=
  tracked_mutation (vector_push x capacity failure) (fun _ _ => true).
Definition tracked_pop {A} : computation (tracked_vector A) unit :=
  tracked_mutation vector_pop (fun _ _ => true).
Definition tracked_clear {A} : computation (tracked_vector A) unit :=
  tracked_mutation vector_clear (fun _ _ => true).
Definition tracked_reserve {A} requested capacity failure : computation (tracked_vector A) unit :=
  tracked_mutation (vector_reserve requested capacity failure)
    (fun a b => negb (Nat.eqb (vector_epoch a) (vector_epoch b))).
Lemma tracked_mutation_wf : forall A op invalid (v w : tracked_vector A),
  (forall a b, vector_wf a -> op a = Returned b tt -> vector_wf b) ->
  tracked_wf v -> tracked_mutation op invalid v = Returned w tt -> tracked_wf w.
Proof.
  intros A op invalid v w H W E. unfold tracked_mutation in E.
  destruct (op (tracked_values v)) as [u []|u ex| |] eqn:O; try discriminate.
  inversion E; subst w. unfold tracked_wf, tracked_replace in *. simpl. eauto.
Qed.
Theorem tracked_push_wf : forall A (v w : tracked_vector A) x capacity failure,
  tracked_wf v -> tracked_push x capacity failure v = Returned w tt -> tracked_wf w.
Proof. intros. eapply tracked_mutation_wf; [intros; eapply vector_push_wf; eauto|eassumption|eassumption]. Qed.
Theorem tracked_pop_wf : forall A (v w : tracked_vector A),
  tracked_wf v -> tracked_pop v = Returned w tt -> tracked_wf w.
Proof. intros. eapply tracked_mutation_wf; [intros; eapply vector_pop_wf; eauto|eassumption|eassumption]. Qed.
Theorem tracked_clear_wf : forall A (v w : tracked_vector A),
  tracked_wf v -> tracked_clear v = Returned w tt -> tracked_wf w.
Proof. intros. eapply (tracked_mutation_wf _ vector_clear (fun _ _ => true)); [intros a b W E; exact (proj1 (vector_clear_wf _ _ _ E))|eassumption|eassumption]. Qed.
Theorem tracked_reserve_wf : forall A (v w : tracked_vector A) requested capacity failure,
  tracked_wf v -> tracked_reserve requested capacity failure v = Returned w tt -> tracked_wf w.
Proof. intros. eapply tracked_mutation_wf; [intros; eapply reserve_preserves_wf; eauto|eassumption|eassumption]. Qed.
Lemma tracked_boundary_advanced : forall A (v w : tracked_vector A) op,
  tracked_mutation op (fun _ _ => true) v = Returned w tt ->
  tracked_boundary w = S (tracked_boundary v).
Proof.
  intros A v w op E. unfold tracked_mutation in E.
  destruct (op (tracked_values v)) as [u []|u ex| |]; try discriminate.
  inversion E; reflexivity.
Qed.
Theorem tracked_push_exception_unchanged : forall A (v w : tracked_vector A) x capacity failure ex,
  tracked_push x capacity failure v = Raised w ex -> v = w.
Proof.
  intros A [values stamp] w x capacity failure ex E. unfold tracked_push, tracked_mutation in E.
  cbn [tracked_values] in E. destruct (vector_push x capacity failure values) as [u []|u raised| |] eqn:P; try discriminate.
  inversion E; subst w raised. apply vector_push_exception_unchanged in P. subst u. reflexivity.
Qed.

Inductive vector_cursor :=
| CursorElement : vector_reference -> vector_cursor
| CursorEnd : nat -> nat -> nat -> vector_cursor.
Definition tracked_end {A} (v : tracked_vector A) :=
  CursorEnd (vector_identity (tracked_values v)) (vector_epoch (tracked_values v)) (tracked_boundary v).
Definition cursor_at {A} (v : tracked_vector A) i : option vector_cursor :=
  match vector_borrow (tracked_values v) i with
  | Some r => Some (CursorElement r)
  | None => if Nat.eqb i (tracked_size v) then Some (tracked_end v) else None end.
Definition cursor_position {A} (v : tracked_vector A) (r : vector_cursor) : option nat :=
  match r with
  | CursorElement p => match vector_read_reference p (tracked_values v) with
      | Returned _ _ => Some (reference_index p) | _ => None end
  | CursorEnd owner epoch stamp =>
      if Nat.eqb owner (vector_identity (tracked_values v)) &&
         Nat.eqb epoch (vector_epoch (tracked_values v)) && Nat.eqb stamp (tracked_boundary v)
      then Some (tracked_size v) else None end.
Definition cursor_deref {A} (r : vector_cursor) : computation (tracked_vector A) A := fun v =>
  match r with
  | CursorEnd _ _ _ => Undefined
  | CursorElement p => match vector_read_reference p (tracked_values v) with
      | Returned _ x => Returned v x
      | Raised _ ex => Raised v ex
      | Undefined => Undefined | Terminated => Terminated end
  end.
Definition cursor_offset {A} (r : vector_cursor) (delta : Z) : computation (tracked_vector A) vector_cursor := fun v =>
  match cursor_position v r with
  | Some i => let j := (Z.of_nat i + delta)%Z in
      if (0 <=? j)%Z && (j <=? Z.of_nat (tracked_size v))%Z then
        match cursor_at v (Z.to_nat j) with Some r' => Returned v r' | None => Undefined end
      else Undefined
  | None => Undefined end.
Definition cursor_equal {A} (p q : vector_cursor) : computation (tracked_vector A) bool := fun v =>
  match cursor_position v p, cursor_position v q with
  | Some i, Some j => Returned v (Nat.eqb i j)
  | _,_ => Undefined end.
Definition cursor_difference {A} (ptrdiff_bits : Z) (p q : vector_cursor)
    : computation (tracked_vector A) Z := fun v =>
  match cursor_position v p, cursor_position v q with
  | Some i, Some j => let delta := (Z.of_nat i - Z.of_nat j)%Z in
      if (1 <=? ptrdiff_bits)%Z && (-(2^(ptrdiff_bits-1)) <=? delta)%Z &&
         (delta <? 2^(ptrdiff_bits-1))%Z then Returned v delta else Undefined
  | _,_ => Undefined end.

Theorem cursor_end_position : forall A (v : tracked_vector A),
  cursor_position v (tracked_end v) = Some (tracked_size v).
Proof. intros. unfold cursor_position, tracked_end. now rewrite !Nat.eqb_refl. Qed.
Theorem cursor_end_not_dereferenceable : forall A (v : tracked_vector A) owner epoch stamp,
  cursor_deref (CursorEnd owner epoch stamp) v = Undefined.
Proof. reflexivity. Qed.
Theorem cursor_end_invalidated : forall A (v w : tracked_vector A),
  tracked_boundary w <> tracked_boundary v -> cursor_position w (tracked_end v) = None.
Proof.
  intros A v w N. unfold cursor_position, tracked_end.
  assert (B : Nat.eqb (tracked_boundary v) (tracked_boundary w) = false) by (apply Nat.eqb_neq; congruence).
  now rewrite B, andb_false_r.
Qed.
Theorem cursor_end_after_push_invalid : forall A (v w : tracked_vector A) x capacity failure,
  tracked_push x capacity failure v = Returned w tt -> cursor_position w (tracked_end v) = None.
Proof. intros. apply cursor_end_invalidated. apply tracked_boundary_advanced in H. lia. Qed.
Theorem cursor_end_after_pop_invalid : forall A (v w : tracked_vector A),
  tracked_pop v = Returned w tt -> cursor_position w (tracked_end v) = None.
Proof. intros. apply cursor_end_invalidated. apply tracked_boundary_advanced in H. lia. Qed.
Theorem cursor_end_after_clear_invalid : forall A (v w : tracked_vector A),
  tracked_clear v = Returned w tt -> cursor_position w (tracked_end v) = None.
Proof. intros. apply cursor_end_invalidated. apply tracked_boundary_advanced in H. lia. Qed.
Theorem cursor_borrow_position : forall A (v : tracked_vector A) i r,
  cursor_at v i = Some r -> cursor_position v r = Some i.
Proof.
  intros A v i r E. unfold cursor_at in E.
  destruct (vector_borrow (tracked_values v) i) as [p|] eqn:B.
  - inversion E; subst r. unfold vector_borrow in B.
    destruct (nth_error (vector_entries (tracked_values v)) i) as [[stamp x]|] eqn:N; [|discriminate].
    pose proof B as P. inversion P; subst p. cbn [cursor_position reference_index].
    assert (R : vector_read_reference
      {| reference_vector := vector_identity (tracked_values v); reference_epoch := vector_epoch (tracked_values v);
         reference_index := i; reference_stamp := stamp |} (tracked_values v) = Returned (tracked_values v) x).
    { unfold vector_read_reference. simpl. now rewrite !Nat.eqb_refl, N, Nat.eqb_refl. }
    now rewrite R.
  - destruct (Nat.eqb i (tracked_size v)) eqn:I; [|discriminate].
    apply Nat.eqb_eq in I. inversion E; subst. apply cursor_end_position.
Qed.
Theorem cursor_at_exists : forall A (v : tracked_vector A) i,
  i <= tracked_size v -> exists r, cursor_at v i = Some r.
Proof.
  intros A v i B. unfold cursor_at, vector_borrow.
  destruct (nth_error (vector_entries (tracked_values v)) i) as [[stamp x]|] eqn:N; [eexists; reflexivity|].
  apply nth_error_None in N. change (tracked_size v <= i) in N.
  assert (I : Nat.eqb i (tracked_size v) = true) by (apply Nat.eqb_eq; lia).
  rewrite I. eexists. reflexivity.
Qed.
Theorem cursor_position_in_bounds : forall A (v : tracked_vector A) r i,
  cursor_position v r = Some i -> i <= tracked_size v.
Proof.
  intros A v [p|owner epoch stamp] i E; cbn [cursor_position] in E.
  - unfold vector_read_reference in E.
    destruct (Nat.eqb (reference_vector p) (vector_identity (tracked_values v)) &&
      Nat.eqb (reference_epoch p) (vector_epoch (tracked_values v))); [|discriminate].
    destruct (nth_error (vector_entries (tracked_values v)) (reference_index p)) as [[id x]|] eqn:N; [|discriminate].
    destruct (Nat.eqb id (reference_stamp p)); [|discriminate]. inversion E; subst i.
    assert (reference_index p < length (vector_entries (tracked_values v))) by (apply nth_error_Some; rewrite N; discriminate).
    unfold tracked_size, vector_size. lia.
  - destruct (Nat.eqb owner (vector_identity (tracked_values v)) &&
      Nat.eqb epoch (vector_epoch (tracked_values v)) && Nat.eqb stamp (tracked_boundary v)); [|discriminate].
    inversion E; lia.
Qed.
Theorem cursor_offset_exact : forall A (v w : tracked_vector A) p delta q,
  cursor_offset p delta v = Returned w q -> w = v /\
  exists i j, cursor_position v p = Some i /\ cursor_position v q = Some j /\
    Z.of_nat j = (Z.of_nat i + delta)%Z /\ j <= tracked_size v.
Proof.
  intros A v w p delta q E. unfold cursor_offset in E.
  destruct (cursor_position v p) as [i|] eqn:I; [|discriminate].
  destruct ((0 <=? Z.of_nat i + delta)%Z && (Z.of_nat i + delta <=? Z.of_nat (tracked_size v))%Z) eqn:B; [|discriminate].
  apply andb_true_iff in B as [B1 B2]. apply Z.leb_le in B1,B2.
  destruct (cursor_at v (Z.to_nat (Z.of_nat i + delta))) as [r|] eqn:R; [|discriminate].
  inversion E; subst w q. split; [reflexivity|]. exists i, (Z.to_nat (Z.of_nat i + delta)).
  split; [reflexivity|]. split; [now apply cursor_borrow_position in R|].
  split; [now rewrite Z2Nat.id|]. lia.
Qed.
Theorem cursor_offset_defined : forall A (v : tracked_vector A) p i delta,
  cursor_position v p = Some i -> (0 <= Z.of_nat i + delta <= Z.of_nat (tracked_size v))%Z ->
  exists q, cursor_offset p delta v = Returned v q.
Proof.
  intros A v p i delta I [Lo Hi]. unfold cursor_offset. rewrite I.
  assert (L : (0 <=? Z.of_nat i + delta)%Z = true) by (apply Z.leb_le; exact Lo).
  assert (H : (Z.of_nat i + delta <=? Z.of_nat (tracked_size v))%Z = true) by (apply Z.leb_le; exact Hi).
  rewrite L,H. cbn [andb]. destruct (cursor_at_exists A v (Z.to_nat (Z.of_nat i + delta)) ltac:(lia)) as [q Q].
  rewrite Q. eexists. reflexivity.
Qed.
Theorem cursor_difference_exact : forall A (v w : tracked_vector A) bits p q delta,
  cursor_difference bits p q v = Returned w delta -> w = v /\
  exists i j, cursor_position v p = Some i /\ cursor_position v q = Some j /\
  (delta = Z.of_nat i - Z.of_nat j /\ 1 <= bits /\ -(2^(bits-1)) <= delta < 2^(bits-1))%Z.
Proof.
  intros A v w bits p q delta E. unfold cursor_difference in E.
  destruct (cursor_position v p) as [i|] eqn:P; [|discriminate].
  destruct (cursor_position v q) as [j|] eqn:Q; [|discriminate].
  destruct ((1 <=? bits)%Z && (-(2^(bits-1)) <=? Z.of_nat i - Z.of_nat j)%Z &&
    (Z.of_nat i - Z.of_nat j <? 2^(bits-1))%Z) eqn:B; [|discriminate].
  inversion E; subst w delta. repeat rewrite andb_true_iff in B. destruct B as [[B1 B2] B3].
  apply Z.leb_le in B1,B2. apply Z.ltb_lt in B3. split; [reflexivity|].
  exists i,j. repeat split; assumption || reflexivity.
Qed.
Theorem cursor_equal_exact : forall A (v w : tracked_vector A) p q b,
  cursor_equal p q v = Returned w b -> w = v /\
  exists i j, cursor_position v p = Some i /\ cursor_position v q = Some j /\ (b = true <-> i = j).
Proof.
  intros A v w p q b E. unfold cursor_equal in E.
  destruct (cursor_position v p) as [i|] eqn:P; [|discriminate].
  destruct (cursor_position v q) as [j|] eqn:Q; [|discriminate].
  inversion E; subst. split; [reflexivity|]. exists i,j. split; [reflexivity|]. split; [reflexivity|apply Nat.eqb_eq].
Qed.

(* Non-owning spans retain a reference for each element.  Bounds, stale
   references and foreign containers are checked independently. This is
   conservative for empty spans: no dereference is ever permitted. *)
Record vector_span := { span_elements : list vector_reference }.
Fixpoint borrow_span {A} (v : vector_state A) start count : option (list vector_reference) :=
  match count with
  | O => Some []
  | S k => match vector_borrow v start with
      | Some r => option_map (cons r) (borrow_span v (S start) k)
      | None => None end
  end.
Definition make_span {A} (v : tracked_vector A) start count : option vector_span :=
  if start + count <=? tracked_size v then
    option_map (fun refs => {| span_elements := refs |}) (borrow_span (tracked_values v) start count)
  else None.
Definition span_read {A} (sp : vector_span) i : computation (tracked_vector A) A := fun v =>
  match nth_error (span_elements sp) i with
  | Some r => cursor_deref (CursorElement r) v
  | None => Undefined end.
Definition span_slice sp offset count : option vector_span :=
  if offset + count <=? length (span_elements sp) then
    Some {| span_elements := firstn count (skipn offset (span_elements sp)) |}
  else None.
Lemma borrow_span_length : forall A (v : vector_state A) count start refs,
  borrow_span v start count = Some refs -> length refs = count.
Proof.
  intros A v count. induction count as [|k IH]; intros start refs E; simpl in E.
  - inversion E; reflexivity.
  - destruct (vector_borrow v start) as [r|]; [|discriminate].
    destruct (borrow_span v (S start) k) as [tail|] eqn:T; [|discriminate].
    inversion E; subst. simpl. now rewrite (IH _ _ T).
Qed.
Theorem span_make_exact : forall A (v : tracked_vector A) start count sp,
  make_span v start count = Some sp -> start + count <= tracked_size v /\ length (span_elements sp) = count.
Proof.
  intros A v start count sp E. unfold make_span in E.
  destruct (start + count <=? tracked_size v) eqn:B; [|discriminate]. apply Nat.leb_le in B.
  destruct (borrow_span (tracked_values v) start count) as [refs|] eqn:R; [|discriminate].
  inversion E; subst. split; [exact B|]. cbn [span_elements]. eapply borrow_span_length; eauto.
Qed.
Theorem span_outside_undefined : forall A (v : tracked_vector A) sp i,
  length (span_elements sp) <= i -> span_read sp i v = Undefined.
Proof. intros. unfold span_read. apply nth_error_None in H. now rewrite H. Qed.
Theorem span_slice_exact : forall sp offset count sub,
  span_slice sp offset count = Some sub -> length (span_elements sub) = count.
Proof.
  intros sp offset count sub E. unfold span_slice in E.
  destruct (offset + count <=? length (span_elements sp)) eqn:B; [|discriminate]. apply Nat.leb_le in B.
  inversion E; subst. simpl. rewrite firstn_length, skipn_length. lia.
Qed.
