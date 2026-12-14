(* The native checker stores its binders and assumptions outermost first.
   The logical checker uses the reverse order. These contracts relate actual
   push/pop and index operations of the vector model to that logical view. *)
From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import Syntax Checker Certificate NativeExecution NativeContainers CheckedSubstitution.
From CppL Require Import EvidenceArguments.
Import ListNotations.
Local Open Scope nat_scope.

Definition stack_view {A} (v : vector_state A) : list A := rev (vector_values v).
Lemma vector_size_values : forall A (v : vector_state A), vector_size v = length (vector_values v).
Proof. intros. unfold vector_size, vector_values. now rewrite map_length. Qed.
Lemma reverse_lookup : forall A (xs : list A) k,
  k < length xs -> nth_error (rev xs) k = nth_error xs (length xs - S k).
Proof.
  intros A xs. induction xs as [|x xs IH]; intros k L; [simpl in L; lia|].
  simpl in L. change (nth_error (rev xs ++ [x]) k = nth_error (x::xs) (S (length xs)-S k)).
  destruct (Nat.eq_dec k (length xs)) as [E|N].
  - subst k. rewrite nth_error_app2 by (rewrite rev_length; lia). rewrite rev_length.
    replace (length xs-length xs) with 0 by lia.
    replace (S (length xs)-S (length xs)) with 0 by lia. reflexivity.
  - assert (B : k < length xs) by lia. rewrite nth_error_app1 by (rewrite rev_length; lia).
    rewrite IH by exact B. replace (S (length xs)-S k) with (S (length xs-S k)) by lia. reflexivity.
Qed.
Lemma vector_subscript_value : forall A (v w : vector_state A) i x,
  vector_subscript i v = Returned w x -> w = v /\ nth_error (vector_values v) i = Some x.
Proof.
  intros A v w i x E. unfold vector_subscript in E.
  destruct (nth_error (vector_entries v) i) as [[stamp a]|] eqn:N; [|discriminate].
  inversion E; subst. split; [reflexivity|]. unfold vector_values. rewrite nth_error_map, N. reflexivity.
Qed.
Lemma stack_removelast_snoc : forall A (xs : list A) x, removelast (xs ++ [x]) = xs.
Proof.
  intros A xs. induction xs as [|a xs IH]; intros x; [reflexivity|].
  destruct xs as [|b xs]; [reflexivity|]. simpl. f_equal. apply IH.
Qed.
Definition stack_lookup {A} k : computation (vector_state A) A := fun v =>
  if k <? vector_size v then vector_subscript (vector_size v - 1 - k) v else Undefined.
Theorem stack_lookup_refines : forall A (v w : vector_state A) k x,
  stack_lookup k v = Returned w x -> w = v /\ nth_error (stack_view v) k = Some x.
Proof.
  intros A v w k x E. unfold stack_lookup in E. destruct (k <? vector_size v) eqn:B; [|discriminate].
  apply Nat.ltb_lt in B. apply vector_subscript_value in E as [W N]. split; [exact W|].
  rewrite vector_size_values in B,N. unfold stack_view. rewrite reverse_lookup by exact B.
  replace (length (vector_values v)-S k) with (length (vector_values v)-1-k) by lia. exact N.
Qed.
Theorem stack_push_refines : forall A (v w : vector_state A) x cap fail,
  vector_push x cap fail v = Returned w tt -> stack_view w = x :: stack_view v.
Proof. intros. unfold stack_view. rewrite (vector_push_values _ _ _ _ _ _ H), rev_app_distr. reflexivity. Qed.
Theorem stack_pop_refines : forall A (v w : vector_state A) x xs,
  stack_view v = x::xs -> vector_pop v = Returned w tt -> stack_view w = xs.
Proof.
  intros A v w x xs V E. unfold stack_view in *. rewrite (vector_pop_values _ _ _ E).
  assert (K : vector_values v = rev xs ++ [x]).
  { apply (f_equal (@rev A)) in V. rewrite rev_involutive in V. exact V. }
  rewrite K, stack_removelast_snoc, rev_involutive. reflexivity.
Qed.
(* A hypothesis read uses the distance from its introduction's binder count;
   both subtraction and the conversion to uint32_t must be representable. *)
Definition stack_hypothesis (maximum : nat) (locals : vector_state ty) k
  : computation (vector_state (prop*nat)) prop := fun assumptions =>
  match stack_lookup k assumptions with
  | Returned after (P,n) =>
      if (n <=? vector_size locals) && (vector_size locals-n <? maximum) then
        match checked_pshift maximum (vector_size locals-n) 0 P with
        | Some R => Returned after R | None => Raised after SubstitutionFailure end
      else Raised after SubstitutionFailure
  | Raised after e => Raised after e | Undefined => Undefined | Terminated => Terminated
  end.
Theorem stack_hypothesis_refines : forall m locals H H' k R,
  stack_hypothesis m locals k H = Returned H' R ->
  H'=H /\ exists A n, nth_error (stack_view H) k = Some (A,n) /\
    n <= length (stack_view locals) /\ R = pshift (length (stack_view locals)-n) 0 A.
Proof.
  intros m locals H H' k R E. unfold stack_hypothesis in E.
  destruct (stack_lookup k H) as [after [P n]|after e| |] eqn:L; try discriminate.
  destruct ((n <=? vector_size locals) && (vector_size locals-n <? m)) eqn:B; [|discriminate].
  destruct (checked_pshift m (vector_size locals-n) 0 P) as [Q|] eqn:S; [|discriminate].
  inversion E; subst H' Q. apply stack_lookup_refines in L as [W N]. split; [exact W|].
  exists P,n. split; [exact N|]. apply andb_true_iff in B as [B _]. apply Nat.leb_le in B.
  apply checked_pshift_refines in S.
  assert (Len : length (stack_view locals) = vector_size locals).
  { unfold stack_view. rewrite rev_length. symmetry. apply vector_size_values. }
  rewrite Len. split; assumption.
Qed.
Corollary stack_hypothesis_chk : forall sig nf lin m locals H H' k P R,
  stack_hypothesis m locals k H = Returned H' R -> prop_eqb R P = true ->
  chk sig nf certificate lin (stack_view locals) (stack_view H) P (EHyp k) = true.
Proof.
  intros sig nf lin m locals H H' k P R E Eq.
  apply stack_hypothesis_refines in E as [_ [A [n [N [_ Shift]]]]]. subst R.
  cbn [chk]. now rewrite N.
Qed.
