From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeKernelLinear LinearCanonical.
Import ListNotations.
Local Open Scope Z_scope.

(* Compute the required output in one pass over the donor. Zero entries
   leave no live node on a successful empty-left subtraction. *)
Fixpoint negated_terms (D : list (nat*Z)) :=
  match D with
  | [] => []
  | (k,v) :: tail =>
      if v =? 0 then negated_terms tail else (k,-v) :: negated_terms tail
  end.

Lemma earlier_row : forall D k v R, Forall (fun row => (k < fst row)%nat) D ->
  subtract_rows D ((k,v)::R) = (k,v) :: subtract_rows D R.
Proof.
  induction D as [|[j z] tail IH];intros k v R After;[reflexivity|].
  apply Forall_cons_iff in After as [Later Rest].
  change (k < j)%nat in Later.
  change (subtract_rows tail (subtract_row j z ((k,v)::R)) =
    (k,v) :: subtract_rows tail (subtract_row j z R)).
  cbn [subtract_row]. rewrite (proj2 (Nat.ltb_lt _ _) Later).
  exact (IH _ _ _ Rest).
Qed.

Theorem negated_terms_exact : forall D, increasing D -> negated_terms D = subtract_rows D [].
Proof.
  induction D as [|[k v] tail IH];intros Order;[reflexivity|].
  apply StronglySorted_inv in Order as [Rest After].
  change ((if v =? 0 then negated_terms tail else (k,-v)::negated_terms tail) =
    subtract_rows tail (if v =? 0 then [] else [(k,-v)])).
  rewrite (IH Rest). destruct (v =? 0);[reflexivity|symmetry]. exact (earlier_row _ _ _ _ After).
Qed.

Theorem negative_keys : forall D,
  map fst (negated_terms D) = map fst (filter (fun row => negb (snd row =? 0)) D).
Proof.
  induction D as [|[k v] rest IH];[reflexivity|]. cbn [filter snd negated_terms].
  destruct (v =? 0);cbn [negb map fst];now rewrite IH.
Qed.

Theorem negative_size : forall D,
  length (negated_terms D) = length (filter (fun row => negb (snd row =? 0)) D).
Proof.
  intros D. pose proof (f_equal (@length nat) (negative_keys D)) as Eq.
  now rewrite !length_map in Eq.
Qed.
