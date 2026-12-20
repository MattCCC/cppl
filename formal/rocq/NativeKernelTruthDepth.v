(* Only the prefix of well-shaped negations recurses through truth.
   Inspect that prefix in the caller's object. The bound is independent
   of both the Builder fuel and the cost of translating the final term. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import Syntax Linear NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelSizes.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint negation_count (t : term) : nat :=
  match t with Prim ONot _ _ [x] => S (negation_count x) | _ => 0 end.

Fixpoint count_in_object (v : value) : nat :=
  match v with
  | VObj _ [(_,VAlt 3 (VObj _ [(_,VEnum _ z); _; (_,VVec _ [x])]))] =>
      if Z.eqb z (Z.of_nat (op_number ONot)) then S (count_in_object x) else 0
  | _ => 0
  end.

Definition truth_height M a :=
  match a with
  | RVal v => S (count_in_object v)
  | RLoc p => match fetch M p with Some v => S (count_in_object v) | None => 0 end
  | RMove _ => 0
  end.

Lemma count_negations : forall t, count_in_object (enc_of_term t) = negation_count t.
Proof.
  apply term_ind'; intros; try reflexivity.
  rewrite enc_term_prim. destruct ts as [|x [|y ys]]; destruct o; try reflexivity.
  inversion H as [|? ? IH _]; subst. change (S (count_in_object (enc_of_term x)) = S (negation_count x)).
  now rewrite IH.
Qed.

Lemma live_truth_height : forall M a t, gives M a (enc_of_term t) ->
  truth_height M a = S (negation_count t).
Proof.
  intros M [v|p|p] t H; cbn [truth_height gives] in *; [now subst; rewrite count_negations |
    now rewrite H, count_negations | contradiction].
Qed.

Lemma negation_size : forall t, S (negation_count t) <= term_size t.
Proof.
  apply term_ind'; intros; try solve [cbn [negation_count term_size]; lia].
  destruct o; try solve [cbn [negation_count term_size]; lia].
  destruct ts as [|x [|y ys]]; try solve [cbn [negation_count term_size]; lia].
  inversion H. cbn [negation_count term_size fold_right]. lia.
Qed.

Theorem live_truth_bounds : forall M a t, gives M a (enc_of_term t) ->
  0 < truth_height M a /\ truth_height M a <= term_size t.
Proof.
  intros M a t H. rewrite (live_truth_height _ _ _ H). split; [lia | apply negation_size].
Qed.

Theorem strip_budget : forall t h,
  let '(u,k) := strip_not t h in
  negation_count u = 0 /\ term_size t = negation_count t + term_size u /\
  k = xorb (Nat.odd (negation_count t)) h.
Proof.
  intro t; induction t using term_ind'; intros; try solve [cbn [strip_not negation_count]; destruct h; repeat split; reflexivity].
  destruct o; try solve [cbn [strip_not negation_count]; destruct h; repeat split; reflexivity].
  destruct ts as [|x [|y ys]]; try solve [cbn [strip_not negation_count]; destruct h; repeat split; reflexivity].
  match goal with F : Forall _ [x] |- _ => inversion F as [|? ? IH _]; subst end. specialize (IH (negb h)).
  cbn [strip_not negation_count term_size fold_right].
  destruct (strip_not x (negb h)) as [u k]. destruct IH as (E & Size & ->).
  split; [exact E|]. split; [lia|].
  rewrite Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd _), h; reflexivity.
Qed.

(* Insufficient mathematical fuel produces no translated state, even
   for a literal whose only enclosing operations are negations. *)
Theorem truth_prefix_fuel : forall sig bodies G normal t h n St,
  Linear.truth sig bodies G normal n St t h =
    let '(u,k) := strip_not t h in
    Linear.truth sig bodies G normal (n - negation_count t) St u k.
Proof.
  intros sig bodies G normal. intro t; induction t using term_ind'; intros; try solve [cbn [strip_not negation_count]; rewrite Nat.sub_0_r; reflexivity].
  destruct o; try solve [cbn [strip_not negation_count]; rewrite Nat.sub_0_r; reflexivity].
  destruct ts as [|x [|y ys]]; try solve [cbn [strip_not negation_count]; rewrite Nat.sub_0_r; reflexivity].
  match goal with F : Forall _ [x] |- _ => inversion F as [|? ? IH _]; subst end. destruct n as [|n].
  - cbn [strip_not negation_count]. destruct (strip_not x (negb h)). reflexivity.
  - exact (IH (negb h) n St).
Qed.

Corollary truth_prefix_exhausted : forall sig bodies G normal t h n St,
  n <= negation_count t -> Linear.truth sig bodies G normal n St t h = None.
Proof.
  intros. rewrite truth_prefix_fuel. replace (n - negation_count t) with 0 by lia.
  destruct (strip_not t h). reflexivity.
Qed.

Corollary translated_height : forall sig bodies G normal M a t h n St S2,
  gives M a (enc_of_term t) -> Linear.truth sig bodies G normal n St t h = Some S2 ->
  truth_height M a <= n.
Proof.
  intros * Read Done. rewrite (live_truth_height _ _ _ Read).
  destruct (le_dec (S (negation_count t)) n); [assumption|].
  rewrite truth_prefix_exhausted in Done by lia. discriminate.
Qed.

Example two_negations : forall M w s x, truth_height M
  (RVal (enc_of_term (Prim ONot w s [Prim ONot w s [x]]))) = S (S (S (negation_count x))).
Proof. intros. apply live_truth_height with (t := Prim ONot w s [Prim ONot w s [x]]). reflexivity. Qed.

Example wrong_negation_arity : forall M w s x y,
  truth_height M (RVal (enc_of_term (Prim ONot w s [x;y]))) = 1.
Proof. reflexivity. Qed.

Example stale_condition : forall M p, fetch M p = None -> truth_height M (RLoc p) = 0.
Proof. intros. cbn [truth_height]. now rewrite H. Qed.
