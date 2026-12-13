(* Resource refusals for replay. The model still decides logical validity.
   The native certificate checker accumulates in input order, so testing only
   the final value would miss overflow followed by cancellation. *)
From Coq Require Import ZArith List Bool.
From CppL Require Import Certificate.
Import ListNotations.
Open Scope Z_scope.

Definition wide (z : Z) := (- (2 ^ 127) <=? z) && (z <? 2 ^ 127).
Definition split_word (z : Z) := (- (2 ^ 63) <=? z) && (z <? 2 ^ 63).
Definition bounded_form (c : constraint) :=
  wide (constant c) && forallb (fun p => wide (snd p)) (terms c).

(* The native loop checks each product and each addition, not just the
   sum of a whole constraint. In particular a repeated variable in a model
   row must not hide an overflowing intermediate by later cancellation. *)
Fixpoint bounded_add_terms (k : Z) (ts acc : list (nat * Z))
    : option (list (nat * Z)) :=
  match ts with
  | [] => Some acc
  | (v, a) :: rest =>
      let scaled := k * a in
      let next := add_coeff v scaled acc in
      if wide a && wide scaled && forallb (fun p => wide (snd p)) next
      then bounded_add_terms k rest next else None
  end.

Fixpoint bounded_sum (active : list constraint) (ms : list (nat * Z))
    (acc : constraint) : bool :=
  match ms with
  | [] => true
  | (i, k) :: rest =>
      match nth_error active i with
      | None => false
      | Some c =>
          match bounded_add_terms k (terms c) (terms acc) with
          | None => false
          | Some coeffs =>
              let next := {| terms := coeffs; constant := constant acc + k * constant c |} in
              wide k && wide (constant c) && wide (k * constant c) &&
              bounded_form next && bounded_sum active rest next
          end
      end
  end.

Fixpoint certificate_fits (s : system) (active : list constraint) (k : certificate) : bool :=
  match k with
  | FarkasSum ms => bounded_sum active ms {| terms := []; constant := 0 |}
  | IntegerSplit ts z low high =>
      let c := {| terms := ts; constant := z |} in
      let opposite := negate_plus_one c in
      split_word z && forallb (fun p => split_word (snd p)) ts &&
      bounded_form c && bounded_form opposite &&
      certificate_fits s (active ++ [c]) low &&
      certificate_fits s (active ++ [opposite]) high
  | DisjunctionCases i left_case right_case =>
      match nth_error (disjunctions s) i with
      | None => false
      | Some (a, b) => certificate_fits s (active ++ [a]) left_case &&
                       certificate_fits s (active ++ [b]) right_case
      end
  end.

(* The native default resource policy, not an additional logical rule. *)
Fixpoint certificate_nodes (k : certificate) : nat :=
  match k with
  | FarkasSum _ => 1%nat
  | IntegerSplit _ _ lo hi | DisjunctionCases _ lo hi =>
      S (Nat.add (certificate_nodes lo) (certificate_nodes hi))
  end.
Fixpoint certificate_depth (k : certificate) : nat :=
  match k with
  | FarkasSum _ => O
  | IntegerSplit _ _ lo hi | DisjunctionCases _ lo hi =>
      S (Nat.max (certificate_depth lo) (certificate_depth hi))
  end.
Definition certificate_budget (k : certificate) : bool :=
  Nat.leb (certificate_nodes k) 16384 && Nat.leb (certificate_depth k) 512.

Definition bounded_certificate (s : system) (k : certificate) :=
  (certificate_budget k && certificate_fits s (constraints s) k) && check_certificate s k.

Lemma bounded_certificate_checked : forall s k,
  bounded_certificate s k = true -> check_certificate s k = true.
Proof. intros s k H. apply andb_true_iff in H. exact (proj2 H). Qed.

(* The added restrictions are refusals only. They neither replace the
   certificate calculus nor let a bounded but invalid certificate through. *)
Theorem bounded_certificate_exact : forall s k,
  bounded_certificate s k = true <->
  certificate_budget k = true /\
  certificate_fits s (constraints s) k = true /\
  check_certificate s k = true.
Proof.
  intros s k. unfold bounded_certificate. repeat rewrite andb_true_iff. tauto.
Qed.

Lemma bounded_add_terms_preserves_width : forall k ts acc out,
  forallb (fun p => wide (snd p)) acc = true ->
  bounded_add_terms k ts acc = Some out ->
  forallb (fun p => wide (snd p)) out = true.
Proof.
  intros k ts. induction ts as [|[v a] rest IH]; intros acc out H E.
  - simpl in E. inversion E; subst. exact H.
  - cbn [bounded_add_terms] in E.
    destruct (wide a && wide (k * a) &&
      forallb (fun p => wide (snd p)) (add_coeff v (k * a) acc)) eqn:B;
      [|discriminate].
    apply andb_true_iff in B as [_ B]. eapply IH; eauto.
Qed.

Lemma bounded_add_terms_value : forall k ts acc out sg,
  bounded_add_terms k ts acc = Some out ->
  linear sg out = k * linear sg ts + linear sg acc.
Proof.
  intros k ts. induction ts as [|[v a] rest IH]; intros acc out sg E.
  - simpl in E. injection E as Q. subst out. change (linear sg acc = k * 0 + linear sg acc). ring.
  - cbn [bounded_add_terms] in E.
    destruct (wide a && wide (k * a) &&
      forallb (fun p => wide (snd p)) (add_coeff v (k * a) acc)); [|discriminate].
    rewrite (IH _ _ sg E), linear_add_coeff.
    change (k * linear sg rest + (k * a * sg v + linear sg acc) =
            k * (a * sg v + linear sg rest) + linear sg acc).
    ring.
Qed.

Theorem bounded_certificate_sound : forall s k,
  bounded_certificate s k = true -> forall sg,
  Forall (sat sg) (constraints s) ->
  (forall a b, In (a,b) (disjunctions s) -> sat sg a \/ sat sg b) -> False.
Proof.
  intros s k H. apply bounded_certificate_checked in H.
  exact (check_certificate_sound s k H).
Qed.
