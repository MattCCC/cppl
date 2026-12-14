(* Resource refusals for replay. The model still decides logical validity.
   The native certificate checker accumulates in input order, so testing only
   the final value would miss overflow followed by cancellation. *)
From Stdlib Require Import ZArith List Bool.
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
  Nat.leb (certificate_nodes k) (Z.to_nat 16384) && Nat.leb (certificate_depth k) 512.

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

(* Bounds on the canonical replay vocabulary. This is a restriction on the
   existing model, not an implementation of native type admission, reduction,
   term order or the arithmetic builder. M7 owns those execution relations. *)
From Stdlib Require Import String.
From CppL Require Import Syntax Checker EvidenceArguments.

Fixpoint replay_type_nodes (fuel : nat) (T : ty) {struct fuel} : nat :=
  match fuel with
  | O => 4097%nat
  | S n =>
      match T with
      | TInt _ _ | TFloat _ => 1%nat
      | TIndexed U _ => S (replay_type_nodes n U)
      | TValue _ ts => S (fold_right (fun U acc => Nat.add (replay_type_nodes n U) acc) O ts)
      end
  end.

Fixpoint replay_type_shape (fuel : nat) (T : ty) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match T with
      | TInt _ _ | TFloat _ => true
      | TIndexed U _ => replay_type_shape n U
      | TValue name ts =>
          Nat.ltb 0 (String.length name) && Nat.leb (String.length name) 4096 &&
          Nat.leb (List.length ts) 256 && forallb (replay_type_shape n) ts
      end
  end.

Definition replay_type_budget (T : ty) : bool :=
  replay_type_shape 65 T && Nat.leb (replay_type_nodes 65 T) 4096.

Fixpoint replay_term_shape (fuel : nat) (t : term) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match t with
      | Var _ | Lit _ _ _ | FLit _ _ => true
      | Call _ ts | Prim _ _ _ ts => forallb (replay_term_shape n) ts
      | Proj T _ u => replay_type_budget T && replay_term_shape n u
      | Elem T u i => replay_type_budget T && replay_term_shape n u && replay_term_shape n i
      | FPrim _ T ts => replay_type_budget T && forallb (replay_term_shape n) ts
      end
  end.
Definition replay_term_budget := replay_term_shape 513.

Fixpoint replay_prop_shape (fuel : nat) (P : prop) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match P with
      | PEq T a b => replay_type_budget T && replay_term_budget a && replay_term_budget b
      | PAll T Q | PEx T Q => replay_type_budget T && replay_prop_shape n Q
      | PImp A B | PAnd A B | POr A B => replay_prop_shape n A && replay_prop_shape n B
      | PFalse => true
      end
  end.
Definition replay_prop_budget := replay_prop_shape 513.

Fixpoint replay_evidence_shape (fuel : nat) (e : evid certificate) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
      match e with
      | ERefl | EHyp _ => true
      | EAllI T a => replay_type_budget T && replay_evidence_shape n a
      | EAllE P a t => replay_prop_budget P && replay_term_budget t && replay_evidence_shape n a
      | EImpI P a | EAndE P a _ => replay_prop_budget P && replay_evidence_shape n a
      | EImpE P a b | EExE P a b => replay_prop_budget P && replay_evidence_shape n a && replay_evidence_shape n b
      | EEqE T x y P a b => replay_type_budget T && replay_term_budget x && replay_term_budget y &&
          replay_prop_budget P && replay_evidence_shape n a && replay_evidence_shape n b
      | ECond T c x y P a b => replay_type_budget T && replay_term_budget c && replay_term_budget x &&
          replay_term_budget y && replay_prop_budget P && replay_evidence_shape n a && replay_evidence_shape n b
      | ELin fs _ =>
          forallb (fun pe => replay_prop_budget (fst pe) && replay_evidence_shape n (snd pe)) fs
      | EAndI a b => replay_evidence_shape n a && replay_evidence_shape n b
      | EOrI a _ | EFalseE a => replay_evidence_shape n a
      | EOrE P a b c => replay_prop_budget P && replay_evidence_shape n a &&
          replay_evidence_shape n b && replay_evidence_shape n c
      | EInd T a b => replay_type_budget T && replay_evidence_shape n a && replay_evidence_shape n b
      | EExI T t P a => replay_type_budget T && replay_term_budget t &&
          replay_prop_budget P && replay_evidence_shape n a
      | EFloat _ ts | EInt _ ts => forallb replay_type_budget ts
      end
  end.
Definition replay_evidence_budget := replay_evidence_shape 513.

Theorem replay_type_budget_bounds : forall T,
  replay_type_budget T = true ->
  replay_type_shape 65 T = true /\ (replay_type_nodes 65 T <= 4096)%nat.
Proof.
  intro T. unfold replay_type_budget.
  generalize (replay_type_nodes 65 T) (replay_type_shape 65 T).
  intros nodes shape H. apply andb_true_iff in H as [A B].
  split; [exact A|now apply Nat.leb_le].
Qed.

Theorem replay_nominal_budget_bounds : forall name ts,
  replay_type_budget (TValue name ts) = true ->
  (0 < String.length name <= 4096)%nat /\ (List.length ts <= 256)%nat.
Proof.
  intros name ts H. apply replay_type_budget_bounds in H as [H _].
  remember 65%nat as fuel eqn:F in H. clear F. destruct fuel; [discriminate|].
  cbn [replay_type_shape] in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[A B] C] _].
  apply Nat.ltb_lt in A. apply Nat.leb_le in B. apply Nat.leb_le in C.
  exact (conj (conj A B) C).
Qed.

(* Guard every generated row, not only rows named by a certificate. In the
   abstract builder a row can repeat a variable; check its accumulated
   coefficients in list order as well as each raw coefficient. This does not
   assert correspondence of the builder's internal computations to C++. *)
Definition replay_row_budget (c : constraint) : bool :=
  bounded_form c &&
  match bounded_add_terms 1 (terms c) [] with Some _ => true | None => false end.
Definition replay_system_budget (s : system) : bool :=
  forallb replay_row_budget (constraints s) &&
  forallb (fun d => replay_row_budget (fst d) && replay_row_budget (snd d)) (disjunctions s).

Theorem replay_system_rows_bounded : forall s c,
  replay_system_budget s = true -> In c (constraints s) -> bounded_form c = true.
Proof.
  intros s c H M. unfold replay_system_budget in H. apply andb_true_iff in H as [H _].
  rewrite forallb_forall in H. specialize (H c M). unfold replay_row_budget in H.
  apply andb_true_iff in H. tauto.
Qed.

Theorem replay_system_disjunctions_bounded : forall s a b,
  replay_system_budget s = true -> In (a,b) (disjunctions s) ->
  bounded_form a = true /\ bounded_form b = true.
Proof.
  intros s a b H M. unfold replay_system_budget in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. specialize (H (a,b) M). simpl in H.
  apply andb_true_iff in H as [A B]. unfold replay_row_budget in A, B.
  apply andb_true_iff in A as [A _]. apply andb_true_iff in B as [B _]. auto.
Qed.
