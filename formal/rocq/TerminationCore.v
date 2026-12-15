(* C++L 1.2.0: the well-founded foundation for decreasing measures.

   Function contracts are allowed to claim total correctness only when every
   possible recursive call and loop iteration reduces a well-founded measure.
   No bounded search, time limit, or compiler heuristic is a proof of
   termination.  A failed comparison means no termination certificate.

   The existing C++ producer proves concrete call-site descent with the core
   kernel.  These theorems establish the sound mathematical principles for
   interpreting such certificates, not correspondence of that producer. *)
From Stdlib Require Import Arith.Wf_nat List Lia.
Import ListNotations.

Section Measures.
Variable state : Type.
Variable measure : state -> nat.

Definition descends (next current : state) : Prop :=
  measure next < measure current.

Theorem descending_measure_well_founded : well_founded descends.
Proof.
  unfold descends. exact (well_founded_ltof state measure).
Qed.

Theorem no_infinite_repetition : forall current,
  ~ descends current current.
Proof. unfold descends. intros; lia. Qed.

Theorem descent_transitive : forall a b c,
  descends a b -> descends b c -> descends a c.
Proof. unfold descends. intros; lia. Qed.

End Measures.

(* The sum ranking for a fixed-size vector of natural measures provides a
   simple single-number encoding where every component decreases or remains
   fixed, and at least one decreases.  Lexicographic descent is represented
   separately so a later component may increase when an earlier decreases. *)
Fixpoint vector_sum (xs : list nat) : nat :=
  match xs with [] => 0 | x :: tail => x + vector_sum tail end.

Inductive componentwise : list nat -> list nat -> Prop :=
| BothEmpty : componentwise [] []
| BothLess : forall x y xs ys,
    x <= y -> componentwise xs ys -> componentwise (x :: xs) (y :: ys).

Lemma componentwise_sum : forall xs ys,
  componentwise xs ys -> vector_sum xs <= vector_sum ys.
Proof.
  intros xs ys H. induction H; simpl; lia.
Qed.

Definition strict_componentwise (xs ys : list nat) : Prop :=
  componentwise xs ys /\ vector_sum xs < vector_sum ys.

Theorem strict_componentwise_wf :
  well_founded strict_componentwise.
Proof.
  intro xs.
  pose proof (well_founded_ltof (list nat) vector_sum xs) as WF.
  induction WF as [x _ IH].
  constructor.
  intros y [_ Descent].
  apply IH. exact Descent.
Qed.

(* A lexicographic measure must not be reduced to the sum: (0,100) is below
   (1,0) lexicographically even though its sum is greater.  For the two-field
   case, use an inductive relation that exposes the two independently checked
   obligations; `lex2_fst` accepts a decrease of the leading measure only,
   `lex2_snd` an unchanged leading measure and a smaller second measure. *)
Inductive lex2 : (nat * nat) -> (nat * nat) -> Prop :=
| lex2_fst : forall a b c d, a < c -> lex2 (a,b) (c,d)
| lex2_snd : forall a b d, b < d -> lex2 (a,b) (a,d).

Lemma lex2_irreflexive : forall p, ~ lex2 p p.
Proof.
  intros [a b] H. inversion H; subst; lia.
Qed.

Lemma lex2_transitive : forall a b c,
  lex2 a b -> lex2 b c -> lex2 a c.
Proof.
  intros [a1 a2] [b1 b2] [c1 c2] AB BC.
  inversion AB; inversion BC; subst;
    first [apply lex2_fst; lia | apply lex2_snd; lia].
Qed.

(* This well-foundedness argument does not assign a finite numeric budget to
   the secondary component.  It descends on the primary natural, and inside
   each primary value on the secondary natural, exactly the two lex rules. *)
Theorem lex2_well_founded : well_founded lex2.
Proof.
  assert (Inner : forall n m, Acc lex2 (n,m)).
  { intros n.
    induction n as [n IH] using lt_wf_ind.
    intro m.
    induction m as [m IHm] using lt_wf_ind.
    constructor.
    intros [a b] Hstep.
    inversion Hstep; subst.
    - apply IH. assumption.
    - apply IHm. assumption.
  }
  intros [n m]. apply Inner.
Qed.

(* The absence of cycles follows without any assumption about the
   implementation's control-flow graph or machine integer widths. *)
Theorem lex2_not_both_directions : forall a b,
  lex2 a b -> ~ lex2 b a.
Proof.
  intros a b AB BA.
  pose proof (lex2_transitive a b a AB BA) as Self.
  now apply (lex2_irreflexive a).
Qed.
(* Native descent supports tuples of arbitrary finite arity. The relation is
   indexed by that arity, so unequal-size or empty tuples cannot give a step. *)
Fixpoint ranking_tuple (arity : nat) : Type :=
  match arity with O => unit | S n => (nat * ranking_tuple n)%type end.
Fixpoint tuple_below (arity : nat) : ranking_tuple arity -> ranking_tuple arity -> Prop :=
  match arity as n return ranking_tuple n -> ranking_tuple n -> Prop with
  | O => fun _ _ => False
  | S n => fun x y => fst x < fst y \/ (fst x = fst y /\ tuple_below n (snd x) (snd y))
  end.
Theorem tuple_below_wf : forall arity, well_founded (tuple_below arity).
Proof.
  induction arity as [|n IH].
  - intro x. constructor. intros y H. contradiction.
  - assert (A : forall a tail, Acc (tuple_below (S n)) (a,tail)).
    { intro a. induction a as [a IHa] using lt_wf_ind.
      intro tail. induction (IH tail) as [tail _ IHtail].
      constructor. intros [b rest] Step. simpl in Step.
      destruct Step as [Less|[Same Smaller]].
      - apply IHa. exact Less.
      - subst b. apply IHtail. exact Smaller. }
    intros [a tail]. apply A.
Qed.
Theorem tuple_below_irreflexive : forall n (x : ranking_tuple n), ~ tuple_below n x x.
Proof.
  induction n as [|n IH]; intros x H; [exact H|].
  destruct x as [a rest]. simpl in H. destruct H as [L|[_ R]]; [lia|exact (IH rest R)].
Qed.
Theorem tuple_below_transitive : forall n (a b c : ranking_tuple n),
  tuple_below n a b -> tuple_below n b c -> tuple_below n a c.
Proof.
  induction n as [|n IH]; intros a b c AB BC; [exact AB|].
  destruct a as [a x], b as [b y], c as [c z]. simpl in *.
  destruct AB as [AB|[E AB]], BC as [BC|[F BC]];
    try (left; lia).
  right. split; [lia|eapply IH; eauto].
Qed.
