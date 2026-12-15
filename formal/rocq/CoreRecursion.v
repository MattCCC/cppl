(* C++L 1.2.0: structural recursion and sound induction obligations.
   These proof rules are parametric and do not assume that a native recursive
   function terminates unless the measure obligation has been discharged. *)
From Stdlib Require Import List Arith Lia Wf_nat.
Import ListNotations.

Definition descends (next previous : nat) : Prop := next < previous.

Theorem descent_well_founded : well_founded descends.
Proof. exact lt_wf. Qed.

Theorem measure_induction : forall (P : nat -> Prop),
    (forall n, (forall smaller, smaller < n -> P smaller) -> P n) ->
    forall n, P n.
Proof.
  intros P Step. apply (well_founded_induction lt_wf).
  exact Step.
Qed.

Section NaturalRecursion.
Context {A : Type}.
Variables (zero : A) (successor : nat -> A -> A).
Fixpoint fold_nat (n : nat) : A :=
  match n with 0 => zero | S k => successor k (fold_nat k) end.
Theorem fold_nat_zero : fold_nat 0 = zero.
Proof. reflexivity. Qed.
Theorem fold_nat_step : forall k, fold_nat (S k) = successor k (fold_nat k).
Proof. reflexivity. Qed.
Theorem fold_nat_unique : forall f : nat -> A,
    f 0 = zero ->
    (forall n, f (S n) = successor n (f n)) ->
    forall n, f n = fold_nat n.
Proof.
  intros f Base Step n. induction n as [|n IH].
  - exact Base.
  - rewrite Step, IH. reflexivity.
Qed.
End NaturalRecursion.

Section ListRecursion.
Context {A B : Type}.
Variables (base : B) (step : A -> B -> B).
Fixpoint fold_list (xs : list A) : B :=
  match xs with [] => base | x :: rest => step x (fold_list rest) end.
Theorem fold_list_nil : fold_list [] = base.
Proof. reflexivity. Qed.
Theorem fold_list_cons : forall x xs,
    fold_list (x :: xs) = step x (fold_list xs).
Proof. reflexivity. Qed.
Theorem fold_list_unique : forall f : list A -> B,
    f [] = base ->
    (forall x xs, f (x :: xs) = step x (f xs)) ->
    forall xs, f xs = fold_list xs.
Proof.
  intros f Base Step xs. induction xs as [|x xs IH].
  - exact Base.
  - rewrite Step, IH. reflexivity.
Qed.
End ListRecursion.

Section RecursiveFunctions.
Context {State Result : Type}.
Variable measure : State -> nat.
Variable Pre : State -> Prop.
Variable Post : State -> Result -> Prop.

(* A recursive call only becomes a checked call after a proof of strict
   descent. This is the proof-side API of a total recursive definition. *)
Definition allowed_call (current child : State) : Prop :=
  Pre child /\ measure child < measure current.
Definition correct_recursion (run : State -> Result) : Prop :=
  forall state, Pre state -> Post state (run state).
Theorem recursive_call_decreases : forall current child,
    allowed_call current child -> measure child < measure current.
Proof. intros current child [_ H]. exact H. Qed.
Theorem recursive_call_preserves_precondition : forall current child,
    allowed_call current child -> Pre child.
Proof. intros current child [H _]. exact H. Qed.

Theorem total_correctness_from_step : forall (run : State -> Result),
    (forall current,
      Pre current ->
      (forall child, allowed_call current child -> Post child (run child)) ->
      Post current (run current)) ->
    correct_recursion run.
Proof.
  intros run Step current Initial.
  (* Strong induction is on the concrete measure, not on source syntax. *)
  assert (Strong : forall bound state,
      measure state = bound -> Pre state -> Post state (run state)).
  { intro bound. induction bound as [bound IH] using lt_wf_ind.
    intros state Eq PreState.
    apply Step; [exact PreState|].
    intros child [ChildPre Strict].
    apply (IH (measure child)); [lia|reflexivity|exact ChildPre]. }
  eapply Strong; [reflexivity|assumption].
Qed.
End RecursiveFunctions.

(* A lexicographic measure on pairs of naturals supplies a strictly decreasing
   natural ranking only for a bounded second component. An unbounded pair is
   handled by well-founded lexicographic induction, not by naive addition. *)
Inductive lex_decreases : (nat * nat) -> (nat * nat) -> Prop :=
| lex_first : forall a b c d, a < c -> lex_decreases (a,b) (c,d)
| lex_second : forall a b d, b < d -> lex_decreases (a,b) (a,d).

Theorem lex_decreases_irreflexive : forall p, ~ lex_decreases p p.
Proof.
  intros [a b] H. inversion H; subst; lia.
Qed.

Theorem lex_decreases_transitive : forall a b c,
    lex_decreases a b -> lex_decreases b c -> lex_decreases a c.
Proof.
  intros [a1 a2] [b1 b2] [c1 c2] AB BC.
  inversion AB; subst; inversion BC; subst.
  - apply lex_first. lia.
  - apply lex_first. lia.
  - apply lex_first. lia.
  - apply lex_second. lia.
Qed.
