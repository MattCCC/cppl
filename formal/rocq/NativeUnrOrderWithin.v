(* The order of a group with an operand that is moved from, with a bound on the
   nesting of the calls (NativeUnrOrder). Of such a group at most one operand
   does something; the others come to their values in no step. So whatever order
   the pick names, the calls that wait are those of that one operand, and the
   group nests no deeper than its parts do.

   That an operand which rests has the value it started with, and that every
   order is the operations of the one that works, is NativeUnrOrder's and is
   used as it stands: neither depends on a bound. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeUnrMachine NativeUnrRealize NativeUnrOrder NativeUnrNesting
  NativeUnrWithin.
From CppL Require NativeUnrLibrary NativeUnrSource.
Import ListNotations NativeUnrNesting.Walk.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Section Agree.
Variable platform_ : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable near : nat.
Variable w : nat.
Local Abbreviation realizes := (realizes_in platform_ enter open near w).
Local Abbreviation reaches := (reaches_in platform_ enter open w).

Lemma reaches_lower : forall A (o o' : option (outcome state A)) p s, lower o o' -> reaches o' p s -> reaches o p s.
Proof. intros A o o' p s Lw R. destruct o as [[t a|t e| |]|]; cbn [lower] in Lw; try exact I; subst o'; exact R. Qed.

(* Whatever order the pick names. *)
Theorem realizes_any_order : forall A c (us : list operand) (vs : list L.operand),
  Forall2 (fun u v => realizes (acting c u) (L.act v)) us vs -> Forall L.settled vs -> L.working vs <= 1 -> vs <> [] ->
  forall (k : list rv -> exec A) k', (forall rs, List.length us = List.length rs -> realizes (k rs) (k' rs)) ->
  forall n, realizes (in_turn c us k) (L.in_any_order n vs k').
Proof.
  intros A c us vs F St W Ne k k' K n.
  destruct (one_works vs W Ne St) as (pre' & v & post' & rpre & rpost & -> & Gp & Gq).
  apply Forall2_app_inv_r in F as (pre & rest & Fp & Fr & ->). inversion Fr as [|u v0 post post0 Mu Fq]; subst.
  assert (Lp : forall (xs : list operand) (ys : list L.operand) rs,
    Forall2 (fun u v => realizes (acting c u) (L.act v)) xs ys -> Forall2 gives ys rs -> Forall2 (returns near c) xs rs).
  { intros xs ys rs Fx. revert rs. induction Fx as [|x y xs ys M Fx IH]; intros rs G; inversion G; subst; constructor.
    - intros s. apply (rest_returns _ _ _ _ _ _ _ (realizes_bounded _ _ _ _ _ _ _ _ M)). assumption.
    - apply IH. assumption. }
  destruct (each_arranged A pre' v post' rpre rpost (ordered (List.length (pre' ++ v :: post')) n (indexed 0 (pre' ++ v :: post'))) Gp Gq
    (ordered_perm _ _ _ _ (indexed_length _ _ _)) k') as (H & H1 & H2).
  intros s. apply (reaches_lower _ _ (chain (acting c u) (fun a => k (rpre ++ a :: rpost)) near s)).
  { apply in_turn_one_works; [exact (Lp _ _ _ Fp Gp) | exact (Lp _ _ _ Fq Gq)]. }
  unfold chain. specialize (Mu s). destruct (acting c u near s) as [[t a|t e| |]|]; try exact I.
  - assert (Len : List.length (pre ++ u :: post) = List.length (rpre ++ a :: rpost)).
    { rewrite !length_app. cbn [List.length]. rewrite (Forall2_length Fp), (Forall2_length Gp), (Forall2_length Fq), (Forall2_length Gq).
      reflexivity. }
    pose proof (K _ Len t) as Fk. destruct (k (rpre ++ a :: rpost) near t) as [[x b|x e| |]|]; try exact I;
      intros c0 K0; unfold L.in_any_order; rewrite H1.
    + eapply stays_trans; [exact (Mu (H c0) K0)|]. rewrite H2. exact (Fk c0 K0).
    + eapply within_before; [apply paid_lasting | exact (Mu (H c0) K0) |]. rewrite H2. exact (Fk c0 K0).
  - intros c0 K0. unfold L.in_any_order. rewrite H1. exact (Mu (H c0) K0).
Qed.

(* What every pick's program realizes, the pick realizes. *)
Lemma realizes_arrange : forall A (m : exec A) (p : nat -> L.prog A), (forall n, realizes m (p n)) ->
  realizes m (fun c => Arrange (fun n => p n c)).
Proof.
  intros A m p M s. pose proof (fun n => M n s) as Ms. destruct (m near s) as [[t a|t e| |]|]; try exact I; intros c K.
  - eapply within_each; [apply lasting_any | fits_room | intros pick; reflexivity | intros pick; exact (Ms pick c K)].
  - eapply within_each; [apply paid_lasting | fits_room | intros pick; reflexivity | intros pick; exact (Ms pick c K)].
Qed.
End Agree.
