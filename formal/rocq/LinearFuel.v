(* The translation of Linear.v keeps its result when it is given more fuel:
   every function of it that has a result at some fuel has the same result at
   every larger fuel. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear.

Lemma each_var_monotone : forall (var var' : state -> list term -> option (state * nat)) w S ms r,
  each_var var w S ms = Some r -> (forall S fs x, var S fs = Some x -> var' S fs = Some x) ->
  each_var var' w S ms = Some r.
Proof.
  intros var var' w S ms. revert S. induction ms as [|[fs c] ms IH]; intros S r H V; cbn [each_var] in *; [exact H|].
  destruct (var S fs) as [[S1 i]|] eqn:E; [|discriminate H]. rewrite (V _ _ _ E).
  destruct (each_var var w S1 ms) as [[S2 ts]|] eqn:E2; [|discriminate H]. rewrite (IH S1 _ E2 V). exact H.
Qed.

(* One step of a comparison of the same computation at two fuels: the
   decision at its head, a recursive call answered by the smaller fuel. *)
Ltac fuel_scrutinee o Hv Hx Hc Hd Ht :=
  let E := fresh "E" in
  lazymatch o with
  | value _ _ _ _ _ _ _ _ _ => destruct o as [[? ?]|] eqn:E; [rewrite (Hv _ _ _ _ _ E) |]
  | variable _ _ _ _ _ _ _ _ _ => destruct o as [[? ?]|] eqn:E; [rewrite (Hx _ _ _ _ _ E) |]
  | define_conversion _ _ _ _ _ _ _ _ _ _ => destruct o as [?|] eqn:E; [rewrite (Hc _ _ _ _ _ _ E) |]
  | define_division _ _ _ _ _ _ _ _ _ _ => destruct o as [?|] eqn:E; [rewrite (Hd _ _ _ _ _ _ E) |]
  | truth _ _ _ _ _ _ _ _ => destruct o as [?|] eqn:E; [rewrite (Ht _ _ _ _ _ E) |]
  | each_var _ _ _ _ =>
      destruct o as [[? ?]|] eqn:E;
      [erewrite (each_var_monotone _ _ _ _ _ _ E) by (let H := fresh in intros ? ? ? H; apply Hx; exact H) |]
  | _ => destruct o
  end.
Ltac fuel_compare Hv Hx Hc Hd Ht :=
  repeat (cbv beta iota zeta delta [is_comparison is_fits is_division andb orb negb unknown_divisor];
    lazymatch goal with
    | |- (match ?o with _ => _ end) = Some _ -> _ => fuel_scrutinee o Hv Hx Hc Hd Ht
    | |- None = Some _ -> _ => let H := fresh in intros H; discriminate H
    | |- ?x = Some _ -> ?x = Some _ => exact (fun H => H)
    | |- value _ _ _ _ _ _ _ _ _ = Some _ -> _ => apply Hv
    | |- variable _ _ _ _ _ _ _ _ _ = Some _ -> _ => apply Hx
    | |- define_conversion _ _ _ _ _ _ _ _ _ _ = Some _ -> _ => apply Hc
    | |- define_division _ _ _ _ _ _ _ _ _ _ = Some _ -> _ => apply Hd
    | |- truth _ _ _ _ _ _ _ _ = Some _ -> _ => apply Ht
    end).

Section Fuel.
Variable sig : nat -> option (list ty * ty).
Variable body : nat -> option term.
Variable G : list ty.
Variable normal_fuel : nat.

Abbreviation value_at := (value sig body G normal_fuel).
Abbreviation variable_at := (variable sig body G normal_fuel).
Abbreviation conversion_at := (define_conversion sig body G normal_fuel).
Abbreviation division_at := (define_division sig body G normal_fuel).
Abbreviation truth_at := (truth sig body G normal_fuel).

(* Each of the mutually recursive functions keeps a result from fuel n to n'. *)
Definition kept (n n' : nat) : Prop :=
  (forall S t w s r, value_at n S t w s = Some r -> value_at n' S t w s = Some r) /\
  (forall S w s fs r, variable_at n S w s fs = Some r -> variable_at n' S w s fs = Some r) /\
  (forall S i w s a r, conversion_at n S i w s a = Some r -> conversion_at n' S i w s a = Some r) /\
  (forall S w s a b r, division_at n S w s a b = Some r -> division_at n' S w s a b = Some r) /\
  (forall S c h r, truth_at n S c h = Some r -> truth_at n' S c h = Some r).

Lemma translation_monotone : forall n n', (n <= n')%nat -> kept n n'.
Proof.
  induction n as [|k IH]; intros n' L.
  { repeat split; intros; discriminate. }
  destruct n' as [|k']; [lia|]. destruct (IH k' ltac:(lia)) as (Hv & Hx & Hc & Hd & Ht).
  unfold kept. repeat split; intros.
  all: revert H; cbn [value variable define_conversion define_division truth];
    fold value_at variable_at conversion_at division_at truth_at; fuel_compare Hv Hx Hc Hd Ht.
Qed.

Lemma value_monotone : forall n n' S t w s r, (n <= n')%nat -> value_at n S t w s = Some r -> value_at n' S t w s = Some r.
Proof. intros n n' S t w s r L. exact (proj1 (translation_monotone n n' L) S t w s r). Qed.
Lemma variable_monotone : forall n n' S w s fs r, (n <= n')%nat ->
  variable_at n S w s fs = Some r -> variable_at n' S w s fs = Some r.
Proof. intros n n' S w s fs r L. exact (proj1 (proj2 (translation_monotone n n' L)) S w s fs r). Qed.
Lemma define_conversion_monotone : forall n n' S i w s a r, (n <= n')%nat ->
  conversion_at n S i w s a = Some r -> conversion_at n' S i w s a = Some r.
Proof. intros n n' S i w s a r L. exact (proj1 (proj2 (proj2 (translation_monotone n n' L))) S i w s a r). Qed.
Lemma define_division_monotone : forall n n' S w s a b r, (n <= n')%nat ->
  division_at n S w s a b = Some r -> division_at n' S w s a b = Some r.
Proof. intros n n' S w s a b r L. exact (proj1 (proj2 (proj2 (proj2 (translation_monotone n n' L)))) S w s a b r). Qed.
Lemma truth_monotone : forall n n' S c h r, (n <= n')%nat -> truth_at n S c h = Some r -> truth_at n' S c h = Some r.
Proof. intros n n' S c h r L. exact (proj2 (proj2 (proj2 (proj2 (translation_monotone n n' L)))) S c h r). Qed.

Lemma fact_monotone : forall n n' S F r, (n <= n')%nat ->
  fact sig body G normal_fuel n S F = Some r -> fact sig body G normal_fuel n' S F = Some r.
Proof.
  intros n n' S F r L.
  pose proof (fun S t w s r => value_monotone n n' S t w s r L) as Hv.
  pose proof (fun S w s fs r => variable_monotone n n' S w s fs r L) as Hx.
  pose proof (fun S i w s a r => define_conversion_monotone n n' S i w s a r L) as Hc.
  pose proof (fun S w s a b r => define_division_monotone n n' S w s a b r L) as Hd.
  pose proof (fun S c h r => truth_monotone n n' S c h r L) as Ht.
  unfold fact. fuel_compare Hv Hx Hc Hd Ht.
Qed.

Lemma refuted_monotone : forall n n' S P r, (n <= n')%nat ->
  refuted sig body G normal_fuel n S P = Some r -> refuted sig body G normal_fuel n' S P = Some r.
Proof.
  intros n n' S P r L.
  pose proof (fun S t w s r => value_monotone n n' S t w s r L) as Hv.
  pose proof (fun S w s fs r => variable_monotone n n' S w s fs r L) as Hx.
  pose proof (fun S i w s a r => define_conversion_monotone n n' S i w s a r L) as Hc.
  pose proof (fun S w s a b r => define_division_monotone n n' S w s a b r L) as Hd.
  pose proof (fun S c h r => truth_monotone n n' S c h r L) as Ht.
  unfold refuted. fuel_compare Hv Hx Hc Hd Ht.
Qed.

Lemma facts_monotone : forall n n' Fs S r, (n <= n')%nat ->
  facts sig body G normal_fuel n S Fs = Some r -> facts sig body G normal_fuel n' S Fs = Some r.
Proof.
  intros n n' Fs. induction Fs as [|F Fs IH]; intros S r L H; cbn [facts] in *; [exact H|].
  destruct (fact sig body G normal_fuel n S F) as [S1|] eqn:E; [|discriminate H].
  rewrite (fact_monotone n n' S F S1 L E). exact (IH S1 r L H).
Qed.

Lemma arithmetic_system_at_monotone : forall n n' Fs P s, (n <= n')%nat ->
  arithmetic_system_at sig body G normal_fuel n Fs P = Some s -> arithmetic_system_at sig body G normal_fuel n' Fs P = Some s.
Proof.
  intros n n' Fs P s L. unfold arithmetic_system_at.
  destruct (facts sig body G normal_fuel n empty Fs) as [S1|] eqn:E; [|discriminate].
  rewrite (facts_monotone n n' Fs empty S1 L E).
  destruct (refuted sig body G normal_fuel n S1 P) as [S2|] eqn:E2; [|discriminate].
  rewrite (refuted_monotone n n' S1 P S2 L E2). exact (fun H => H).
Qed.

(* Two fuels with a result have the same one. *)
Lemma value_agree : forall n n' S t w s r r', value_at n S t w s = Some r -> value_at n' S t w s = Some r' -> r = r'.
Proof.
  intros n n' S t w s r r' H H'. destruct (Nat.le_ge_cases n n') as [L|L].
  - rewrite (value_monotone n n' S t w s r L H) in H'. congruence.
  - rewrite (value_monotone n' n S t w s r' L H') in H. congruence.
Qed.
Lemma variable_agree : forall n n' S w s fs r r', variable_at n S w s fs = Some r -> variable_at n' S w s fs = Some r' -> r = r'.
Proof.
  intros n n' S w s fs r r' H H'. destruct (Nat.le_ge_cases n n') as [L|L].
  - rewrite (variable_monotone n n' S w s fs r L H) in H'. congruence.
  - rewrite (variable_monotone n' n S w s fs r' L H') in H. congruence.
Qed.
Lemma define_conversion_agree : forall n n' S i w s a r r',
  conversion_at n S i w s a = Some r -> conversion_at n' S i w s a = Some r' -> r = r'.
Proof.
  intros n n' S i w s a r r' H H'. destruct (Nat.le_ge_cases n n') as [L|L].
  - rewrite (define_conversion_monotone n n' S i w s a r L H) in H'. congruence.
  - rewrite (define_conversion_monotone n' n S i w s a r' L H') in H. congruence.
Qed.
Lemma define_division_agree : forall n n' S w s a b r r',
  division_at n S w s a b = Some r -> division_at n' S w s a b = Some r' -> r = r'.
Proof.
  intros n n' S w s a b r r' H H'. destruct (Nat.le_ge_cases n n') as [L|L].
  - rewrite (define_division_monotone n n' S w s a b r L H) in H'. congruence.
  - rewrite (define_division_monotone n' n S w s a b r' L H') in H. congruence.
Qed.
Lemma truth_agree : forall n n' S c h r r', truth_at n S c h = Some r -> truth_at n' S c h = Some r' -> r = r'.
Proof.
  intros n n' S c h r r' H H'. destruct (Nat.le_ge_cases n n') as [L|L].
  - rewrite (truth_monotone n n' S c h r L H) in H'. congruence.
  - rewrite (truth_monotone n' n S c h r' L H') in H. congruence.
Qed.

End Fuel.
