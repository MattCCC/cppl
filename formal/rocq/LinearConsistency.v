(* What the translation of Linear.v keeps true of its state, for every input:
   its tables agree with its variables, every value it has recorded has one of
   the few shapes value() makes, and nothing recorded is ever replaced. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear NativeTermIdentity.
Import ListNotations.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The tables only grow at their end.                                       *)

Lemma find_var_snoc : forall l w s t r,
  find_var (l ++ [r]) w s t = match find_var l w s t with Some i => Some i | None => find_var [r] w s t end.
Proof. induction l as [|[[[w' s'] t'] i] l IH]; intros; cbn [app find_var]; [reflexivity|]. destruct (key_eqb _ _ _ _ _ _); [reflexivity | apply IH]. Qed.
Lemma find_value_snoc : forall l w s t r,
  find_value (l ++ [r]) w s t = match find_value l w s t with Some i => Some i | None => find_value [r] w s t end.
Proof. induction l as [|[[[w' s'] t'] i] l IH]; intros; cbn [app find_value]; [reflexivity|]. destruct (key_eqb _ _ _ _ _ _); [reflexivity | apply IH]. Qed.
Lemma key_eqb_refl : forall w s t, key_eqb w s t w s t = true.
Proof. intros. unfold key_eqb. rewrite Nat.eqb_refl, Bool.eqb_reflx, (proj2 (term_eqb_exact t t) eq_refl). reflexivity. Qed.
Lemma key_eqb_iff : forall w s t w' s' t', key_eqb w s t w' s' t' = true -> w = w' /\ s = s' /\ t = t'.
Proof.
  intros w s t w' s' t' H. unfold key_eqb in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply Bool.eqb_prop in H2. apply term_eqb_exact in H3. auto.
Qed.

(* ------------------------------------------------------------------------ *)
(* The shape of a value, and the invariant.                                 *)

(* A multiple of a modulus is among the variables of the expression. *)
Definition wraps (S : state) (e : expr) : Prop :=
  exists i c v, In (i, c) (eterms e) /\ nth_error (svars S) i = Some v /\ arole v = RWrap.
(* What value() makes of the normal term u at a type. *)
Definition described (S : state) (w : nat) (s : bool) (u : term) (e : expr) : Prop :=
  Linear.bounded (length (svars S)) e /\
  match fst (read w s u) with
  | [] => e = enone (twrap w s (snd (read w s u)))
  | ms => match single ms (snd (read w s u)) with
          | Some fs => exists i, find_var (svarmap S) w s (rfactors w s fs) = Some i /\ e = evar i
          | None => w = 0 \/ wraps S e
          end
  end.
Definition consistent (S : state) : Prop :=
  (forall w s t i, find_var (svarmap S) w s t = Some i ->
     exists v, nth_error (svars S) i = Some v /\ arole v = RValue /\ aw v = w /\ asg v = s /\ aterm v = t) /\
  (forall w s t e, find_value (svalues S) w s t = Some e -> described S w s t e).
(* Nothing recorded is replaced. *)
Definition grows (S S' : state) : Prop :=
  (exists more, svars S' = svars S ++ more) /\
  (forall w s t i, find_var (svarmap S) w s t = Some i -> find_var (svarmap S') w s t = Some i) /\
  (forall w s t e, find_value (svalues S) w s t = Some e -> find_value (svalues S') w s t = Some e).

Lemma grows_refl : forall S, grows S S.
Proof. intros S. split; [exists []; rewrite app_nil_r; reflexivity | split; auto]. Qed.
Lemma grows_trans : forall S1 S2 S3, grows S1 S2 -> grows S2 S3 -> grows S1 S3.
Proof.
  intros S1 S2 S3 ((m1 & E1) & V1 & X1) ((m2 & E2) & V2 & X2). split; [exists (m1 ++ m2); rewrite E2, E1, app_assoc; reflexivity | split; auto].
Qed.
Lemma grows_length : forall S S', grows S S' -> length (svars S) <= length (svars S').
Proof. intros S S' ((m & E) & _). rewrite E, length_app. lia. Qed.
Lemma grows_nth : forall S S' i v, grows S S' -> nth_error (svars S) i = Some v -> nth_error (svars S') i = Some v.
Proof.
  intros S S' i v ((m & E) & _) H. rewrite E, nth_error_app1; [exact H|]. apply nth_error_Some. congruence.
Qed.
Lemma wraps_grows : forall S S' e, grows S S' -> wraps S e -> wraps S' e.
Proof. intros S S' e Gr (i & c & v & I & N & R). exists i, c, v. split; [exact I | split; [eapply grows_nth; eassumption | exact R]]. Qed.
Lemma described_grows : forall S S' w s u e, grows S S' -> described S w s u e -> described S' w s u e.
Proof.
  intros S S' w s u e Gr [B H]. split; [eapply bounded_mono; [apply grows_length; exact Gr | exact B]|].
  destruct (fst (read w s u)) as [|m ms]; [exact H|]. destruct (single (m :: ms) (snd (read w s u))) as [fs|].
  - destruct H as (i & F & E). exists i. split; [apply Gr, F | exact E].
  - destruct H as [H|H]; [left; exact H | right; eapply wraps_grows; eassumption].
Qed.

(* Distinct keys have distinct variables. *)
Lemma variable_key : forall S w s t w' s' t' i, consistent S -> find_var (svarmap S) w s t = Some i ->
  find_var (svarmap S) w' s' t' = Some i -> (w, s, t) = (w', s', t').
Proof.
  intros S w s t w' s' t' i [C _] H H'. destruct (C _ _ _ _ H) as (v & N & _ & <- & <- & <-).
  destruct (C _ _ _ _ H') as (v' & N' & _ & <- & <- & <-). rewrite N in N'. injection N' as ->. reflexivity.
Qed.
Lemma variable_bound : forall S w s t i, consistent S -> find_var (svarmap S) w s t = Some i -> i < length (svars S).
Proof. intros S w s t i [C _] H. destruct (C _ _ _ _ H) as (v & N & _). apply nth_error_Some. congruence. Qed.

(* The updates. *)
Lemma grows_same : forall S S', svars S' = svars S -> svarmap S' = svarmap S -> svalues S' = svalues S -> grows S S'.
Proof. intros S S' E1 E2 E3. unfold grows. rewrite E1, E2, E3. split; [exists []; rewrite app_nil_r; reflexivity | split; auto]. Qed.
Lemma consistent_same : forall S S', svars S' = svars S -> svarmap S' = svarmap S -> svalues S' = svalues S -> consistent S -> consistent S'.
Proof. intros S S' E1 E2 E3 C. unfold consistent, described, wraps in *. rewrite E1, E2, E3. exact C. Qed.

Lemma grows_var : forall S v, grows S (with_var S v).
Proof. intros S v. split; [exists [v]; reflexivity | split; auto]. Qed.
Lemma consistent_var : forall S v, consistent S -> consistent (with_var S v).
Proof.
  intros S v C. pose proof (grows_var S v) as Gr. destruct C as [Cv Cx]. split.
  - intros w s t i H. cbn [svarmap with_var] in H. destruct (Cv _ _ _ _ H) as (x & N & R). exists x. split; [eapply grows_nth; eassumption | exact R].
  - intros w s t e H. cbn [svalues with_var] in H. exact (described_grows _ _ _ _ _ _ Gr (Cx _ _ _ _ H)).
Qed.
Lemma grows_varmap : forall S w s t i, grows S (with_varmap S w s t i).
Proof.
  intros S w s t i. split; [exists []; rewrite app_nil_r; reflexivity | split; [|auto]].
  intros w' s' t' j H. cbn [svarmap with_varmap]. rewrite find_var_snoc, H. reflexivity.
Qed.
Lemma consistent_varmap : forall S w s t i v, consistent S -> nth_error (svars S) i = Some v -> arole v = RValue ->
  aw v = w -> asg v = s -> aterm v = t -> consistent (with_varmap S w s t i).
Proof.
  intros S w s t i v [Cv Cx] N R Ew Es Et. split.
  - intros w' s' t' j H. cbn [svarmap svars with_varmap] in *. rewrite find_var_snoc in H.
    destruct (find_var (svarmap S) w' s' t') as [j'|] eqn:F; [injection H as ->; exact (Cv _ _ _ _ F)|].
    cbn [find_var] in H. destruct (key_eqb w' s' t' w s t) eqn:K; [|discriminate H]. injection H as <-.
    apply key_eqb_iff in K as (-> & -> & ->). exists v. auto.
  - intros w' s' t' e H. exact (described_grows _ _ _ _ _ _ (grows_varmap S w s t i) (Cx _ _ _ _ H)).
Qed.
Lemma grows_value : forall S w s t e, grows S (with_value S w s t e).
Proof.
  intros S w s t e. split; [exists []; rewrite app_nil_r; reflexivity | split; [auto|]].
  intros w' s' t' e' H. cbn [svalues with_value]. rewrite find_value_snoc, H. reflexivity.
Qed.
Lemma consistent_value : forall S w s t e, consistent S -> described S w s t e -> consistent (with_value S w s t e).
Proof.
  intros S w s t e [Cv Cx] D. split; [exact Cv|]. intros w' s' t' e' H. cbn [svalues with_value] in H. rewrite find_value_snoc in H.
  destruct (find_value (svalues S) w' s' t') as [e''|] eqn:F; [injection H as ->; exact (Cx _ _ _ _ F)|].
  cbn [find_value] in H. destruct (key_eqb w' s' t' w s t) eqn:K; [|discriminate H]. injection H as <-.
  apply key_eqb_iff in K as (-> & -> & ->). exact D.
Qed.
Lemma recorded_value : forall S w s t e, exists e', find_value (svalues (with_value S w s t e)) w s t = Some e'.
Proof.
  intros S w s t e. cbn [svalues with_value]. rewrite find_value_snoc. destruct (find_value (svalues S) w s t) as [e'|]; [exists e'; reflexivity|].
  cbn [find_value]. rewrite key_eqb_refl. exists e. reflexivity.
Qed.

(* Constraints and bounds do not touch the tables. *)
Definition same_tables (S S' : state) : Prop :=
  svars S' = svars S /\ svarmap S' = svarmap S /\ svalues S' = svalues S /\ sdivs S' = sdivs S /\ sranges S' = sranges S.
Lemma bound_tables : forall S e w s, same_tables S (bound S e w s).
Proof. intros S e [|w] s; repeat split. Qed.
Lemma equal_tables : forall S l r, same_tables S (equal S l r).
Proof. repeat split. Qed.
Lemma grows_tables : forall S S', same_tables S S' -> grows S S'.
Proof. intros S S' (E1 & E2 & E3 & _). apply grows_same; assumption. Qed.
Lemma consistent_tables : forall S S', same_tables S S' -> consistent S -> consistent S'.
Proof. intros S S' (E1 & E2 & E3 & _). apply consistent_same; assumption. Qed.
Lemma same_tables_trans : forall S1 S2 S3, same_tables S1 S2 -> same_tables S2 S3 -> same_tables S1 S3.
Proof. unfold same_tables. intros S1 S2 S3 (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). repeat split; congruence. Qed.

(* ------------------------------------------------------------------------ *)
(* Every function of the translation keeps it.                              *)

Lemma evar_bounded : forall n i, i < n -> Linear.bounded n (evar i).
Proof. intros n i H. repeat constructor. exact H. Qed.

Section Keeps.
Variable sig : nat -> option (list ty * ty).
Variable body : nat -> option term.
Variable G : list ty.
Variable normal_fuel : nat.
Abbreviation nfn := (norm sig body normal_fuel).
Abbreviation value_at := (value sig body G normal_fuel).
Abbreviation variable_at := (variable sig body G normal_fuel).
Abbreviation conversion_at := (define_conversion sig body G normal_fuel).
Abbreviation division_at := (define_division sig body G normal_fuel).

Ltac unfold_at H := cbn [value variable define_conversion define_division] in H; fold value_at variable_at conversion_at division_at in H.

Definition value_keeps (n : nat) : Prop := forall S t w s S' e, value_at n S t w s = Some (S', e) -> consistent S ->
  consistent S' /\ grows S S' /\ described S' w s (nfn t) e /\ exists e', find_value (svalues S') w s (nfn t) = Some e'.
Definition variable_keeps (n : nat) : Prop := forall S w s fs S' i, variable_at n S w s fs = Some (S', i) -> consistent S ->
  consistent S' /\ grows S S' /\ find_var (svarmap S') w s (rfactors w s fs) = Some i.
Definition conversion_keeps (n : nat) : Prop := forall S i w s a S', conversion_at n S i w s a = Some S' -> consistent S ->
  consistent S' /\ grows S S'.
Definition division_keeps (n : nat) : Prop := forall S w s a b S', division_at n S w s a b = Some S' -> consistent S ->
  consistent S' /\ grows S S'.

Lemma each_var_keeps : forall n w s ms S S' ts, variable_keeps n ->
  each_var (fun S fs => variable_at n S w s fs) w S ms = Some (S', ts) -> consistent S ->
  consistent S' /\ grows S S' /\
  Forall2 (fun m r => find_var (svarmap S') w s (rfactors w s (fst m)) = Some (fst r) /\ snd r = centered w (snd m)) ms ts.
Proof.
  intros n w s ms. induction ms as [|[fs c] ms IH]; intros S S' ts V H C; cbn [each_var] in H.
  - injection H as <- <-. split; [exact C | split; [apply grows_refl | constructor]].
  - destruct (variable_at n S w s fs) as [[S1 i]|] eqn:E; [|discriminate H].
    destruct (each_var _ w S1 ms) as [[S2 ts2]|] eqn:E2; [|discriminate H]. injection H as <- <-.
    destruct (V _ _ _ _ _ _ E C) as (C1 & G1 & F1). destruct (IH _ _ _ V E2 C1) as (C2 & G2 & F2).
    split; [exact C2 | split; [eapply grows_trans; eassumption | constructor; [|exact F2]]].
    split; [apply G2, F1 | reflexivity].
Qed.
Lemma each_var_bounded : forall S w s ms ts, consistent S ->
  Forall2 (fun m r => find_var (svarmap S) w s (rfactors w s (fst m)) = Some (fst r) /\ snd r = centered w (snd m)) ms ts ->
  Forall (fun r => fst r < length (svars S)) ts.
Proof.
  intros S w s ms ts C H. induction H as [|m r ms ts [H _] _ IH]; constructor; [|exact IH].
  eapply variable_bound; eassumption.
Qed.

Lemma value_step : forall n, variable_keeps n -> value_keeps (S n).
Proof.
  intros n Vk S t w s S' e H C. unfold_at H.
  destruct (find_value (svalues S) w s (nfn t)) as [e0|] eqn:F.
  { injection H as <- <-. split; [exact C | split; [apply grows_refl | split; [apply C, F | exists e0; exact F]]]. }
  destruct (fst (read w s (nfn t))) as [|m ms] eqn:Er.
  { injection H as <- <-.
    assert (D : described S w s (nfn t) (enone (twrap w s (snd (read w s (nfn t)))))).
    { split; [constructor|]. rewrite Er. reflexivity. }
    split; [apply consistent_value; assumption | split; [apply grows_value | split; [|apply recorded_value]]].
    exact (described_grows _ _ _ _ _ _ (grows_value _ _ _ _ _) D). }
  destruct (single (m :: ms) (snd (read w s (nfn t)))) as [fs|] eqn:Es.
  { destruct (variable_at n S w s fs) as [[S1 i]|] eqn:E; [|discriminate H]. injection H as <- <-.
    destruct (Vk _ _ _ _ _ _ E C) as (C1 & G1 & F1).
    assert (D : described S1 w s (nfn t) (evar i)).
    { split; [apply evar_bounded; eapply variable_bound; eassumption|]. rewrite Er, Es. exists i. split; [exact F1 | reflexivity]. }
    split; [apply consistent_value; assumption | split; [eapply grows_trans; [exact G1 | apply grows_value] | split; [|apply recorded_value]]].
    exact (described_grows _ _ _ _ _ _ (grows_value _ _ _ _ _) D). }
  destruct (each_var (fun S fs => variable_at n S w s fs) w S (m :: ms)) as [[S1 ts]|] eqn:E; [|discriminate H].
  destruct (each_var_keeps _ _ _ _ _ _ _ Vk E C) as (C1 & G1 & F1). pose proof (each_var_bounded _ _ _ _ _ C1 F1) as B1.
  destruct w as [|w'].
  { injection H as <- <-.
    assert (D : described S1 0 s (nfn t) (mkE ts (centered 0 (snd (read 0 s (nfn t)))))).
    { split; [exact B1|]. rewrite Er, Es. left. reflexivity. }
    split; [apply consistent_value; assumption | split; [eapply grows_trans; [exact G1 | apply grows_value] | split; [|apply recorded_value]]].
    exact (described_grows _ _ _ _ _ _ (grows_value _ _ _ _ _) D). }
  injection H as <- <-.
  set (w := Datatypes.S w') in *. set (v := mkV RWrap w s (nfn t) _). set (e := eplus _ _ _).
  set (S2 := bound (with_var S1 v) e w s).
  assert (T2 : same_tables (with_var S1 v) S2) by apply bound_tables.
  assert (C2 : consistent S2) by (apply (consistent_tables _ _ T2), consistent_var, C1).
  assert (G2 : grows S1 S2) by (eapply grows_trans; [apply grows_var | apply (grows_tables _ _ T2)]).
  assert (N : nth_error (svars S2) (length (svars S1)) = Some v).
  { rewrite (proj1 T2). cbn [svars with_var]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (D : described S2 w s (nfn t) e).
  { split.
    - unfold Linear.bounded, e, eplus. cbn [eterms]. apply Forall_app. split.
      + eapply Forall_impl; [|exact B1]. cbv beta. intros r Hr. pose proof (grows_length _ _ G2). lia.
      + repeat constructor. cbn [fst]. apply nth_error_Some. rewrite N. discriminate.
    - rewrite Er, Es. right. exists (length (svars S1)), (- modulus w)%Z, v. split; [|split; [exact N | reflexivity]].
      unfold e, eplus. cbn [eterms]. apply in_or_app. right. left. reflexivity. }
  split; [apply consistent_value; assumption | split; [eapply grows_trans; [exact G1 | eapply grows_trans; [exact G2 | apply grows_value]]
    | split; [|apply recorded_value]]].
  exact (described_grows _ _ _ _ _ _ (grows_value _ _ _ _ _) D).
Qed.

Lemma variable_step : forall n, conversion_keeps n -> division_keeps n -> variable_keeps (S n).
Proof.
  intros n Ck Dk S w s fs S' i H C. unfold_at H. set (k := rfactors w s fs) in *.
  destruct (find_var (svarmap S) w s k) as [j|] eqn:F.
  { injection H as <- <-. split; [exact C | split; [apply grows_refl | exact F]]. }
  set (v := mkV RValue w s k (enone 0)) in *. set (S1 := with_varmap (with_var S v) w s k (length (svars S))) in *.
  set (S2 := bound S1 (evar (length (svars S))) w s) in *.
  assert (N : nth_error (svars (with_var S v)) (length (svars S)) = Some v)
    by (cbn [svars with_var]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (C1 : consistent S1) by (eapply consistent_varmap; [apply consistent_var, C | exact N | reflexivity ..]).
  assert (G1 : grows S S1) by (eapply grows_trans; [apply grows_var | apply grows_varmap]).
  pose proof (bound_tables S1 (evar (length (svars S))) w s) as T2. fold S2 in T2.
  assert (C2 : consistent S2) by exact (consistent_tables _ _ T2 C1).
  assert (G2 : grows S S2) by (eapply grows_trans; [exact G1 | apply grows_tables, T2]).
  assert (F2 : find_var (svarmap S2) w s k = Some (length (svars S))).
  { destruct T2 as (_ & -> & _). cbn [S1 svarmap with_varmap with_var]. rewrite find_var_snoc, F. cbn [find_var]. rewrite key_eqb_refl. reflexivity. }
  assert (Same : forall S3, consistent S3 -> grows S2 S3 -> consistent S3 /\ grows S S3 /\ find_var (svarmap S3) w s k = Some (length (svars S))).
  { intros S3 C3 G3. split; [exact C3 | split; [eapply grows_trans; eassumption | apply G3, F2]]. }
  clearbody S2. clear C1 G1 N T2.
  assert (Plain : Some (S2, length (svars S)) = Some (S', i) -> consistent S' /\ grows S S' /\ find_var (svarmap S') w s k = Some i).
  { intros E. injection E as <- <-. apply Same; [exact C2 | apply grows_refl]. }
  destruct fs as [|f [|g fs]]; try exact (Plain H). clearbody k.
  destruct k as [|?|?|o w' s' ts|?|?|?|?]; try exact (Plain H).
  destruct o; destruct ts as [|a [|b [|c ts]]]; try exact (Plain H).
  all: cbn [is_division andb] in H.
  all: lazymatch type of H with (if ?x then _ else _) = _ => destruct x end; try exact (Plain H).
  all: lazymatch type of H with
       | match conversion_at _ _ _ _ _ _ with _ => _ end = _ => destruct (conversion_at _ _ _ _ _ _) as [S3|] eqn:E; [|discriminate H]; injection H as <- <-; destruct (Ck _ _ _ _ _ _ E C2); apply Same; assumption
       | match division_at _ _ _ _ _ _ with _ => _ end = _ => destruct (division_at _ _ _ _ _ _) as [S3|] eqn:E; [|discriminate H]; injection H as <- <-; destruct (Dk _ _ _ _ _ _ E C2); apply Same; assumption end.
Qed.

Lemma conversion_step : forall n, value_keeps n -> conversion_keeps (S n).
Proof.
  intros n Vk S i w s a S' H C. unfold_at H.
  destruct (type_of sig G a) as [[fw fs| | |]|]; try discriminate H.
  destruct (value_at n S a fw fs) as [[S1 op]|] eqn:E; [|discriminate H].
  destruct (Vk _ _ _ _ _ _ E C) as (C1 & G1 & _).
  assert (R : forall r l x, consistent (equal (with_range S1 i r) l x) /\ grows S (equal (with_range S1 i r) l x)).
  { intros r l x. split; [eapply (consistent_same S1); [reflexivity .. | exact C1] | eapply grows_trans; [exact G1 | apply grows_same; reflexivity]]. }
  assert (P : forall l x, consistent (equal S1 l x) /\ grows S (equal S1 l x)).
  { intros l x. split; [eapply (consistent_same S1); [reflexivity .. | exact C1] | eapply grows_trans; [exact G1 | apply grows_same; reflexivity]]. }
  assert (W : forall v l x, consistent (equal (with_var S1 v) l x) /\ grows S (equal (with_var S1 v) l x)).
  { intros v l x. pose proof (consistent_var S1 v C1) as Cv. split; [eapply (consistent_same (with_var S1 v)); [reflexivity .. | exact Cv]|].
    eapply grows_trans; [exact G1 | eapply grows_trans; [apply grows_var | apply grows_same; reflexivity]]. }
  destruct fw as [|fw], w as [|w]; try (injection H as <-; first [apply P | apply R | apply W]).
  destruct ((min_int (Datatypes.S w) s <=? min_int (Datatypes.S fw) fs)%Z && (max_int (Datatypes.S fw) fs <=? max_int (Datatypes.S w) s)%Z);
    injection H as <-; [apply R | apply W].
Qed.

Lemma known_divisor_tables : forall S s c q r d S', known_divisor S s c q r d = Some S' -> same_tables S S'.
Proof.
  intros S s c q r d S' H. unfold known_divisor in H. destruct ((-1 <=? c)%Z && (c <=? 1)%Z); [injection H as <-; repeat split|].
  destruct (negb s); injection H as <-; repeat split.
Qed.
Lemma unknown_divisor_tables : forall o s d r S', unknown_divisor o s d r = Some S' -> exists S4 e, o = Some (S4, e) /\ same_tables S4 S'.
Proof.
  intros [[S4 e]|] s d r S' H; [|discriminate H]. exists S4, e. split; [reflexivity|]. cbn [unknown_divisor] in H.
  destruct (negb s); injection H as <-; repeat split.
Qed.

Lemma division_step : forall n, value_keeps n -> variable_keeps n -> division_keeps (S n).
Proof.
  intros n Vk Xk S w s a b S' H C. unfold_at H.
  destruct (mem_div (sdivs S) w s (Prim OQuot w s [a; b])); [injection H as <-; split; [exact C | apply grows_refl]|].
  set (S0 := with_div S w s (Prim OQuot w s [a; b])) in *.
  assert (C0 : consistent S0) by (eapply (consistent_same S); [reflexivity .. | exact C]).
  assert (G0 : grows S S0) by (apply grows_same; reflexivity). clearbody S0.
  destruct (variable_at n S0 w s _) as [[S1 q]|] eqn:E1; [|discriminate H]. destruct (Xk _ _ _ _ _ _ E1 C0) as (C1 & G1 & _).
  destruct (variable_at n S1 w s _) as [[S2 r]|] eqn:E2; [|discriminate H]. destruct (Xk _ _ _ _ _ _ E2 C1) as (C2 & G2 & _).
  destruct (value_at n S2 a w s) as [[S3 d]|] eqn:E3; [|discriminate H]. destruct (Vk _ _ _ _ _ _ E3 C2) as (C3 & G3 & _).
  assert (G03 : grows S S3) by (eapply grows_trans; [exact G0 | eapply grows_trans; [exact G1 | eapply grows_trans; eassumption]]).
  assert (K : forall c, known_divisor S3 s c q r d = Some S' -> consistent S' /\ grows S S').
  { intros c Hc. apply known_divisor_tables in Hc. split; [exact (consistent_tables _ _ Hc C3) | eapply grows_trans; [exact G03 | apply grows_tables, Hc]]. }
  assert (U : unknown_divisor (value_at n S3 b w s) s d (evar r) = Some S' -> consistent S' /\ grows S S').
  { intros Hu. apply unknown_divisor_tables in Hu as (S4 & e & E4 & T). destruct (Vk _ _ _ _ _ _ E4 C3) as (C4 & G4 & _).
    split; [exact (consistent_tables _ _ T C4) | eapply grows_trans; [exact G03 | eapply grows_trans; [exact G4 | apply grows_tables, T]]]. }
  destruct b as [|w0 s0 v0| | | | | |]; try exact (U H). destruct (Nat.eqb w0 w && Bool.eqb s0 s); [exact (K _ H) | exact (U H)].
Qed.

Theorem translation_keeps : forall n, value_keeps n /\ variable_keeps n /\ conversion_keeps n /\ division_keeps n.
Proof.
  induction n as [|n (Vk & Xk & Ck & Dk)].
  - repeat split; intros; discriminate.
  - split; [apply value_step, Xk | split; [apply variable_step; assumption | split; [apply conversion_step, Vk | apply division_step; assumption]]].
Qed.

(* A second reading of a term changes nothing. *)
Lemma value_recorded : forall n S t w s e, find_value (svalues S) w s (nfn t) = Some e -> value_at (Datatypes.S n) S t w s = Some (S, e).
Proof. intros n S t w s e F. cbn [value]. rewrite F. reflexivity. Qed.
End Keeps.

Lemma consistent_empty : consistent empty.
Proof. split; intros; discriminate. Qed.
