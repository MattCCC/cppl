(* What Linear.v makes of a term's value, step by step as value() of
   kernel/src/linear.cpp makes it: the variables of the monomials one after the
   other, then the wrap, then the entry in the table of values. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues NativeKernelPolynomials.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

(* What the model makes of a term it has not recorded. *)
Section Model.
Variable sig : nat -> option (list ty * ty).
Variable body : nat -> option term.
Variable G : list ty.
Variable nf : nat.
Variables (St : Linear.state) (t u : term) (w : nat) (s : bool).
Lemma value_unfolded : forall l, Linear.value sig body G nf (S l) St t w s =
  let u := norm sig body nf t in
  match find_value (svalues St) w s u with
  | Some e => Some (St, e)
  | None =>
      let p := Normalize.read w s u in
      match fst p with
      | [] => let e := enone (twrap w s (snd p)) in Some (with_value St w s u e, e)
      | ms =>
          match single ms (snd p) with
          | Some fs =>
              match Linear.variable sig body G nf l St w s fs with
              | Some (S1, i) => Some (with_value S1 w s u (evar i), evar i)
              | None => None
              end
          | None =>
              match each_var (fun S fs => Linear.variable sig body G nf l S w s fs) w St ms with
              | Some (S1, ts) =>
                  let e0 := mkE ts (Linear.centered w (snd p)) in
                  match w with
                  | O => Some (with_value S1 w s u e0, e0)
                  | Datatypes.S _ =>
                      let k := List.length (svars S1) in
                      let e := eplus e0 k (- modulus w) in
                      let S2 := bound (with_var S1 (mkV RWrap w s u e0)) e w s in
                      Some (with_value S2 w s u e, e)
                  end
              | None => None
              end
          end
      end
  end.
Proof. reflexivity. Qed.
Hypothesis Eu : u = norm sig body nf t.
Hypothesis New : find_value (svalues St) w s u = None.
Lemma value_constant_model : forall l c, Normalize.read w s u = ([], c) ->
  Linear.value sig body G nf (S l) St t w s = Some (with_value St w s u (enone (twrap w s c)), enone (twrap w s c)).
Proof. intros l c E. rewrite value_unfolded. cbv zeta. rewrite <- Eu, New, E. reflexivity. Qed.
Lemma value_single_model : forall l fs S1 i, Normalize.read w s u = ([(fs, 1%Z)], 0%Z) ->
  Linear.variable sig body G nf l St w s fs = Some (S1, i) ->
  Linear.value sig body G nf (S l) St t w s = Some (with_value S1 w s u (evar i), evar i).
Proof. intros l fs S1 i E V. rewrite value_unfolded. cbv zeta. rewrite <- Eu, New, E. cbn [fst snd single Z.eqb Pos.eqb andb]. rewrite V. reflexivity. Qed.
Lemma value_exact_model : forall l ms c S1 ts, w = 0 -> Normalize.read w s u = (ms, c) -> ms <> [] -> single ms c = None ->
  each_var (fun S fs => Linear.variable sig body G nf l S w s fs) w St ms = Some (S1, ts) ->
  Linear.value sig body G nf (S l) St t w s = Some (with_value S1 w s u (mkE ts c), mkE ts c).
Proof.
  intros l ms c S1 ts Ew E N Si V. rewrite value_unfolded. cbv zeta. rewrite <- Eu, New, E. cbn [fst snd]. destruct ms as [|m ms]; [congruence|].
  rewrite Si, V. subst w. reflexivity.
Qed.
Lemma value_wrapped_model : forall l ms c S1 ts e0 e, w <> 0 -> Normalize.read w s u = (ms, c) -> ms <> [] -> single ms c = None ->
  each_var (fun S fs => Linear.variable sig body G nf l S w s fs) w St ms = Some (S1, ts) ->
  e0 = mkE ts (Linear.centered w c) -> e = eplus e0 (List.length (svars S1)) (- modulus w) ->
  Linear.value sig body G nf (S l) St t w s = Some (with_value (bound (with_var S1 (mkV RWrap w s u e0)) e w s) w s u e, e).
Proof.
  intros l ms c S1 ts e0 e Nw E N Si V -> ->. rewrite value_unfolded. cbv zeta. rewrite <- Eu, New, E. cbn [fst snd]. destruct ms as [|m ms]; [congruence|].
  rewrite Si, V. destruct w as [|w']; [congruence | reflexivity].
Qed.
(* What is recorded describes its term. *)
Lemma value_described : forall l S1 e S', Linear.value sig body G nf l St t w s = Some (S', e) -> S' = with_value S1 w s u e -> consistent St ->
  described S1 w s u e.
Proof.
  intros l S1 e S' V -> C. destruct (proj1 (translation_keeps sig body G nf l) _ _ _ _ _ _ V C) as (_ & _ & D & _). rewrite <- Eu in D. exact D.
Qed.
End Model.

(* No monomial of a polynomial is without factors: a product of none is the
   constant, which every operation of Normalize keeps apart. *)
(* Made without one, and kept so: the zero polynomial and constants, a term of
   its own, sums with their cancelled coefficients, products, negation. *)
Lemma constant_with_factors : forall z, with_factors (fst (([], z) : poly)).
Proof. constructor. Qed.
Lemma atom_with_factors : forall t, with_factors (fst (atom t)).
Proof. intros t. repeat constructor. discriminate. Qed.
Lemma psum_with_factors : forall m a b z, with_factors (fst a) -> with_factors (fst (psum m a b z)).
Proof. intros m a b z H. apply psum_keeps; [apply accumulate_with_factors | exact H]. Qed.
Lemma pprod_with_factors : forall m a b, with_factors (fst (pprod m a b)).
Proof. intros m a b. apply pprod_keeps; [apply accumulate_with_factors | constructor]. Qed.
Lemma pneg_with_factors : forall m a, with_factors (fst a) -> with_factors (fst (pneg m a)).
Proof. intros m a H. unfold pneg, with_factors in *. cbn [fst]. rewrite Forall_map. exact H. Qed.
Lemma read_monomial : forall w s t fs c, In (fs, c) (fst (Normalize.read w s t)) -> fs <> [].
Proof. intros w s t fs c I. pose proof (read_with_factors w s t) as H. unfold with_factors in H. rewrite Forall_forall in H. exact (H _ I). Qed.

(* A polynomial that is one factor list, with coefficient one and no constant. *)
Lemma Forall2_nth : forall A B (R : A -> B -> Prop) l l', Forall2 R l l' -> forall p a b, nth_error l p = Some a -> nth_error l' p = Some b -> R a b.
Proof.
  intros A B R l l' H. induction H as [|x y l l' Hxy H IH]; intros [|p] a b Ha Hb; cbn in *; try discriminate; [congruence | eapply IH; eassumption].
Qed.
Lemma single_shape : forall ms c fs, single ms c = Some fs -> ms = [(fs, 1%Z)] /\ c = 0%Z.
Proof.
  intros ms c fs H. destruct ms as [|[fs' k] [|m ms]]; try discriminate H. cbn [single] in H.
  destruct (Z.eqb_spec k 1), (Z.eqb_spec c 0); try discriminate H. injection H as ->. subst. split; reflexivity.
Qed.

Lemma firstn_next : forall A (l : list A) i x, nth_error l i = Some x -> firstn (S i) l = (firstn i l ++ [x])%list.
Proof. exact firstn_snoc. Qed.
Lemma each_var_snoc : forall var w ms St S1 ts fs c S2 j,
  each_var var w St ms = Some (S1, ts) -> var S1 fs = Some (S2, j) ->
  each_var var w St (ms ++ [(fs, c)])%list = Some (S2, (ts ++ [(j, Linear.centered w c)])%list).
Proof.
  intros var w ms. induction ms as [|[fs0 c0] ms IH]; intros St S1 ts fs c S2 j H V; cbn [each_var app] in *.
  - injection H as <- <-. rewrite V. reflexivity.
  - destruct (var St fs0) as [[S0 i0]|]; [|discriminate H]. destruct (each_var var w S0 ms) as [[S' ts']|] eqn:E; [|discriminate H].
    injection H as <- <-. rewrite (IH _ _ _ _ c _ _ E V). reflexivity.
Qed.

Section Gathered.
Variable sig : nat -> option (list ty * ty).
Variable body : nat -> option term.
Variable G : list ty.
Variable nf : nat.
Variables (St : Linear.state) (w : nat) (s : bool) (ms : list mono).
Hypothesis C : consistent St.
Abbreviation variable_of l := (fun S fs => Linear.variable sig body G nf l S w s fs).

(* After the first i monomials: the state, and the rows the kernel has for them. *)
Definition gathered (i : nat) (S1 : Linear.state) (ts rows : list (nat * Z)) : Prop :=
  eventually (fun l => each_var (variable_of l) w St (firstn i ms)) (S1, ts) /\
  increasing rows /\ Permutation rows ts /\ rows_fit rows.
Lemma gathered_none : gathered 0 St [] [].
Proof. split; [exists 0; intros l _; reflexivity | split; [constructor | split; [apply Permutation_refl | exact Logic.I]]]. Qed.

Lemma gathered_keeps : forall i S1 ts rows, gathered i S1 ts rows ->
  consistent S1 /\ grows St S1 /\
  Forall2 (fun m r => find_var (svarmap S1) w s (rfactors w s (fst m)) = Some (fst r) /\ snd r = Linear.centered w (snd m)) (firstn i ms) ts.
Proof.
  intros i S1 ts rows ((l & E) & _). specialize (E l (le_n l)).
  exact (each_var_keeps sig body G nf l w s _ _ _ _ (proj1 (proj2 (translation_keeps sig body G nf l))) E C).
Qed.
Lemma gathered_bound : forall i S1 ts rows, gathered i S1 ts rows -> every (fun x => fst x < List.length (svars S1)) rows.
Proof.
  intros i S1 ts rows Ga. destruct (gathered_keeps _ _ _ _ Ga) as (C1 & _ & F). destruct Ga as (_ & _ & P & _).
  pose proof (each_var_bounded _ _ _ _ _ C1 F) as B. apply every_forall. rewrite Forall_forall in *. intros x Hx. apply B.
  eapply Permutation_in; eassumption.
Qed.

Hypothesis Distinct : NoDup (map (fun m => rfactors w s (fst m)) ms).
Lemma gathered_next : forall i S1 ts rows fs c S2 j, gathered i S1 ts rows -> nth_error ms i = Some (fs, c) ->
  eventually (fun l => Linear.variable sig body G nf l S1 w s fs) (S2, j) -> fits_index j -> fits_wide (Linear.centered w c) ->
  has_key j rows = false /\
  gathered (S i) S2 (ts ++ [(j, Linear.centered w c)])%list (insert_at (below_count j rows) (j, Linear.centered w c) rows).
Proof.
  intros i S1 ts rows fs c S2 j Ga N (l2 & V) Fj Fc. destruct (gathered_keeps _ _ _ _ Ga) as (C1 & G1 & F1).
  destruct Ga as ((l1 & E) & I & P & Rf).
  assert (Vk : variable_keeps sig body G nf l2) by exact (proj1 (proj2 (translation_keeps sig body G nf l2))).
  destruct (Vk _ _ _ _ _ _ (V l2 (le_n _)) C1) as (C2 & G2 & F2).
  assert (K : has_key j rows = false).
  { destruct (has_key j rows) eqn:K; [exfalso | reflexivity]. unfold has_key in K. apply existsb_exists in K as (x & Hx & Ex). apply Nat.eqb_eq in Ex.
    apply (Permutation_in _ P) in Hx. apply In_nth_error in Hx as (p & Hp).
    destruct (nth_error (firstn i ms) p) as [m|] eqn:Em.
    2: { apply nth_error_None in Em. pose proof (Forall2_length F1) as Le. assert (p < List.length ts) by (apply nth_error_Some; congruence).
      apply (Nat.lt_irrefl p). eapply Nat.lt_le_trans; [eassumption|]. rewrite <- Le. exact Em. }
    pose proof (Forall2_nth _ _ _ _ _ F1 p m x Em Hp) as (Fm & _). rewrite Ex in Fm. apply G2 in Fm.
    pose proof (variable_key _ _ _ _ _ _ _ _ C2 Fm F2) as Ek. injection Ek as Ek.
    assert (Lp : p < i) by (assert (p < List.length (firstn i ms)) by (apply nth_error_Some; congruence); rewrite length_firstn in *; lia).
    assert (Ep : nth_error ms p = Some m) by (rewrite nth_error_firstn in Em; destruct (Nat.ltb p i); [exact Em | discriminate Em]).
    assert (Lm : p < List.length ms) by (apply (proj1 (nth_error_Some ms p)); intros X; rewrite Ep in X; discriminate X).
    assert (p = i); [|lia]. apply (proj1 (NoDup_nth_error _) Distinct); [rewrite length_map; exact Lm|].
    unfold mono in *. rewrite !nth_error_map, Ep, N. cbn [option_map fst]. rewrite Ek. reflexivity. }
  split; [exact K|]. destruct (insert_missing rows j (Linear.centered w c) I K) as (I' & _). split; [|split; [exact I' | split]].
  - exists (Nat.max l1 l2). intros l Hl. rewrite (firstn_next _ _ _ _ N). eapply each_var_snoc; [apply E; lia | apply V; lia].
  - apply Permutation_sym. eapply Permutation_trans; [apply Permutation_app_comm|]. cbn [app]. apply Permutation_cons_app.
    rewrite firstn_skipn. apply Permutation_sym. exact P.
  - apply every_insert; [exact Rf | split; [exact Fj | exact Fc]].
Qed.

Variables (t u : term) (c : Z).
Hypothesis Eu : u = norm sig body nf t.
Hypothesis New : find_value (svalues St) w s u = None.
Hypothesis Read : Normalize.read w s u = (ms, c).
Hypothesis Many : ms <> [].
Hypothesis Plural : single ms c = None.

(* At z the sum is the value. *)
Lemma gathered_exact : forall S1 ts rows, w = 0 -> gathered (List.length ms) S1 ts rows -> 
  expr_same rows c (mkE ts c) /\ described S1 w s u (mkE ts c) /\
  eventually (fun l => Linear.value sig body G nf l St t w s) (with_value S1 w s u (mkE ts c), mkE ts c).
Proof.
  intros S1 ts rows W ((l & E) & I & P & Rf). rewrite firstn_all in E.
  assert (V : forall l', l <= l' -> Linear.value sig body G nf (S l') St t w s = Some (with_value S1 w s u (mkE ts c), mkE ts c)).
  { intros l' Hl. eapply value_exact_model; try eassumption. apply E, Hl. }
  split; [split; [exact I | split; [exact P | reflexivity]]|]. split.
  - eapply value_described; [exact Eu | exact (V l (le_n l)) | reflexivity | exact C].
  - exists (S l). intros [|l'] Hl; [lia|]. apply V. lia.
Qed.
(* At a machine type the sum less a multiple of the modulus, a new variable. *)
Lemma gathered_wrapped : forall S1 ts rows e0 e S2, w <> 0 -> gathered (List.length ms) S1 ts rows ->
  e0 = mkE ts (Linear.centered w c) -> e = eplus e0 (List.length (svars S1)) (- modulus w) ->
  S2 = bound (with_var S1 (mkV RWrap w s u e0)) e w s ->
  below_count (List.length (svars S1)) rows = List.length rows /\ has_key (List.length (svars S1)) rows = false /\
  expr_same (rows ++ [(List.length (svars S1), (- modulus w)%Z)])%list (Linear.centered w c) e /\ described S2 w s u e /\
  eventually (fun l => Linear.value sig body G nf l St t w s) (with_value S2 w s u e, e).
Proof.
  intros S1 ts rows e0 e S2 W Ga E0 Ee E2. pose proof (gathered_bound _ _ _ _ Ga) as Bd. apply every_forall in Bd.
  destruct Ga as ((l & E) & I & P & Rf). rewrite firstn_all in E.
  assert (V : forall l', l <= l' -> Linear.value sig body G nf (S l') St t w s = Some (with_value S2 w s u e, e)).
  { intros l' Hl. subst S2. eapply value_wrapped_model; try eassumption. apply E, Hl. }
  set (k := List.length (svars S1)) in *. clearbody k.
  assert (Bk : below_count k rows = List.length rows /\ has_key k rows = false /\ increasing (rows ++ [(k, (- modulus w)%Z)])%list).
  { clear - I Bd. induction rows as [|r rows IH]; [split; [reflexivity | split; [reflexivity | repeat constructor]]|].
    apply StronglySorted_inv in I as [I F]. apply Forall_cons_iff in Bd as [B1 Bd]. destruct (IH I Bd) as (H1 & H2 & H3).
    unfold below_count, has_key in *. cbn [filter existsb List.length app]. destruct (Nat.ltb_spec (fst r) k); [|lia].
    destruct (Nat.eqb_spec (fst r) k); [lia|]. cbn [List.length orb]. split; [rewrite H1; reflexivity | split; [exact H2|]].
    constructor; [exact H3|]. apply Forall_app. split; [exact F | repeat constructor; cbn [fst]; lia]. }
  destruct Bk as (H1 & H2 & H3). split; [exact H1 | split; [exact H2 | split]].
  - subst e e0. split; [exact H3 | split; [apply Permutation_app_tail; exact P | reflexivity]].
  - split; [eapply value_described; [exact Eu | exact (V l (le_n l)) | reflexivity | exact C]|].
    exists (S l). intros [|l'] Hl; [lia|]. apply V. lia.
Qed.
End Gathered.
