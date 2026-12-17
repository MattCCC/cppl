(* Bounds on the terms produced by integer normalization.  A successful
   native computation must still produce a term that fits the representation. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission
  NativeKernelObjects NativeKernelTrees NativeKernelTypes NativeKernelRing
  NativeKernelArithmetic NativeKernelPolynomials NativeKernelPolynomialFinish.
Import ListNotations.
Local Open Scope nat_scope.

Lemma negm_nonzero : forall w c, coefficient_range w c -> c <> 0%Z ->
  ((- c) mod tmod w)%Z <> 0%Z.
Proof.
  intros [|w] c R N.
  - rewrite coefficient_range_unbounded. lia.
  - cbn [coefficient_range] in R. rewrite tmod_machine by lia.
    set (m := (2 ^ Z.of_nat (S w))%Z) in *.
    replace (- c)%Z with ((m - c) + (-1) * m)%Z by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma pneg_fits : forall w p, w <= 64 -> poly_fits w p -> poly_fits w (pneg (tmod w) p).
Proof.
  intros w p W (O & F & L & R). rewrite pneg_negm. unfold poly_fits. cbn [fst snd].
  rewrite length_map. split.
  - clear F L R. induction (fst p) as [|m ms IH]; [exact Logic.I|].
    destruct O as [A B]. split; [|exact (IH B)].
    intros x Hx. apply in_map_iff in Hx as (y & <- & Hy). exact (A y Hy).
  - split; [|split; [exact L | apply negate_range; assumption]].
    apply every_forall, Forall_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
    apply every_forall in F. rewrite Forall_forall in F.
    destruct (F y Hy) as (A & B & C & D & E). unfold mono_fits, negm. cbn [fst snd].
    repeat split; first [assumption | apply negm_nonzero; assumption | apply negate_range; assumption].
Qed.

Lemma unary_fits : forall o w s x, fits_width w -> term_fits x -> term_fits (Prim o w s [x]).
Proof. intros. cbn [term_fits every]. split; [assumption|]. split; [unfold fits_size; cbn; lia | tauto]. Qed.

Lemma binary_fits : forall o w s x y, fits_width w -> term_fits x -> term_fits y -> term_fits (Prim o w s [x; y]).
Proof. intros. cbn [term_fits every]. split; [assumption|]. split; [unfold fits_size; cbn; lia | tauto]. Qed.

Section Width.
Variable w : nat.
Variable s : bool.
Hypothesis Ok : int_ty_ok w s = true.

Lemma width_bound : w <= 64.
Proof. destruct (supported_cases w s Ok) as [[-> _] | ?]; lia. Qed.

Lemma width_fits : fits_width w.
Proof. unfold fits_width. pose proof width_bound. lia. Qed.

Lemma litw_fits : forall c, fits_wide c -> term_fits (litw w s c).
Proof. intros c C. split; [exact width_fits | apply tin_range_wide; assumption]. Qed.

Lemma scaled_fits : forall fs c, fs <> [] -> every term_fits fs -> coefficient_range w c ->
  term_fits (scaled w s fs c).
Proof.
  intros [|a fs] c N F R; [contradiction|].
  assert (T : term_fits (rfactors w s (a :: fs))) by
    (apply rmul_fits; [exact width_fits | exact (proj1 F) | exact (proj2 F)]).
  unfold scaled. destruct (c =? 1)%Z; [exact T|].
  apply binary_fits; [exact width_fits | apply litw_fits; exact (coefficient_range_wide w c width_bound R) | exact T].
Qed.

Definition sum_fits (a : option term) : Prop := match a with None => True | Some t => term_fits t end.

Lemma render_fold : forall f : option term -> mono -> option term,
  (forall a m, sum_fits a -> mono_fits w m -> sum_fits (f a m)) ->
  forall ms a, every (mono_fits w) ms -> sum_fits a -> sum_fits (fold_left f ms a).
Proof.
  intros f H ms. induction ms as [|m ms IH]; intros a F S; [exact S|].
  apply IH; [exact (proj2 F) | apply H; [exact S | exact (proj1 F)]].
Qed.

Lemma render_fits : forall p, poly_fits w p -> term_fits (render w s p).
Proof.
  intros p (_ & F & _ & R).
  assert (Z0 : term_fits (litw w s 0)) by (apply litw_fits; unfold fits_wide; lia).
  assert (A : sum_fits (fold_left (addpos w s) (fst p) None)).
  { apply render_fold; [|exact F|exact Logic.I].
    intros a m Ha (N & _ & T & _ & C). unfold addpos. destruct (negc w (snd m)); [exact Ha|].
    pose proof (scaled_fits _ _ N T C) as S. destruct a; [apply binary_fits; [exact width_fits | exact Ha | exact S] | exact S]. }
  assert (B : sum_fits (fold_left (subneg w s) (fst p) (fold_left (addpos w s) (fst p) None))).
  { apply render_fold; [|exact F|exact A].
    intros a m Ha (N & _ & T & _ & C). unfold subneg. destruct (negc w (snd m)); [|exact Ha].
    apply binary_fits; [exact width_fits | destruct a; [exact Ha|exact Z0] |].
    apply scaled_fits; [exact N | exact T | exact (negate_range w _ width_bound C)]. }
  assert (K : term_fits (litw w s (snd p))) by (apply litw_fits; exact (coefficient_range_wide w _ width_bound R)).
  unfold render. destruct (fold_left (subneg w s) (fst p) (fold_left (addpos w s) (fst p) None)) as [t|];
    destruct (snd p =? 0)%Z; [exact B | | exact Z0 | exact K].
  destruct (negc w (snd p)); apply binary_fits; try exact width_fits; try exact B; try exact K.
  apply litw_fits. exact (coefficient_range_wide w _ width_bound (negate_range w _ width_bound R)).
Qed.
End Width.

Lemma flag_fits : forall b, term_fits (Lit 1 false (b2z b)).
Proof. intros b. destruct (b2z_bool b) as [-> | ->]; split; unfold fits_width, fits_wide; lia. Qed.

Lemma negate_fits : forall x, term_fits x -> term_fits (Normalize.negate x).
Proof.
  intros x X. assert (N : term_fits (Prim ONot 1 false [x])) by (apply unary_fits; [unfold fits_width; lia | exact X]).
  destruct x as [i | w s v | d cs | o w s ts | D i u | D u y | Fm b | o Ty fs]; try exact N.
  - cbn [Normalize.negate]. destruct (v =? 0)%Z; split; unfold fits_width, fits_wide; lia.
  - destruct o; try exact N. destruct ts as [|a [|b ts]]; try exact N.
    exact (proj1 (proj2 (proj2 X))).
Qed.

Lemma convert_fits : forall w s x, int_ty_ok w s = true -> term_fits x -> term_fits (Normalize.convert w s x).
Proof.
  intros w s x Ok X. pose proof (unary_fits OConvert w s x (width_fits w s Ok) X) as U.
  destruct x as [i | w' s' v | d cs | o wt st ts | D i u | D u y | Fm b | o Ty fs]; try exact U.
  cbn [Normalize.convert]. destruct (int_ty_ok w' s') eqn:H; [|exact U].
  apply litw_fits; [exact Ok | exact (tin_range_wide _ _ _ H (proj2 X))].
Qed.

Lemma representability_fits : forall o w s a b, fits_width w -> term_fits a -> term_fits b ->
  term_fits (Normalize.fits w s o a b).
Proof.
  intros o w s a b W A B. unfold Normalize.fits.
  destruct (lit_value w s a), (lit_value w s b); try apply flag_fits;
    destruct (negb (op_eqb o SubFits) && tlt b a); apply binary_fits; assumption.
Qed.

Lemma less_fits : forall w s a b, fits_width w -> term_fits a -> term_fits b -> term_fits (Normalize.less w s a b).
Proof.
  intros w s a b W A B. pose proof (binary_fits OLt w s a b W A B) as T.
  assert (F : term_fits (Lit 1 false 0)) by (split; unfold fits_width, fits_wide; lia).
  unfold Normalize.less. destruct a, b; try apply flag_fits;
    repeat (match goal with |- term_fits (if ?cond then _ else _) => destruct cond end; try exact F); exact T.
Qed.
