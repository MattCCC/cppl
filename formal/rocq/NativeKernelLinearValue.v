(* Builder::value: the machine value of a term as a linear expression. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearVariable NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps
  NativeKernelLinearValueModel.
From CppL Require NativeKernelPolynomial.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Lemma inlined_arithmetic_fail : inlined (arithmetic_function "fail" 0). Proof. constructor. Qed.
#[local] Hint Resolve inlined_arithmetic_fail : inlined_functions.

(* A type the kernel rejects is refused before anything is read. *)
Lemma polynomial_refuses : forall refuse a b p t w s L M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t -> gives M b (enc_int w (sign_number s)) -> fits_width w ->
  int_ty_ok w s = false -> fetch M p = Some (enc_limits L) ->
  pure (kernel refuse (arithmetic_function "polynomial" 0) [a; b; RLoc p]) M n
    (expects (RClass C_Polynomial) (enc_polynomial w s) (fun p => False)) only_allocation.
Proof.
  intros refuse a b p t w s L M n B A Ft Bb Fw Bad C.
  assert (Sn : supported_int w (sign_number s) = false).
  { unfold supported_int, machine, unbounded. unfold int_ty_ok, int_ok in Bad. destruct s, w as [|w]; cbn in *; try reflexivity; try discriminate; rewrite ?andb_false_r, ?andb_true_r, ?orb_false_r in *; try exact Bad. }
  enter. repeat bind. all: shapes. all: repeat (go; rewrite ?Sn). all: leave.
  all: right; eexists; split; [reflexivity | eexists _, _; refine (conj _ eq_refl); lia].
Qed.

(* The polynomial of a normal term at any type: the kernel admits the type, or refuses. *)
Lemma polynomial_at : polynomial_refines -> forall refuse a b p t w s L M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t -> gives M b (enc_int w (sign_number s)) -> fits_width w ->
  limits_fit L -> fetch M p = Some (enc_limits L) ->
  pure (kernel refuse (arithmetic_function "polynomial" 0) [a; b; RLoc p]) M n
    (expects (RClass C_Polynomial) (enc_polynomial w s)
       (fun q => int_ty_ok w s = true /\ q = Normalize.read w s t /\ polynomial_fits w s q)) only_allocation.
Proof.
  intros Pk refuse a b p t w s L M n B A Ft Bb Fw Lf C. destruct (int_ty_ok w s) eqn:Ok.
  - eapply pure_weaken; [exact (Pk refuse a b (RLoc p) t w s L M n B A Ft Bb Ok (conj Lf C)) | | intros e H; exact H].
    intros r [(q & -> & Eq & Fq) | H]; [left; exists q; auto | right; exact H].
  - eapply pure_weaken; [exact (polynomial_refuses refuse a b p t w s L M n B A Ft Bb Fw Ok C) | | intros e H; exact H].
    intros r [(q & _ & []) | H]. right; exact H.
Qed.

Lemma value_row_fits : forall vt xt dt rt j w s t e, tables_fit vt xt dt rt -> nth_error xt j = Some (w, s, t, e) ->
  rows_fit (fst e) /\ fits_wide (snd e).
Proof.
  intros vt xt dt rt j w s t e (_ & T & _) E. pose proof (every_nth _ _ _ _ _ T E) as H. cbv beta iota in H. tauto.
Qed.

(* The value recorded in the Builder's map, where the term is not there yet and where it is. *)
Lemma parts_recorded : forall r S1 hints vt xt dt rt w s u rows k e, builder_parts r S1 hints vt xt dt rt -> described S1 w s u e ->
  int_ty_ok w s = true -> term_fits u -> expr_same rows k e -> rows_fit rows -> fits_wide k ->
  (key_in (w, s, u) (map key_of xt) = false ->
    builder_parts r (with_value S1 w s u e) hints vt (insert_at (keys_below (w, s, u) (map key_of xt)) (w, s, u, (rows, k)) xt) dt rt) /\
  (key_in (w, s, u) (map key_of xt) = true -> builder_parts r (with_value S1 w s u e) hints vt xt dt rt).
Proof.
  intros r S1 hints vt xt dt rt w s u rows k e Ps D Ok Fu X Fr Fk. pose proof (int_ty_ok_width _ _ Ok) as Fw.
  pose proof Ps as (_ & _ & Xt & _). split; intros K.
  - apply parts_value; try assumption. exact (value_table_missing _ _ _ _ _ Xt K).
  - destruct (value_table_found _ _ _ _ _ Xt K) as (? & ? & e' & _ & F & _). eapply parts_value_kept; eassumption.
Qed.

Section Value_of.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis normal_ok : normalize_refines.
Hypothesis compare_ok : compare_refines.
Hypothesis value_ok : value_of_refines.

Lemma value_from_calls : forall variables bounds r, beneath (variable_via ds L G variables) r ->
  bound_via ds L G bounds -> value_via ds L G (value_dispatch refuse variables bounds) r.
Proof.
  intros variables bounds r Vok Bound N n c0 St a t b w s B C0 BA A Ap Ft Bb Abb Fw.
  change (wp (value_code refuse variables bounds (RLoc (at_cell c0)) a b)
    (ends_well ds L G N n c0 r (RClass C_Expression) (value_good ds L G St t w s))
    (ends_badly N n c0 r) (State N n)).
  unfold value_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M1 m1 p1 B1 C1 L1 W1 BA1 R1 F1.
  eapply (member_reference ds L G refuse); [exact B1 | exact C1 | exact BA1 | exact (gives_away _ _ _ _ _ W1 Abb Bb) | exact Abb | reflexivity | reflexivity |].
  intros M2 m2 p2 B2 C2 L2 W2 BA2 R2 F2. apply W2 in F1; [|exact R1]. clear M1 m1 B1 C1 L1 W1 W2 BA1 L2 a b A Ap Bb Abb BA N n B C0.
  eapply (member_scope ds L G refuse); [reflexivity | exact B2 | exact C2 | exact BA2 | apply refuses_text |].
  intros r' M0 M m p Er Mv B0 C0 Lm W BA. specialize (Vok r' Er). subst r. apply W in F1; [|exact R1]. apply W in F2; [|exact R2].
  clear M2 m2 B2 C2 BA2 Lm W.
  destruct (builder_at_parts ds L G _ _ _ _ BA) as (g & pc & pl & lv & hints & vt & xt & dt & rt & Lk & Ps & Kb).
  pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb).
  destruct (builder_limits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BA Lk) as (Lf & Rl & Fl).
  unfold enc_builder, enc_system in Lk.
  remember (enc_vars (svars St) hints) as vars eqn:Ev.
  assert (Nv : List.length vars = List.length (svars St)) by (subst vars; apply enc_vars_length; exact Hl).
  assert (Bv : (Z.of_nat (List.length vars) <= 4294967296)%Z) by (rewrite Nv; exact (proj1 SF)).
  remember (returns_well ds L G M0 m c0 r' (RClass C_Expression) (value_good ds L G St t w s)) as QQ eqn:HQ.
  remember (ends_badly M0 m c0 r') as EE eqn:HE.
  builder_run.
  eapply wp_pure; [eapply (normal_at ds L G _ _ c0 r' St _ t refuse normal_ok); [below_tac | lia | exact BA | gives_tac | exact Ft]
    | result_tac; shapes | intros].
  2: solve [raised].
  destruct Y as [(u & -> & (Fu & Eu)) | (u & -> & Ce)]; [|opened; builder_run; first [errs | raised]].
  builder_run.
  { (* In the map of values. *)
    cbn [value_row snd fst]. builder_run. all: try solve [raised].
    returned. split; [apply SF in Hf; exact Hf|]. exists rx, kx, ex. split; [reflexivity | split; [exact Hx|]].
    pose proof (value_row_fits _ _ _ _ _ _ _ _ _ TF Hn) as (Rf & Kf). split; [exact Rf | split; [exact Kf|]].
    exists 1. intros [|l'] Hl'; [lia|]. apply value_recorded. subst u. exact Hf. }
  all: try solve [raised].
  eapply wp_pure; [eapply (polynomial_at NativeKernelPolynomial.polynomial_refines_proof refuse _ _ _ u w s L); [below_tac | cbn [gives]; own_fetch | exact Fu | gives_tac | exact Fw | exact Lf | fetch_past]
    | result_tac; shapes | intros].
  all: try solve [raised].

  destruct Y as [(q & -> & (Ok & Eq & Pf)) | (q & -> & Ce)]; [|opened; builder_run; first [errs | raised]].
  assert (Nm : forall fs c, In (fs, c) (fst q) -> fs <> []) by (intros fs c; rewrite Eq; apply read_monomial).
  destruct q as [ms cz]. destruct Pf as (Sm & Rz & Fm & Dm). cbn [fst snd] in *.
  unfold enc_polynomial. cbn [fst snd].
  assert (Rw : Normalize.read w s u = (ms, cz)) by (symmetry; exact Eq). clear Eq.
  destruct ms as [|m1' ms'].
  { (* A constant. *)
    cbn [map List.length]. until_test. cbn [List.length Nat.eqb]. cbv iota. value_run.
    eapply wp_pure; [eapply (value_ok refuse _ _ w s cz); [below_tac | gives_tac | cbn [gives]; rewrite (wide_wrap cz) by exact (residue_wide w s cz Ok Rz); reflexivity | exact Ok | exact Rz] | result_tac; shapes | intros].
    2: solve [raised].
    pose proof (twrap_wide w s cz Ok (residue_wide w s cz Ok Rz)) as Ftz. remember (twrap w s cz) as tz eqn:Etz.
    assert (V1 : forall l, Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S l) St t w s =
        Some (with_value St w s u (enone tz), enone tz)) by (intros l; subst tz; eapply value_constant_model; [exact Eu | exact Hf | exact Rw]).
    assert (D1 : described St w s u (enone tz)) by (eapply value_described; [exact Eu | exact (V1 0) | reflexivity | apply SF]).
    assert (X1 : expr_same [] tz (enone tz)) by (split; [constructor | split; [apply Permutation_refl | reflexivity]]).
    destruct (parts_recorded _ _ _ _ _ _ _ _ _ _ _ _ _ Ps D1 Ok Fu X1 Logic.I Ftz) as [Pn _].
    value_run. all: try solve [raised].
    rewrite !(wide_wrap tz) by exact Ftz. specialize (Pn Kin).
    recorded_as (with_value St w s u (enone tz)) hints vt xt dt rt Pn.
    returned. split; [exact Ok|]. exists [], tz, (enone tz). split; [reflexivity | split; [exact X1 | split; [exact Logic.I | split; [exact Ftz|]]]].
    exists 1. intros [|l'] Hl'; [lia|]. apply V1. }
  assert (Many : m1' :: ms' <> []) by discriminate. remember (m1' :: ms') as ms eqn:Ems. clear m1' ms' Ems.
  destruct (single ms cz) as [fs|] eqn:Si.
  { (* The value is one variable's. *)
    destruct (single_shape _ _ _ Si) as [-> ->]. cbn [map List.length].
    until_test. decide_test. until_test.
    apply (wp_tested _ true); [value_run; split; reflexivity|]. value_run.
    cbn [every fst snd] in Fm. destruct Fm as ((Lfs & Tfs & _) & _).
    clear Kb Ps Vt Xt Dt Rt TF HF Fl Hl Nv.
    eapply (wp_method ds L G); [eapply (Vok _ _ c0 _ _ _ w s fs);
      [below_tac | lia | builder_here | gives_tac | part_apart | exact Ok | left; cbn [gives]; own_fetch | part_apart
      | exact (Nm fs 1%Z (or_introl eq_refl)) | exact Lfs | exact Tfs] | | |].
    all: called.
    all: try solve [raised].
    2: solve [value_run; first [errs | raised]].
    match goal with H : variable_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (ix & -> & (l1 & Vx)) end.
    match goal with H : builder_at _ c0 _ _ _ _ ?S |- _ => rename S into S1, H into BA1 end.
    destruct (builder_at_parts ds L G _ _ _ _ BA1) as (g1 & pc1 & pl1 & lv1 & hints1 & vt1 & xt1 & dt1 & rt1 & Lk1 & Ps1 & Kb1).
    pose proof Ps1 as (Hl1 & Vt1 & Xt1 & Dt1 & Rt1 & SF1 & TF1 & HF1 & _).
    unfold enc_builder, enc_system in Lk1. remember (enc_vars (svars S1) hints1) as vars1 eqn:Ev1.
    assert (V1 : forall l, l1 <= l -> Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S l) St t w s =
        Some (with_value S1 w s u (evar ix), evar ix)) by (intros l Hl'; eapply value_single_model; [exact Eu | exact Hf | exact Rw | apply Vx; exact Hl']).
    assert (D1 : described S1 w s u (evar ix)) by (eapply value_described; [exact Eu | exact (V1 l1 (le_n l1)) | reflexivity | apply SF]).
    assert (Fix_ : fits_index ix) by (apply (state_index_fits S1); [exact SF1 | eapply (variable_bound S1); [apply SF1|];
      destruct D1 as (_ & D1); rewrite Rw in D1; cbn [fst snd single Z.eqb Pos.eqb andb] in D1; destruct D1 as (i' & Fi' & Ei'); injection Ei' as <-; exact Fi']).
    destruct (parts_recorded _ _ _ _ _ _ _ _ _ _ _ _ _ Ps1 D1 Ok Fu (evar_same ix) (evar_rows_fit ix Fix_) ltac:(unfold fits_wide; cbn; lia)) as [Pn Pk].
    value_run. all: try solve [raised]. all: rewrite !(index_mod ix) by exact Fix_.
    { assert (Kn : builder_at N c0 ds L G r' (with_value S1 w s u (evar ix)))
        by (eapply kept_builder; [exact Lk1 | subst vars1; exact (Kb1 g1 _ _ _ _ _ _ _ (Pk eq_refl))]).
      clear BA1. returned. split; [exact Ok|]. exists [(ix, 1%Z)], 0%Z, (evar ix). split; [reflexivity | split; [apply evar_same | split; [apply evar_rows_fit; exact Fix_ | split; [unfold fits_wide; cbn; lia|]]]].
      exists (S l1). intros [|l'] Hl'; [lia|]. apply V1. lia. }
    specialize (Pn eq_refl). clear BA1. rename Kb1 into Kb.
    recorded_as (with_value S1 w s u (evar ix)) hints1 vt1 xt1 dt1 rt1 Pn.
    returned. split; [exact Ok|]. exists [(ix, 1%Z)], 0%Z, (evar ix). split; [reflexivity | split; [apply evar_same | split; [apply evar_rows_fit; exact Fix_ | split; [unfold fits_wide; cbn; lia|]]]].
    exists (S l1). intros [|l'] Hl'; [lia|]. apply V1. lia. }
  (* A sum. *)
  assert (Ne : Nat.eqb (List.length (map enc_monomial ms)) 0 = false) by (rewrite length_map; destruct ms; [congruence | reflexivity]).
  until_test. rewrite Ne. cbv iota. until_test.
  assert (Wcz : (-170141183460469231731687303715884105728 <= cz <= 170141183460469231731687303715884105727)%Z)
    by (pose proof (residue_wide w s cz Ok Rz) as H; unfold fits_wide in H; numerals; lia).
  apply (wp_tested _ false).
  { clear Ne. destruct ms as [|[fs cf] [|mono2 ms]]; [congruence | |].
    - cbn [map List.length single] in *. cbn [every snd] in Fm. destruct Fm as ((_ & _ & Rc & _) & _).
      assert (Wcf : (-170141183460469231731687303715884105728 <= cf <= 170141183460469231731687303715884105727)%Z)
        by (pose proof (residue_wide w s cf Ok Rc) as H; unfold fits_wide in H; numerals; lia).
      value_run. all: try (cbn [snd]; exact Wcf). all: try exact Wcz. all: try (split; reflexivity).
      all: try (split; [reflexivity|]). all: match goal with D : snd _ = 1%Z |- _ => cbn [snd] in D; subst cf end.
      all: cbn [Z.eqb Pos.eqb andb] in Si; destruct (cz =? 0)%Z; [discriminate Si | reflexivity].
    - repeat (first [element_step | builder_step]).
      { unfold fits_size in Sm. cbn [map List.length] in *. rewrite ?length_map. numerals. lia. }
      match goal with |- wp (if (Z.of_nat (List.length ?l) =? 1)%Z then _ else _) _ _ _ =>
        replace (Z.of_nat (List.length l) =? 1)%Z with false by (symmetry; apply Z.eqb_neq; cbn [map List.length]; lia) end.
      cbv iota. value_run. all: split; reflexivity. }
  value_run. all: try solve [raised].
  all: match goal with |- context [State (?a :: (?b, Cell ?gp ?poly) :: _) _] => remember (Cell gp poly) as POLY eqn:EP end.
  all: lazymatch goal with |- wp _ _ _ (State ((?a, Cell _ (VObj ?ce [(?ft, VMap ?o ?kk ?vv _); ?cst])) :: (?b, ?P1) :: ?key :: ?un :: _) ?nx) =>
    eapply (wp_each_element (fun i st => exists S1 ts rows N' g' nu,
      st = State ((a, Cell g' (VObj ce [(ft, VMap o kk vv (enc_terms rows)); cst])) :: (b, P1) :: key :: un :: N') nu /\
      gathered (signature_of ds) (body_of ds) G (S (max_term_depth L)) St w s ms i S1 ts rows /\
      moved c0 M0 N' /\ below m N' /\ builder_at N' c0 ds L G r' S1 /\
      fetch N' p1 = Some (enc_of_term t) /\ fetch N' p2 = Some (enc_int w (sign_number s)) /\ nx <= nu) [(b, P1)]) end.
  all: lazymatch goal with
    | |- fetch _ _ = _ => subst POLY; own_fetch
    | |- extends _ _ => apply extends_cell; cbn [memory]; lookup_tac
    | _ => idtac end.
  all: lazymatch goal with
    | |- exists _, _ => exists St, [], [], M; do 2 eexists; split; [reflexivity|]; split; [apply gathered_none|];
        split; [exact Mv | split; [exact B0 | split; [exact BA | split; [exact F1 | split; [exact F2 | lia]]]]]
    | |- forall (i : nat) (v : value), _ =>
        intros i v q s0 Hi Fq0 Rq (S1 & ts & rows & N1 & g1 & nu & -> & Ga & Mv1 & B1 & BA1 & Fa & Fb1 & Ln);
        clear Kb Ps Vt Xt Dt Rt TF HF Fl Hl Nv Ev Bv Lk Mv B0 BA F1 F2; rename Mv1 into Mv, Fa into F1, Fb1 into F2, B1 into B0, BA1 into BA;
        rewrite nth_error_map in Hi; destruct (nth_error ms i) as [[fs cf]|] eqn:En; [|discriminate Hi]; injection Hi as <-;
        pose proof (every_nth _ _ _ _ _ Fm En) as (Lfs & Tfs & Rc & _); pose proof (nth_error_In _ _ En) as Hin; cbn [fst snd] in Lfs, Tfs, Rc;
        pose proof (residue_wide w s cf Ok Rc) as Wcf; pose proof (proj1 (proj2 Ga)) as Ir;
        assert (Fq : forall M', lookup n1 M' = Some POLY -> fetch M' q = Some (enc_monomial (fs, cf)))
          by (intros M' H; unfold fetch in Fq0 |- *; rewrite Rq in *; cbn [root member extend is_dynamic at_cell lookup] in *;
              rewrite Nat.eqb_refl in Fq0; rewrite H; exact Fq0);
        clear Fq0; loop_run
    | |- _ => idtac end.
  (* LOOPS *)
  all: lazymatch goal with
    | |- forall s0 : state, _ => idtac
    | |- wp _ _ _ _ =>
        eapply (wp_method ds L G); [eapply (Vok _ _ c0 _ _ _ w s fs);
          [below_tac | lia | builder_here | gives_tac | part_apart | exact Ok | left; cbn [gives]; element_fetch | part_apart
          | exact (Nm fs cf Hin) | exact Lfs | exact Tfs] | | |] end.
  all: lazymatch goal with |- forall s0 : state, _ => idtac | |- _ => called end.
  all: try solve [raised].
  all: lazymatch goal with
    | |- forall s0 : state, _ => idtac
    | H : variable_good _ _ _ _ _ _ _ _ _ |- _ => idtac
    | |- _ => solve [loop_run; first [errs | raised]] end.
  all: lazymatch goal with
    | |- forall s0 : state, _ => idtac
    | H : variable_good _ _ _ _ _ _ _ _ _, BB : builder_at _ ?c _ _ _ _ ?S |- _ =>
        destruct H as (j & -> & Vj); rename S into S2;
        assert (Fc : fits_wide (Linear.centered w cf)) by (eapply centered_wide; eassumption);
        assert (Cst : consistent St) by (apply SF);
        assert (Fj : fits_index j) by (eapply variable_fits; [exact (proj1 (gathered_keeps _ _ _ _ _ _ _ _ Cst _ _ _ _ Ga)) | exact (builder_state_fits _ _ _ _ _ _ _ BB) | exact Vj]);
        destruct (gathered_next _ _ _ _ _ _ _ _ Cst Dm _ _ _ _ _ _ _ _ Ga En Vj Fj Fc) as (Hk & Ga');
        loop_run;
        try (eapply wp_pure; [eapply (centered_spec refuse _ _ w s cf); [below_tac | gives_tac | cbn [gives]; rewrite (wide_wrap cf) by exact Wcf; reflexivity | exact Ok | exact Wcf]
          | result_tac; shapes | intros; raised]; loop_run);
        do 4 (rewrite ?(convert_index j Fj), ?(index_mod j Fj), ?(convert_wide _ Wcf), ?(convert_wide _ Fc), ?(wide_wrap _ Wcf), ?(wide_wrap _ Fc), ?Hk; cbn [fst snd]; cbv iota; loop_run);
        try solve [raised];
        try (pose proof (unbounded_width _ _ Ok D) as W0; assert (E0 : Linear.centered w cf = cf) by (rewrite W0; reflexivity); rewrite E0 in Ga'; clear W0 E0) end.
  all: lazymatch goal with
    | Ga' : gathered _ _ _ _ _ _ _ _ (S _) ?S2 ?ts2 ?rows2, Mv : moved _ _ ?N2 |- exists _, _ =>
        rewrite ?(convert_wide _ Wcf), ?(convert_wide _ Fc);
        exists S2, ts2, rows2, N2; do 2 eexists; split;
        [rewrite ?insert_terms; reflexivity | split; [exact Ga' | split; [exact Mv | split; [exact B0 | split; [eassumption | split; [exact F1 | split; [exact F2 | lia]]]]]]]
    | |- _ => idtac end.
  (* EXITS *)
  all: intros s0 (S1 & ts & rows & N1 & g1 & nu & -> & Ga & Mv1 & B1 & BA1 & Fa & Fb1 & Ln).
  all: rewrite length_map in Ga; subst POLY; assert (Cst : consistent St) by (apply SF).
  all: clear Kb Ps Vt Xt Dt Rt TF HF Fl Rl Hl Nv Ev Bv Lk Mv B0 BA F1 F2 M; rename Mv1 into Mv, Fa into F1, Fb1 into F2, B1 into B0, BA1 into BA.
  all: destruct (builder_at_parts ds L G _ _ _ _ BA) as (g2 & pc2 & pl2 & lv2 & hints2 & vt2 & xt2 & dt2 & rt2 & Lk & Ps & Kb).
  all: pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF2 & TF & HF & _).
  all: unfold enc_builder, enc_system in Lk; remember (enc_vars (svars S1) hints2) as vars2 eqn:Ev.
  all: assert (Nv : List.length vars2 = List.length (svars S1)) by (subst vars2; apply enc_vars_length; exact Hl).
  all: assert (Bv : (Z.of_nat (List.length vars2) <= 4294967296)%Z) by (rewrite Nv; exact (proj1 SF2)).
  all: pose proof (residue_wide w s cz Ok Rz) as Fcz.
  { (* At z the sum is the value. *)
    pose proof (unbounded_width _ _ Ok D) as W0.
    destruct (gathered_exact _ _ _ _ _ _ _ _ Cst t u cz Eu Hf Rw Many Si S1 ts rows W0 Ga) as (X1 & D1 & (l1 & V1)).
    pose proof (proj2 (proj2 (proj2 Ga))) as Rf.
    destruct (parts_recorded _ _ _ _ _ _ _ _ _ _ _ _ _ Ps D1 Ok Fu X1 Rf Fcz) as [Pn Pk].
    value_run. all: try solve [raised].
    { assert (Kn : builder_at N1 c0 ds L G r' (with_value S1 w s u (mkE ts cz)))
        by (eapply kept_builder; [exact Lk | subst vars2; exact (Kb g2 _ _ _ _ _ _ _ (Pk eq_refl))]).
      clear BA. returned. split; [exact Ok|]. exists rows, cz, (mkE ts cz).
      split; [reflexivity | split; [exact X1 | split; [exact Rf | split; [exact Fcz | exists l1; exact V1]]]]. }
    specialize (Pn eq_refl). clear BA.
    recorded_as (with_value S1 w s u (mkE ts cz)) hints2 vt2 xt2 dt2 rt2 Pn.
    returned. split; [exact Ok|]. exists rows, cz, (mkE ts cz).
    split; [reflexivity | split; [exact X1 | split; [exact Rf | split; [exact Fcz | exists l1; exact V1]]]]. }
  pose proof (machine_not_zero _ _ D Ok) as W0.
  assert (Mw : machine_width w) by (destruct (admitted_cases _ _ Ok) as [[E _]|H]; [contradiction | exact H]).
  assert (Okw : int_ok w = true) by (unfold int_ok; apply andb_true_intro; split; apply Nat.leb_le; destruct Mw; lia).
  pose proof (proj2 (proj2 (proj2 Ga))) as Rf. pose proof (proj1 (proj2 Ga)) as Ir.
  pose proof (gathered_bound _ _ _ _ _ _ _ _ Cst _ _ _ _ Ga) as Bd.
  pose proof (centered_wide w s cz Ok Fcz) as Fkz.
  value_run. all: try solve [raised].
  rewrite ?(wide_wrap (Linear.centered w cz)) by exact Fkz.
  eapply wp_pure; [eapply (wrap_range_at ds L G refuse _ _ c0 r' S1 _ _ rows (Linear.centered w cz) w s);
      [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Rf | exact Fkz | exact Bd | gives_tac | part_apart | exact Okw]
    | result_tac; shapes | intros; raised].
  match goal with H : pair_of_wides _ |- _ => destruct H as (wl & wh & -> & Fwl & Fwh) end.
  value_run. all: try solve [raised]. all: try solve [errs].
  rewrite ?(wide_wrap wl) by exact Fwl. rewrite ?(wide_wrap wh) by exact Fwh.
  remember (mkE ts (Linear.centered w cz)) as e0 eqn:Ee0. remember (mkV RWrap w s u e0) as v0 eqn:Ev0.
  assert (Fk : fits_index (List.length (svars S1))) by (unfold fits_index; numerals; lia).
  match goal with |- context [update c0 (Cell ?g1 ?cont) N1] => set (CONT := cont);
    assert (Kn : builder_at (update c0 (Cell g1 CONT) N1) c0 ds L G r' (with_var S1 v0)) end.
  { assert (P1 : builder_parts r' (with_var S1 v0) (hints2 ++ [(wl, wh)]) vt2 xt2 dt2 rt2)
      by (subst v0; apply parts_var; [exact Ps | split; [exact Fw | exact Fu] | exact Ok | split; [exact Fwl | exact Fwh] | numerals; lia]).
    pose proof (Kb (S g2) _ _ _ _ _ _ _ P1) as P3. rewrite (enc_vars_snoc S1 hints2 v0 _ Hl), <- Ev in P3.
    subst v0. exact P3. }
  clear Kb Ps Vt Xt Dt Rt TF HF BA Hl.
  keep_state.

  assert (Cv : convert (KU 32) (Z.of_nat (List.length vars2)) = Z.of_nat (List.length (svars S1))) by (rewrite Nv; apply convert_index; exact Fk).
  rewrite ?Cv.
  remember (eplus e0 (List.length (svars S1)) (- modulus w)) as e1 eqn:Ee1.
  remember (bound (with_var S1 v0) e1 w s) as S2 eqn:ES2.
  destruct (gathered_wrapped _ _ _ _ _ _ _ _ Cst t u cz Eu Hf Rw Many Si S1 ts rows e0 e1 S2 W0 Ga Ee0 Ee1 ltac:(rewrite ES2, Ev0; reflexivity))
    as (Bk & Hk & X1 & D1 & (l1 & V1)).
  assert (Fm2 : fits_wide (- modulus w)) by (pose proof (machine_powers w Mw) as (P1 & P2); unfold modulus, fits_wide; lia).
  assert (Rf2 : rows_fit (rows ++ [(List.length (svars S1), (- modulus w)%Z)]))
    by (apply every_app; [exact Rf | split; [exact Fk | exact Fm2]]).
  clear e. value_run.
  { pose proof (machine_powers w Mw) as (P1 & P2). numerals. lia. }
  do 2 (loop_run; rewrite ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota). loop_run.
  all: try solve [raised].
  change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z. rewrite ?(convert_wide _ Fm2). rewrite ?(wide_wrap (- modulus w)) by exact Fm2.
  rewrite ?insert_terms, ?insert_last.
  repeat (first [apply NativeCxxOrder.wp_steady_here;
      [cbn [memory]; unfold currentN, CONT; rewrite ?(wide_wrap wl) by exact Fwl; rewrite ?(wide_wrap wh) by exact Fwh; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; reflexivity | idtac]
    | moved_by ltac:(cbn [memory]; unfold currentN, CONT; rewrite ?(wide_wrap wl) by exact Fwl; rewrite ?(wide_wrap wh) by exact Fwh; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; reflexivity)];
     cbv beta iota; rewrite ?Cv; loop_run; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota).
  value_run. all: try solve [raised].
  all: do 2 (rewrite ?Cv; loop_run; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota).
  all: loop_run. all: try solve [raised].
  all: change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z; rewrite ?(convert_wide _ Fm2), ?(wide_wrap (- modulus w)) by exact Fm2; rewrite ?insert_terms, ?insert_last.
  clearbody currentN. clear CONT.
  eapply (wp_method ds L G); [eapply (Bound _ _ c0 r' (with_var S1 v0) _ e1 _ w s);
    [below_tac | lia | builder_here | | gives_tac | part_apart | exact Ok] | | |].
  { do 2 eexists. split; [cbn [gives]; own_fetch|]. split; [part_apart|]. split; [apply same_equiv; exact X1 | split; [exact Rf2 | exact Fkz]]. }
  all: called.
  all: try solve [raised].
  2: solve [value_run; first [errs | raised]].
  match goal with H : builder_at ?N9 c0 _ _ _ _ _ |- _ => rename N9 into N2;
    assert (BA2 : builder_at N2 c0 ds L G r' S2) by (first [exact H | rewrite ES2; exact H | subst; exact H]); clear H end.
  destruct (builder_at_parts ds L G _ _ _ _ BA2) as (g3 & pc3 & pl3 & lv3 & hints3 & vt3 & xt3 & dt3 & rt3 & Lk3 & Ps3 & Kb).
  pose proof Ps3 as (Hl3 & Vt3 & Xt3 & Dt3 & Rt3 & SF3 & TF3 & HF3 & _).
  unfold enc_builder, enc_system in Lk3. remember (enc_vars (svars S2) hints3) as vars3 eqn:Ev3.
  destruct (parts_recorded _ _ _ _ _ _ _ _ _ _ _ _ _ Ps3 D1 Ok Fu X1 Rf2 Fkz) as [Pn Pk].
  value_run. all: try solve [raised].
  { assert (Kn : builder_at N2 c0 ds L G r' (with_value S2 w s u e1))
      by (eapply kept_builder; [exact Lk3 | subst vars3; exact (Kb g3 _ _ _ _ _ _ _ (Pk eq_refl))]).
    clear BA2. returned. split; [exact Ok|]. do 2 eexists. exists e1.
    split; [| split; [exact X1 | split; [exact Rf2 | split; [exact Fkz | exists l1; exact V1]]]]. reflexivity. }
  specialize (Pn eq_refl). clear BA2.
  recorded_as (with_value S2 w s u e1) hints3 vt3 xt3 dt3 rt3 Pn.
  returned. split; [exact Ok|]. do 2 eexists. exists e1.
  split; [| split; [exact X1 | split; [exact Rf2 | split; [exact Fkz | exists l1; exact V1]]]]. reflexivity.
Qed.

Lemma value_level : forall r, beneath (variable_at_level ds L G refuse) r -> value_at_level ds L G refuse r.
Proof.
  intros r Vok N n c0 St a t b w s B C0 BA A Ap Ft Bb Abb Fw.
  unfold member_call_at. apply wp_enter. rewrite <- original_value_code.
  exact (value_from_calls (kernel refuse (here "Builder::variable" 0))
    _ r Vok (original_bound ds L G refuse)
    N n c0 St a t b w s B C0 BA A Ap Ft Bb Abb Fw).
Qed.
End Value_of.
