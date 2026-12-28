(* Builder::variable: the variable of a product of factors, made where there is none. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Lemma evar_same : forall i, expr_same [(i, 1%Z)] 0 (evar i).
Proof. intros i. split; [repeat constructor | split; [apply Permutation_refl | reflexivity]]. Qed.
Lemma evar_rows_fit : forall i, fits_index i -> rows_fit [(i, 1%Z)].
Proof. intros i H. cbn [rows_fit every fst snd]. split; [split; [exact H | unfold fits_wide; cbn; lia] | exact Logic.I]. Qed.

(* A new variable, in the model. *)
Definition variable_registered (St : Linear.state) (w : nat) (s : bool) (k : term) : Linear.state :=
  bound (with_varmap (with_var St (mkV RValue w s k (enone 0))) w s k (List.length (svars St))) (evar (List.length (svars St))) w s.
Lemma variable_new_model : forall sig bodies G nf l St w s fs k, k = rfactors w s fs -> find_var (svarmap St) w s k = None ->
  Linear.variable sig bodies G nf (S l) St w s fs =
  let i := List.length (svars St) in let S2 := variable_registered St w s k in
  match fs, k with
  | [_], Prim OConvert w' s' [a] =>
      if Nat.eqb w' w && Bool.eqb s' s then
        match Linear.define_conversion sig bodies G nf l S2 i w s a with Some S3 => Some (S3, i) | None => None end
      else Some (S2, i)
  | [_], Prim o w' s' [a; b] =>
      if is_division o && Nat.eqb w' w && Bool.eqb s' s then
        match Linear.define_division sig bodies G nf l S2 w s a b with Some S3 => Some (S3, i) | None => None end
      else Some (S2, i)
  | _, _ => Some (S2, i)
  end.
Proof. intros sig bodies G nf l St w s fs k -> Hf. cbn [Linear.variable]. rewrite Hf. reflexivity. Qed.
Lemma sign_number_same : forall s s', sign_number s = sign_number s' -> s = s'.
Proof. intros [|] [|] H; try reflexivity; discriminate H. Qed.

Section Variables_of.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis compare_ok : compare_refines.
Hypothesis render_ok : render_factors_refines.

Lemma variable_from_calls : forall conversion divide bounds r,
  beneath (conversion_via ds L G conversion) r -> beneath (division_via ds L G divide) r ->
  bound_via ds L G bounds -> variable_via ds L G (variable_dispatch refuse conversion divide bounds) r.
Proof.
  intros conversion divide bounds r Cok Dok Bound N n c0 St a b w s fs B C0 BA A Ap Ok Bb Abb Nf Lf Ff.
  change (wp (variable_code refuse conversion divide bounds (RLoc (at_cell c0)) a b)
    (ends_well ds L G N n c0 r (RInt (KU 32)) (variable_good ds L G St w s fs))
    (ends_badly N n c0 r) (State N n)).
  unfold variable_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M1 m1 p1 B1 C1 L1 W1 BA1 R1 F1.
  eapply (member_terms ds L G refuse); [exact B1 | exact C1 | exact BA1 | exact (gives_terms_away _ _ _ _ _ W1 Abb Bb) | exact Nf | exact Ff | exact Abb |].
  intros M2 m2 p2 B2 C2 L2 W2 BA2 R2 F2. apply W2 in F1; [|exact R1]. clear M1 m1 B1 C1 L1 W1 W2 BA1 L2 a b A Ap Bb Abb BA N n B C0.
  eapply (member_scope ds L G refuse); [reflexivity | exact B2 | exact C2 | exact BA2 | apply refuses_text |].
  assert (Lfn : (Z.of_nat (List.length fs) < 9223372036854775808)%Z) by exact Lf.
  intros r' M0 M m p Er Mv B0 C0 Lm W BA. specialize (Cok r' Er). specialize (Dok r' Er). subst r. apply W in F1; [|exact R1]. apply W in F2; [|exact R2].
  clear M2 m2 B2 C2 BA2 Lm W.
  destruct (builder_at_parts ds L G _ _ _ _ BA) as (g & pc & pl & lv & hints & vt & xt & dt & rt & Lk & Ps & Kb).
  pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb).
  pose proof (int_ty_ok_width w s Ok) as Fw.
  unfold enc_builder, enc_system in Lk.
  remember (enc_vars (svars St) hints) as vars eqn:Ev.
  assert (Nv : List.length vars = List.length (svars St)) by (subst vars; apply enc_vars_length; exact Hl).
  assert (Bv : (Z.of_nat (List.length vars) <= 4294967296)%Z) by (rewrite Nv; exact (proj1 SF)).
  remember (returns_well ds L G M0 m c0 r' (RInt (KU 32)) (variable_good ds L G St w s fs)) as QQ eqn:HQ.
  remember (ends_badly M0 m c0 r') as EE eqn:HE.
  builder_run.
  all: try solve [rewrite ?update_update; raised].
  (* Found in the map of variables. *)
  - rewrite (var_row_index_fits _ _ _ _ _ _ _ _ _ TF Hn). returned.
    exists i. split; [reflexivity|]. subst k. exists 1. intros [|l'] Hl'; [lia|]. apply variable_found_model. exact Hf.
  - errs.
  - assert (Cv : convert (KU 32) (Z.of_nat (List.length vars)) = Z.of_nat (List.length vars))
      by (apply convert_in_kind, in_range; cbn [lowest highest]; numerals; lia).
    rewrite !Cv, Nv.
    set (S2 := with_varmap (with_var St (mkV RValue w s k (enone 0))) w s k (List.length (svars St))).
    match goal with |- context [update c0 (Cell ?g1 ?cont) M] => set (CONT := cont);
      assert (Kn : builder_at (update c0 (Cell g1 CONT) M) c0 ds L G r' S2) end.
    { pose proof (parts_var _ _ _ _ _ _ _ (mkV RValue w s k (enone 0)) (0%Z, 0%Z) Ps (conj Fw F) Ok
        ltac:(split; unfold fits_wide; cbn; lia) ltac:(numerals; lia)) as P1.
      pose proof (parts_varmap _ _ _ _ _ _ _ w s k (List.length (svars St)) (mkV RValue w s k (enone 0)) P1 Hf Fw F
        ltac:(unfold fits_index; numerals; lia) ltac:(cbn [svars with_var]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)
        eq_refl eq_refl eq_refl eq_refl) as P2.
      pose proof (Kb (S (S g)) _ _ _ _ _ _ _ P2) as P3.
      replace CONT with (enc_builder pc pl lv r' (enc_vars (svars S2) (hints ++ [(0%Z, 0%Z)])) S2
        (insert_at (keys_below (w, s, k) (map key_of vt)) (w, s, k, List.length (svars St)) vt) xt dt rt); [exact P3|].
      unfold CONT, enc_builder, enc_system, S2. rewrite map_insert_at. cbn [svars with_varmap].
      rewrite (enc_vars_snoc St hints _ _ Hl), <- Ev. reflexivity. }
    assert (Fi : fits_index (List.length (svars St))) by (unfold fits_index; numerals; lia).
    clearbody CONT. renew. remember (List.length (svars St)) as ix eqn:Eix. clear D Kb Ps Vt Xt Dt Rt TF HF Kin Ev Nv Bv Hl G0 Cv e.
    eapply (wp_method ds L G); [eapply (Bound _ _ c0 r' S2 _ (evar ix) _ w s);
      [below_tac | lia | builder_here | | gives_tac | exact R1 | exact Ok] | | |].
    { exists [(ix, 1%Z)], 0%Z. split; [gives_tac|]. split; [cbn [apart root at_cell]; lia|].
      split; [apply same_equiv, evar_same | split; [apply evar_rows_fit; exact Fi | unfold fits_wide; cbn; lia]]. }
    all: called.
    3: solve [raised].
    2: solve [builder_run; first [errs | raised]].
    builder_run.
    destruct k as [vi | lw ls lv0 | cd cts | po pw ps pts | pD pi pu | eD eu ex | fF fb | fo fT fts].
    all: try (cbn [term_fits] in F; destruct F as (Fpw & Fpl & Fpt); assert (Lpl : (Z.of_nat (List.length pts) < 9223372036854775808)%Z) by exact Fpl).
    all: builder_run.
    Ltac model_new := intros [|l'] Hl'; [lia|]; erewrite variable_new_model by eassumption; cbv zeta.
    (* No definition. *)
    all: try solve [
      rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia); returned; exists ix; split; [reflexivity|];
      exists 1; model_new; subst ix;
      destruct fs as [|f1 [|f2 fs]]; try reflexivity; cbn [List.length] in *; try lia;
      match goal with
      | po : op, pts : list term |- _ =>
          destruct pts as [|x1 [|x2 [|x3 pts]]]; destruct po; cbn [op_number List.length] in *; try lia; cbn [is_division andb]; try reflexivity;
          match goal with D0 : ?b = true <-> ?pw = ?w /\ _, D1 : ?b = false |- _ =>
            destruct (Nat.eqb_spec pw w); [|reflexivity]; match goal with |- context [Bool.eqb ?x ?y] => destruct (Bool.eqb_spec x y) end; [|reflexivity];
            exfalso; assert (b = true) by (apply D0; split; congruence); congruence end
      end].
    (* A conversion, and a quotient or remainder. *)
    all: assert (Same : pw = w /\ ps = s) by (destruct (proj1 D0 D1); split; [assumption | apply sign_number_same; assumption]);
      destruct Same as [-> ->]; clear D0 D1 b.
    all: assert (Len : List.length (svars (bound S2 (evar ix) w s)) = S ix)
      by (rewrite (proj1 (bound_tables S2 (evar ix) w s)); unfold S2; cbn [svars with_varmap with_var]; rewrite length_app; cbn [List.length]; lia).
    all: destruct fs as [|f1 [|f2 fs]]; cbn [List.length] in D; try lia; destruct po; cbn [op_number] in *; try lia.
    { destruct pts as [|x1 [|x2 pts]]; cbn [List.length] in *; try lia. cbn [every] in Fpt.
      eapply (wp_method ds L G); [eapply (Cok _ _ c0 _ _ ix _ w s x1);
        [below_tac | lia | builder_here
        | cbn [gives]; rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia); reflexivity
        | apart_here | exact Fi | lia | cbn [gives]; own_fetch | apart_here | exact Ok | tauto] | | |].
      all: called.
      3: solve [raised]. 2: solve [builder_run; first [errs | raised]].
      builder_run. rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia). returned. exists ix. split; [reflexivity|].
      match goal with X : eventually _ _ |- _ => destruct X as (l0 & X); exists (S l0); model_new; unfold variable_registered; rewrite <- Eix;
        cbn beta iota; rewrite Nat.eqb_refl, Bool.eqb_reflx; cbn [andb]; fold S2; rewrite (X l') by lia; reflexivity end. }
    all: destruct pts as [|x1 [|x2 [|x3 pts]]]; cbn [List.length] in *; try lia; cbn [every] in Fpt.
    all: match goal with K1 : Prim ?o _ _ _ = _ |- _ => 
      eapply (wp_method ds L G); [eapply (Dok _ _ c0 _ _ o w s x1 x2);
        [below_tac | lia | builder_here | reflexivity | cbn [gives]; own_fetch | apart_here | exact Ok | tauto | tauto] | | |] end.
      all: called.
    all: try solve [raised].
    all: builder_run; try solve [first [errs | raised]].
    all: rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia); returned; exists ix; split; [reflexivity|].
    all: match goal with X : eventually _ _ |- _ => destruct X as (l0 & X); exists (S l0); model_new; unfold variable_registered; rewrite <- Eix;
        cbn beta iota; rewrite Nat.eqb_refl, Bool.eqb_reflx; cbn [andb is_division]; fold S2; rewrite (X l') by lia; reflexivity end.
Qed.

Lemma variable_level : forall r, beneath (conversion_at_level ds L G refuse) r -> beneath (division_at_level ds L G refuse) r ->
  variable_at_level ds L G refuse r.
Proof.
  intros r Cok Dok N n c0 St a b w s fs B C0 BA A Ap Ok Bb Abb Nf Lf Ff.
  unfold member_call_at. apply wp_enter. rewrite <- original_variable_code.
  exact (variable_from_calls (kernel refuse (here "Builder::define_conversion" 0))
    (kernel refuse (here "Builder::define_division" 0)) _ r Cok Dok (original_bound ds L G refuse)
    N n c0 St a b w s fs B C0 BA A Ap Ok Bb Abb Nf Lf Ff).
Qed.
End Variables_of.
