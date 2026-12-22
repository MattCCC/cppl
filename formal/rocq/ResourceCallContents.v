(* The call rule keeps the contents of a version (docs/SPEC.md MEM-019,
   MEM-062).

   call_sound_c: a call by a summary its callee meets (ResourceCall.meets,
   with its frame clause) is sound with contents (rule_sound_c) under the
   call rule with the caller's contents table (call_rule_with tbl): the
   frame's initialized chunks keep their leaf values, so their named contents
   still hold; no result or saved variable names contents, so every named
   variable keeps its value; and no version an outcome holds is instantiated
   as a named one (call_contents_ok), so the callee's chunks claim no named
   contents. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceCertificateCoverage ResourceLocalSound
  ResourceComposition ResourceCall ResourceContents.

Open Scope Z_scope.

Lemma held_vmap : forall vm ml rm pm S ch, In ch (held_chunks (vmap_state vm (inst_state ml rm pm S))) ->
  exists ch0, In ch0 (held_chunks S) /\ ch_version ch = vmap_version vm (ch_version ch0).
Proof.
  intros vm ml rm pm S ch H. unfold held_chunks in *. cbn [vmap_state inst_state rs_chunks rs_guarded] in H.
  apply in_app_or in H as [H|H].
  - apply in_map_iff in H as (c1 & <- & H). apply in_map_iff in H as (c0 & <- & H).
    exists c0. split; [apply in_or_app; left; exact H|reflexivity].
  - apply in_flat_map in H as (g1 & Hg1 & H). apply in_map_iff in Hg1 as (g0 & <- & Hg0).
    apply in_map_iff in Hg0 as (g & <- & Hg). cbn [vmap_guarded inst_guarded gd_chunks] in H.
    apply in_map_iff in H as (c1 & <- & H). apply in_map_iff in H as (c0 & <- & H).
    exists c0. split; [apply in_or_app; right; apply in_flat_map; exists g; split; assumption|reflexivity].
Qed.

Lemma regions_in_chunk : forall (P : region -> Prop) M R ch, regions_in P R ->
  In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> P (fp_region (ch_fp ch)).
Proof.
  intros P M R ch (Rc & _ & Rg & _) H. apply in_app_or in H as [H|H].
  - rewrite Forall_forall in Rc. exact (Rc ch H).
  - apply in_open_chunks in H as (g & Hg & _ & Hc). rewrite Forall_forall in Rg.
    destruct (Rg g Hg) as (_ & Gc & _). rewrite Forall_forall in Gc. exact (Gc ch Hc).
Qed.

(* A chunk of the frame after the call is a chunk of the frame before it,
   renamed. *)
Lemma frame_chunk_after : forall (M M' : machine) Rf rs svs prs ch,
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  In ch (rs_chunks (call_frame Rf rs svs prs) ++ open_chunks M' (rs_guarded (call_frame Rf rs svs prs))) ->
  exists ch0, ch = rename_chunk (combine rs svs) ch0 /\ In ch0 (rs_chunks Rf ++ open_chunks M (rs_guarded Rf)).
Proof.
  intros M M' Rf rs svs prs ch Pm U H. unfold call_frame in H.
  destruct (overwrite_all_keeps prs (rename_state (combine rs svs) Rf)) as (Kc & _ & Kg & _).
  rewrite Kc, Kg in H. cbn [rename_state rs_chunks rs_guarded] in H.
  rewrite open_chunks_rename, <- map_app in H. apply in_map_iff in H as (ch0 & <- & H).
  exists ch0. split; [reflexivity|].
  rewrite (open_chunks_ptrs M M' (rs_guarded Rf)) in H; [exact H|].
  exact (guarded_ptr_kept M M' prs (rs_guarded Rf) Pm (fun p Hp => U p Hp)).
Qed.

Section CallContents.
Context {Abs : Type} (I : interp Abs).

(* An outcome of a call: what the callee hands back names no contents, and
   the frame's named contents hold after the call as before it. *)
Lemma call_outcome_contents : forall tbl iota iota' (rho rho' : list (val Abs)) M M' R Rf A rs svs prs,
  contents_ok I tbl iota rho M R ->
  incl (rs_chunks Rf) (rs_chunks R) -> incl (rs_guarded Rf) (rs_guarded R) ->
  (forall ch, In ch (held_chunks A) -> contents_of tbl (ch_version ch) = None) ->
  (forall x, In x rs -> unnamed tbl x) -> (forall x, In x svs -> unnamed tbl x) ->
  (forall c, ~ In c rs -> ~ In c svs -> nth c rho' dflt = nth c rho dflt) ->
  agree (combine rs svs) rho rho' (state_mentions Rf) ->
  regions_in (fun r => iota' r = iota r) Rf ->
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  frame_keeps (frame_of I iota rho M Rf) (mc_mem M) (mc_mem M') ->
  contents_ok I tbl iota' rho' M' (rs_union A (call_frame Rf rs svs prs)).
Proof.
  intros tbl iota iota' rho rho' M M' R Rf A rs svs prs Cn Ic Ig Na Urs Usv Nth Ag Rg Pm U Fk.
  intros ch c Hin St Nm i Ii.
  cbn [rs_union rs_chunks rs_guarded] in Hin. rewrite open_chunks_app in Hin.
  assert (Fr : In ch (rs_chunks (call_frame Rf rs svs prs) ++ open_chunks M' (rs_guarded (call_frame Rf rs svs prs)))).
  { apply in_app_or in Hin as [Hin|Hin]; apply in_app_or in Hin as [Hin|Hin].
    - exfalso. rewrite (Na ch (in_or_app _ _ _ (or_introl Hin))) in Nm. discriminate.
    - apply in_or_app. left. exact Hin.
    - exfalso. apply in_open_chunks in Hin as (g & Hg & _ & Hc).
      assert (Hh : In ch (held_chunks A)) by (unfold held_chunks; apply in_or_app; right; apply in_flat_map; exists g; split; assumption).
      rewrite (Na ch Hh) in Nm. discriminate.
    - apply in_or_app. right. exact Hin. }
  destruct (frame_chunk_after M M' Rf rs svs prs ch Pm U Fr) as (ch0 & -> & Hin0).
  cbn [rename_chunk ch_state ch_version] in St, Nm.
  assert (Ac : agree (combine rs svs) rho rho' (fun x => chunk_mentions x ch0)).
  { refine (agree_weaken _ _ _ _ _ _ Ag). intros x Mx. cbv beta in Mx. unfold state_mentions.
    apply in_app_iff in Hin0 as [Hc|Hc].
    - rewrite (existsb_in _ _ _ _ Hc Mx). reflexivity.
    - destruct (in_open_chunks _ _ _ Hc) as (g & Hg & _ & Hcg).
      assert (Mg : guarded_mentions x g = true).
      { unfold guarded_mentions. rewrite (existsb_in _ _ _ _ Hcg Mx). rewrite orb_true_r. reflexivity. }
      rewrite (existsb_in _ _ _ _ Hg Mg). rewrite !orb_true_r. reflexivity. }
  pose proof (ichunk_rename I iota (combine rs svs) rho rho' ch0 Ac) as Eq.
  assert (Elo : value Abs I rho' (fp_lo (ch_fp (rename_chunk (combine rs svs) ch0))) = value Abs I rho (fp_lo (ch_fp ch0)))
    by exact (f_equal cc_lo Eq).
  assert (Ehi : value Abs I rho' (fp_hi (ch_fp (rename_chunk (combine rs svs) ch0))) = value Abs I rho (fp_hi (ch_fp ch0)))
    by exact (f_equal cc_hi Eq).
  rewrite Elo, Ehi in Ii.
  assert (HinR : In ch0 (rs_chunks R ++ open_chunks M (rs_guarded R))).
  { apply in_app_or in Hin0 as [H|H]; apply in_or_app; [left; exact (Ic _ H)|right].
    apply in_open_chunks in H as (g & Hg & Op & Hc). unfold open_chunks. apply in_flat_map.
    exists g. split; [exact (Ig _ Hg)|]. rewrite Op. exact Hc. }
  destruct (Cn ch0 c HinR St Nm i Ii) as (a & Ha & Va).
  assert (Hcc : In (ichunk I iota rho ch0) (fr_chunks (frame_of I iota rho M Rf))) by (apply in_map; exact Hin0).
  destruct (Fk _ Hcc St i Ii a Ha) as (a' & Ha' & Va').
  pose proof (regions_in_chunk _ M Rf ch0 Rg Hin0) as Er. cbv beta in Er.
  exists a'. cbn [rename_chunk ch_fp fp_region].
  rewrite Er. split; [exact Ha'|].
  rewrite Va', Va. symmetry. apply Nth.
  - intros Hc. exact (Urs c Hc _ Nm).
  - intros Hc. exact (Usv c Hc _ Nm).
Qed.

Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* MEM-019 with MEM-016 and MEM-062: the call rule with the caller's contents
   table is sound with contents for every callee that meets its summary; the
   regions but the fresh ones keep their interpretation. *)
Theorem call_sound_c : forall tbl fresh k sm G R op ow outs, meets I call_defined call_step k sm ->
  call_rule_with tbl fresh k sm G R op ow outs ->
  rule_sound_c I call_defined call_step tbl (fun r => ~ In r fresh) G R op ow outs.
Proof.
  intros tbl fresh k sm G R op ow outs Mt Rule.
  pose proof (call_sound_with I call_defined call_step tbl fresh k sm G R op ow outs Mt Rule) as RS.
  destruct Rule as [G R args ptrs rs svs prs gh rm vm Rf La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Lin Fw (Urs & Usv & Cno & Cne)].
  intros iota rho M F Ok V Cn SG OW.
  destruct (RS iota rho M F Ok V SG OW) as [D Nx]. split; [exact D|].
  intros e rho' M' St _.
  destruct (Nx e rho' M' St) as (K & s & Hs & S1 & O1 & iota' & Kp & V1).
  (* The callee's view, as in call_sound_with. *)
  pose proof (valid_in_arrive I iota rho M R _ F Lin Fw V) as V0.
  apply (valid_in_union_vmap I) in V0. apply (valid_in_union I) in V0 as [VP _].
  pose proof (inst_valid_from I iota rho M (args ++ gh) rm ptrs (sm_pre sm) _ Wf VP) as VC.
  rewrite map_app in VC.
  assert (VC' : valid_in I (rcompose iota rm) (map (eval Abs I rho) args ++ map (eval Abs I rho) gh)
                  (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)) (sm_pre sm)
                  (frame_union (frame_of I iota rho M Rf) F)).
  { refine (valid_in_ext I _ (rcompose iota rm) _ (cview M ptrs) (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M))
      _ _ _ _ eq_refl VC).
    - apply regions_in_all. intros r. reflexivity.
    - refine (ptrs_in_impl _ _ _ _ Pn). intros i Hi. cbn [cmach cview mc_ptr].
      apply nth_map_lt. lia. }
  assert (Sp : sat I (map (eval Abs I rho) args ++ map (eval Abs I rho) gh) (sm_preconditions sm)).
  { rewrite <- map_app. apply (proj1 (sat_subst I rho (args ++ gh) _)).
    unfold owed_all in OW. rewrite Forall_map in OW. unfold sat. rewrite Forall_map. exact OW. }
  destruct (Mt (map (eval Abs I rho) args) (map (eval Abs I rho) gh) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
              (rcompose iota rm) (frame_union (frame_of I iota rho M Rf) F)) as [_ Post].
  { rewrite length_map. exact La. }
  { rewrite length_map. exact Lg. }
  { rewrite length_map. exact Lp. }
  { exact Ok. }
  { exact VC'. }
  { exact Sp. }
  destruct (step_call_inv I call_step rho M k args ptrs rs svs prs e rho' M' St) as (vs & ps' & mem' & next' & Cs & Shape).
  destruct (Post e vs ps' mem' next' Cs) as (_ & Fk & _).
  assert (Mm : mc_mem M' = mem').
  { destruct Shape as [(_ & _ & _ & _ & ->)|(_ & _ & ->)]; [|reflexivity].
    rewrite (proj1 (set_ptrs_mem prs ps' (with_mem M mem' next'))). reflexivity. }
  assert (Pm : forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p).
  { intros p Hp. destruct Shape as [(_ & _ & _ & _ & ->)|(_ & _ & ->)]; [|reflexivity].
    rewrite set_ptrs_other by exact Hp. reflexivity. }
  assert (Nth : forall c, ~ In c rs -> ~ In c svs -> nth c rho' dflt = nth c rho dflt).
  { intros c Hr Hv. destruct Shape as [(_ & _ & _ & -> & _)|(_ & -> & _)].
    - rewrite assign_all_other by exact Hr. apply save_all_other. exact Hv.
    - apply save_all_other. exact Hv. }
  assert (Ag : agree (combine rs svs) rho rho' (state_mentions Rf)).
  { apply agree_results; try assumption.
    - intros s0 Hs0. exact (proj1 (Sv s0 Hs0)).
    - intros x Mx Hx. destruct (Sv x Hx) as (_ & Nr' & _). congruence.
    - intros x Hx. destruct Shape as [(_ & _ & _ & -> & _)|(_ & -> & _)]; [|reflexivity].
      apply assign_all_other. exact Hx. }
  assert (Rg : regions_in (fun r => iota' r = iota r) Rf).
  { refine (regions_in_impl _ _ _ _ Rff). intros r Hr. exact (Kp r Hr). }
  assert (Up : forall p, In p prs -> unguarded Rf p) by (intros p Hp; exact (proj2 (Pr p Hp))).
  destruct Lin as (Pc & _ & Pg).
  assert (Ic : incl (rs_chunks Rf) (rs_chunks R)).
  { intros c Hc. apply (Permutation_in _ (Permutation_sym Pc)). cbn [rs_union rs_chunks]. apply in_or_app. right. exact Hc. }
  assert (Ig : incl (rs_guarded Rf) (rs_guarded R)).
  { intros g Hg. apply (Permutation_in _ (Permutation_sym Pg)). cbn [rs_union rs_guarded]. apply in_or_app. right. exact Hg. }
  assert (FkR : frame_keeps (frame_of I iota rho M Rf) (mc_mem M) (mc_mem M')).
  { rewrite Mm. intros c Hc. exact (Fk c (in_or_app _ _ _ (or_introl Hc))). }
  split; [exact K|]. split; [rewrite Mm; exact (frame_keeps_union_r _ F _ _ Fk)|].
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [exact Kp|]. split; [exact V1|].
  assert (Gen : forall A, (forall ch, In ch (held_chunks A) -> contents_of tbl (ch_version ch) = None) ->
            contents_ok I tbl iota' rho' M' (rs_union A (call_frame Rf rs svs prs))).
  { intros A Na. exact (call_outcome_contents tbl iota iota' rho rho' M M' R Rf A rs svs prs Cn Ic Ig Na Urs Usv Nth Ag
                          Rg Pm Up FkR). }
  destruct Shape as [(-> & _)|(-> & _)]; cbn [out_for edge_kind_eqb] in Hs; injection Hs as <-.
  - unfold call_normal. cbn [ns_resources nstate]. apply Gen.
    intros ch Hch. destruct (held_vmap _ _ _ _ _ ch Hch) as (ch0 & H0 & ->). exact (Cno ch0 H0).
  - unfold call_thrown. destruct (sm_exceptional sm) as [oc|] eqn:Eoc; cbn [ns_resources nstate].
    + apply Gen. intros ch Hch. destruct (held_vmap _ _ _ _ _ ch Hch) as (ch0 & H0 & ->). exact (Cne oc eq_refl ch0 H0).
    + intros ch c Hin St0 Nm i Ii.
      refine (Gen empty_state _ ch c _ St0 Nm i Ii); [intros ch' []|].
      cbn [rs_union rs_chunks rs_guarded app empty_state]. exact Hin.
Qed.

(* The edge kinds a call may leave by, for a callee that meets its summary:
   the normal one, and the exceptional one only where the summary has an
   exceptional outcome (check_call.cpp `edges` requires exactly these). *)
Theorem call_kind : forall tbl fresh k sm G R op ow outs, meets I call_defined call_step k sm ->
  call_rule_with tbl fresh k sm G R op ow outs ->
  forall iota rho M F, machine_ok M -> valid_in I iota rho M R F -> sat I rho G -> owed_all I rho ow ->
  forall e rho' M', step I call_step rho M op e rho' M' ->
  e = ENormal \/ (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc).
Proof.
  intros tbl fresh k sm G R op ow outs Mt Rule.
  destruct Rule as [G R args ptrs rs svs prs gh rm vm Rf La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Lin Fw _].
  intros iota rho M F Ok V SG OW e rho' M' St.
  pose proof (valid_in_arrive I iota rho M R _ F Lin Fw V) as V0.
  apply (valid_in_union_vmap I) in V0. apply (valid_in_union I) in V0 as [VP _].
  pose proof (inst_valid_from I iota rho M (args ++ gh) rm ptrs (sm_pre sm) _ Wf VP) as VC.
  rewrite map_app in VC.
  assert (VC' : valid_in I (rcompose iota rm) (map (eval Abs I rho) args ++ map (eval Abs I rho) gh)
                  (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)) (sm_pre sm)
                  (frame_union (frame_of I iota rho M Rf) F)).
  { refine (valid_in_ext I _ (rcompose iota rm) _ (cview M ptrs) (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M))
      _ _ _ _ eq_refl VC).
    - apply regions_in_all. intros r. reflexivity.
    - refine (ptrs_in_impl _ _ _ _ Pn). intros i Hi. cbn [cmach cview mc_ptr].
      apply nth_map_lt. lia. }
  assert (Sp : sat I (map (eval Abs I rho) args ++ map (eval Abs I rho) gh) (sm_preconditions sm)).
  { rewrite <- map_app. apply (proj1 (sat_subst I rho (args ++ gh) _)).
    unfold owed_all in OW. rewrite Forall_map in OW. unfold sat. rewrite Forall_map. exact OW. }
  destruct (Mt (map (eval Abs I rho) args) (map (eval Abs I rho) gh) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
              (rcompose iota rm) (frame_union (frame_of I iota rho M Rf) F)) as [_ Post].
  { rewrite length_map. exact La. }
  { rewrite length_map. exact Lg. }
  { rewrite length_map. exact Lp. }
  { exact Ok. }
  { exact VC'. }
  { exact Sp. }
  destruct (step_call_inv I call_step rho M k args ptrs rs svs prs e rho' M' St) as (vs & ps' & mem' & next' & Cs & _).
  destruct (Post e vs ps' mem' next' Cs) as (_ & _ & _ & [(-> & _)|(-> & oc & Eoc & _)]).
  - left. reflexivity.
  - right. split; [reflexivity|]. exists oc. exact Eoc.
Qed.

End CallContents.
