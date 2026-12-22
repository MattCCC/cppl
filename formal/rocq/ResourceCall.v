(* The call rule (docs/SPEC.md MEM-019, MEM-020) and its soundness with the
   frame (MEM-016).

   A call hands over the part of the caller's resources its summary's
   precondition names, instantiated at the call (ResourceInstance.v), and
   keeps the rest as its frame. The callee is not executed here: what it does
   is the behaviour `call_defined`, `call_step` of ResourceStep.v, and the
   call rule is sound for every behaviour that meets its summary (`meets`):
   from any state where the precondition is valid with any concrete frame and
   the preconditions hold, the callee is memory-defined, keeps every block's
   size, storage and form, and ends, by each edge kind, in a state where the
   summary's outcome for that kind is valid with the same frame and the
   outcome's facts hold, and the leaf values of the frame's initialized
   chunks are unchanged (frame_keeps; what MEM-062 needs of a callee). The
   results land in the result variables, their old values move to the saved
   variables, the facts of the pointer results are dropped, and the frame comes
   back unchanged. The summary's versions are instantiated by a version map
   (vmap_state; check_call.cpp `with.versions`), which validity ignores.

   `call_sound` is the soundness of the call rule, `operation_sound` gathers
   every one of the 20 operations, and `derived_prefix_sound` is MEM-023 for
   a certificate whose every node is derived by the rules. Nothing here names
   a C++ construct. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceCertificateCoverage ResourceLocalSound
  ResourceComposition.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Results: values land in the result variables, old values in the saved.  *)

Section Results.
Context {Abs : Type}.

Lemma nth_update_other : forall (rho : list (val Abs)) i v x, x <> i ->
  nth x (update dflt rho i v) dflt = nth x rho dflt.
Proof.
  intros rho i v x H. rewrite nth_update.
  destruct (Nat.eqb x i) eqn:E; [apply Nat.eqb_eq in E; contradiction|reflexivity].
Qed.

Lemma nth_update_same : forall (rho : list (val Abs)) i v, nth i (update dflt rho i v) dflt = v.
Proof. intros rho i v. rewrite nth_update, Nat.eqb_refl. reflexivity. Qed.

Lemma save_all_other : forall ts ss (rho : list (val Abs)) x, ~ In x ss ->
  nth x (save_all rho ts ss) dflt = nth x rho dflt.
Proof.
  induction ts as [|t ts IH]; intros [|s ss] rho x H; cbn [save_all]; try reflexivity.
  rewrite IH by (intros Hi; apply H; right; exact Hi).
  apply nth_update_other. intros ->. apply H. left. reflexivity.
Qed.

Lemma save_all_saved : forall ts ss (rho : list (val Abs)) t s,
  NoDup ss -> (forall y, In y ts -> ~ In y ss) -> In (t, s) (combine ts ss) ->
  nth s (save_all rho ts ss) dflt = nth t rho dflt.
Proof.
  induction ts as [|t0 ts IH]; intros [|s0 ss] rho t s Nd Dj H; cbn [combine In] in H; try contradiction.
  cbn [save_all]. inversion Nd as [|? ? Ns0 Nss]; subst.
  destruct H as [E|H].
  - injection E as <- <-. rewrite save_all_other by exact Ns0. apply nth_update_same.
  - rewrite (IH ss (update dflt rho s0 (nth t0 rho dflt)) t s Nss
               (fun y Hy Hs => Dj y (or_intror Hy) (or_intror Hs)) H).
    apply nth_update_other. intros ->.
    exact (Dj s0 (or_intror (in_combine_l _ _ _ _ H)) (or_introl eq_refl)).
Qed.

Lemma assign_all_other : forall ts vs (rho : list (val Abs)) x, ~ In x ts ->
  nth x (assign_all rho ts vs) dflt = nth x rho dflt.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] rho x H; cbn [assign_all]; try reflexivity.
  rewrite IH by (intros Hi; apply H; right; exact Hi).
  apply nth_update_other. intros ->. apply H. left. reflexivity.
Qed.

Lemma assign_all_values : forall ts vs (rho : list (val Abs)), NoDup ts -> List.length ts = List.length vs ->
  map (fun t => nth t (assign_all rho ts vs) dflt) ts = vs.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] rho Nd L; cbn [List.length] in L; try discriminate; [reflexivity|].
  inversion Nd as [|? ? Nt Nts]; subst. cbn [map assign_all]. f_equal.
  - rewrite assign_all_other by exact Nt. apply nth_update_same.
  - apply IH; [exact Nts|lia].
Qed.

End Results.

Lemma lookup_combine_none : forall ts ss x, ~ In x ts -> lookup (combine ts ss) x = None.
Proof.
  induction ts as [|t ts IH]; intros [|s ss] x H; cbn [combine lookup]; try reflexivity.
  destruct (Nat.eqb t x) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply H; left; reflexivity|].
  apply IH. intros Hi. apply H. right. exact Hi.
Qed.

Lemma lookup_combine_in : forall ts ss x s, NoDup ts -> In (x, s) (combine ts ss) ->
  lookup (combine ts ss) x = Some s.
Proof.
  induction ts as [|t ts IH]; intros [|s0 ss] x s Nd H; cbn [combine In] in H; try contradiction.
  cbn [combine lookup]. inversion Nd as [|? ? Nt Nts]; subst.
  destruct H as [E|H].
  - injection E as <- <-. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb t x) eqn:E.
    + apply Nat.eqb_eq in E. subst. exfalso. exact (Nt (in_combine_l _ _ _ _ H)).
    + apply IH; assumption.
Qed.

Lemma in_combine_some : forall (ts ss : list nat) x, List.length ts = List.length ss -> In x ts ->
  exists s, In (x, s) (combine ts ss).
Proof.
  induction ts as [|t ts IH]; intros [|s ss] x L H; cbn [List.length] in L; try discriminate; [destruct H|].
  destruct H as [<-|H].
  - exists s. left. reflexivity.
  - destruct (IH ss x ltac:(lia) H) as [s' Hs']. exists s'. right. exact Hs'.
Qed.

(* The results renamed to the saved variables: every variable a state, a
   context or an argument mentions keeps its value under the renaming. *)
Lemma agree_results : forall {Abs} rs svs (rho rho' : list (val Abs)) (m : nat -> bool),
  NoDup rs -> NoDup svs -> List.length svs = List.length rs -> (forall s, In s svs -> ~ In s rs) ->
  (forall x, m x = true -> ~ In x svs) ->
  (forall x, ~ In x rs -> nth x rho' dflt = nth x (save_all rho rs svs) dflt) ->
  agree (combine rs svs) rho rho' m.
Proof.
  intros Abs rs svs rho rho' m Nr Ns L Dj Mf E x Mx. unfold target.
  destruct (in_dec Nat.eq_dec x rs) as [Inx|Out].
  - destruct (in_combine_some rs svs x (eq_sym L) Inx) as [s Hs].
    rewrite (lookup_combine_in rs svs x s Nr Hs).
    rewrite E by exact (Dj s (in_combine_r _ _ _ _ Hs)).
    apply save_all_saved; [exact Ns| |exact Hs]. intros y Hy Hys. exact (Dj y Hys Hy).
  - rewrite (lookup_combine_none rs svs x Out). rewrite E by exact Out. apply save_all_other. exact (Mf x Mx).
Qed.

(* ------------------------------------------------------------------------ *)
(* Pointer results.                                                          *)

Fixpoint overwrite_all (R : rstate) (ps : list pvar) : rstate :=
  match ps with
  | [] => R
  | p :: ps' => overwrite_all (overwrite R p) ps'
  end.

Lemma overwrite_all_keeps : forall ps R,
  rs_chunks (overwrite_all R ps) = rs_chunks R /\ rs_releases (overwrite_all R ps) = rs_releases R /\
  rs_guarded (overwrite_all R ps) = rs_guarded R /\ rs_extents (overwrite_all R ps) = rs_extents R.
Proof.
  induction ps as [|p ps IH]; intros R; cbn [overwrite_all]; [auto|].
  destruct (IH (overwrite R p)) as (A & B & C & D). rewrite A, B, C, D. auto.
Qed.

Lemma in_overwrite_all_provs : forall ps R f, In f (rs_provs (overwrite_all R ps)) ->
  In f (rs_provs R) /\ ~ In (pv_ptr f) ps.
Proof.
  induction ps as [|p ps IH]; intros R f H; cbn [overwrite_all] in H; [split; [exact H|intros []]|].
  destruct (IH _ _ H) as [H1 Out]. cbn [overwrite rs_provs] in H1. apply filter_In in H1 as [H1 Ne].
  split; [exact H1|]. intros [E|Hi]; [|exact (Out Hi)].
  subst. rewrite Nat.eqb_refl in Ne. discriminate.
Qed.

Lemma in_overwrite_all_null : forall ps R q, In q (rs_null (overwrite_all R ps)) ->
  In q (rs_null R) /\ ~ In q ps.
Proof.
  induction ps as [|p ps IH]; intros R q H; cbn [overwrite_all] in H; [split; [exact H|intros []]|].
  destruct (IH _ _ H) as [H1 Out]. cbn [overwrite rs_null] in H1. apply filter_In in H1 as [H1 Ne].
  split; [exact H1|]. intros [E|Hi]; [|exact (Out Hi)].
  subst. rewrite Nat.eqb_refl in Ne. discriminate.
Qed.

Lemma set_ptrs_other : forall ps vs M p, ~ In p ps -> mc_ptr (set_ptrs M ps vs) p = mc_ptr M p.
Proof.
  induction ps as [|q ps IH]; intros [|v vs] M p H; cbn [set_ptrs]; try reflexivity.
  rewrite IH by (intros Hi; apply H; right; exact Hi). cbn [set_ptr mc_ptr].
  destruct (Nat.eqb p q) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply H; left; reflexivity|reflexivity].
Qed.

Lemma set_ptrs_mem : forall ps vs M, mc_mem (set_ptrs M ps vs) = mc_mem M /\ mc_next (set_ptrs M ps vs) = mc_next M.
Proof.
  induction ps as [|q ps IH]; intros [|v vs] M; cbn [set_ptrs]; try (split; reflexivity).
  destruct (IH vs (set_ptr M q v)) as [A B]. rewrite A, B. split; reflexivity.
Qed.

Lemma set_ptrs_values : forall ps vs M, NoDup ps -> List.length ps = List.length vs ->
  map (mc_ptr (set_ptrs M ps vs)) ps = vs.
Proof.
  induction ps as [|q ps IH]; intros [|v vs] M Nd L; cbn [List.length] in L; try discriminate; [reflexivity|].
  inversion Nd as [|? ? Nq Nps]; subst. cbn [set_ptrs map]. f_equal.
  - rewrite set_ptrs_other by exact Nq. cbn [set_ptr mc_ptr]. rewrite Nat.eqb_refl. reflexivity.
  - apply IH; [exact Nps|lia].
Qed.

Lemma nth_map_lt : forall (A B : Type) (f : A -> B) l i d d', (i < List.length l)%nat ->
  nth i (map f l) d' = f (nth i l d).
Proof. intros. rewrite (nth_indep (map f l) d' (f d)) by (rewrite length_map; assumption). apply map_nth. Qed.

(* ------------------------------------------------------------------------ *)
(* Regions the callee creates.                                               *)

Fixpoint index_of (x : nat) (l : list nat) : option nat :=
  match l with
  | [] => None
  | y :: l' => if Nat.eqb y x then Some 0%nat else option_map S (index_of x l')
  end.

Lemma index_of_none : forall x l, ~ In x l -> index_of x l = None.
Proof.
  intros x l. induction l as [|y l IH]; intros H; cbn [index_of]; [reflexivity|].
  destruct (Nat.eqb y x) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply H; left; reflexivity|].
  rewrite IH; [reflexivity|]. intros Hi. apply H. right. exact Hi.
Qed.

Lemma index_of_nth : forall l i x, NoDup l -> nth_error l i = Some x -> index_of x l = Some i.
Proof.
  induction l as [|y l IH]; intros [|i] x Nd H; cbn [nth_error] in H; try discriminate; cbn [index_of].
  - injection H as ->. rewrite Nat.eqb_refl. reflexivity.
  - inversion Nd as [|? ? Ny Nl]; subst. destruct (Nat.eqb y x) eqn:E.
    + apply Nat.eqb_eq in E. subst. exfalso. apply Ny. exact (nth_error_In _ _ H).
    + rewrite (IH i x Nl H). reflexivity.
Qed.

(* The caller's interpretation after the call: fresh region i is what the
   callee's region base + i became; every other region is unchanged. *)
Definition fresh_interp (iota : rinterp) (fresh : list region) (base : nat) (iota_c : rinterp) : rinterp :=
  fun r => match index_of r fresh with Some i => iota_c (base + i)%nat | None => iota r end.

(* The callee keeps the interpretation of the regions it was given. *)
Definition fresh_ok (n : nat) (iota iota' : rinterp) : Prop := forall j, (j < n)%nat -> iota' j = iota j.

Definition after_regions (rm : list (region * generation)) (fresh : list region) : list (region * generation) :=
  rm ++ map (fun f => (f, 0%nat)) fresh.

Lemma rbase_after_lt : forall rm fresh j, (j < List.length rm)%nat -> rbase (after_regions rm fresh) j = rbase rm j.
Proof. intros rm fresh j Lt. unfold rbase, after_regions. apply app_nth1. exact Lt. Qed.

Lemma rbase_after_fresh : forall rm fresh j, (List.length rm <= j)%nat -> (j - List.length rm < List.length fresh)%nat ->
  rbase (after_regions rm fresh) j = (nth (j - List.length rm) fresh 0%nat, 0%nat).
Proof.
  intros rm fresh j Ge Hi. unfold rbase, after_regions. rewrite app_nth2 by exact Ge.
  exact (nth_map_lt _ _ _ _ _ 0%nat _ Hi).
Qed.

Lemma fresh_compose : forall iota iota_c' rm fresh j,
  NoDup fresh -> (forall f, In f fresh -> ~ In f (map fst rm)) ->
  fresh_ok (List.length rm) (rcompose iota rm) iota_c' ->
  (j < List.length rm + List.length fresh)%nat ->
  rcompose (fresh_interp iota fresh (List.length rm) iota_c') (after_regions rm fresh) j = iota_c' j.
Proof.
  intros iota iota_c' rm fresh j Nf Df Fo Hj. unfold rcompose at 1.
  destruct (Nat.lt_ge_cases j (List.length rm)) as [Lt|Ge].
  - rewrite (Fo j Lt), (rbase_after_lt rm fresh j Lt). unfold rcompose, fresh_interp.
    rewrite index_of_none; [reflexivity|].
    intros Hin. apply (Df _ Hin). unfold rbase. apply in_map. apply nth_In. exact Lt.
  - assert (Hi : (j - List.length rm < List.length fresh)%nat) by lia.
    rewrite (rbase_after_fresh rm fresh j Ge Hi). cbn [fst snd]. unfold fresh_interp.
    rewrite (index_of_nth fresh (j - List.length rm) _ Nf (nth_error_nth' fresh 0%nat Hi)).
    replace (List.length rm + (j - List.length rm))%nat with j by lia.
    rewrite Nat.add_0_r. destruct (iota_c' j); reflexivity.
Qed.

Lemma regions_in_all : forall (P : region -> Prop) S, (forall r, P r) -> regions_in P S.
Proof.
  intros P S H. split; [|split; [|split; [|split]]]; apply Forall_forall; intros; auto.
  split; [auto|]. split; [|split]; apply Forall_forall; intros; auto.
Qed.

Lemma regions_in_rename : forall P sg R, regions_in P R -> regions_in P (rename_state sg R).
Proof.
  intros P sg R (Rc & Rr & Rg & Rp & Rx). unfold regions_in.
  cbn [rename_state rs_chunks rs_releases rs_guarded rs_provs rs_extents].
  rewrite !Forall_map. split; [exact Rc|]. split; [exact Rr|]. split; [|split; [exact Rp|exact Rx]].
  eapply Forall_impl; [|exact Rg]. intros g (A & B & C & D).
  cbn [rename_guarded gd_prov gd_chunks gd_releases gd_extents rename_prov pv_region].
  rewrite !Forall_map. split; [exact A|]. split; [exact B|]. split; [exact C|exact D].
Qed.

Lemma regions_in_overwrite_all : forall P ps R, regions_in P R -> regions_in P (overwrite_all R ps).
Proof.
  intros P ps R (Rc & Rr & Rg & Rp & Rx). destruct (overwrite_all_keeps ps R) as (A & B & C & D).
  unfold regions_in. rewrite A, B, C, D. split; [exact Rc|]. split; [exact Rr|]. split; [exact Rg|].
  split; [|exact Rx]. apply Forall_forall. intros f Hf. rewrite Forall_forall in Rp.
  exact (Rp f (proj1 (in_overwrite_all_provs _ _ _ Hf))).
Qed.

(* ------------------------------------------------------------------------ *)
(* The frame comes back unchanged.                                           *)

Section Frame.
Context {Abs : Type} (I : interp Abs).

Lemma eff_chunks_rename : forall iota sg (rho rho' : list (val Abs)) M R,
  agree sg rho rho' (state_mentions R) -> eff_chunks I iota rho' M (rename_state sg R) = eff_chunks I iota rho M R.
Proof.
  intros iota sg rho rho' M R A.
  assert (Ac : forall c, In c (rs_chunks R ++ open_chunks M (rs_guarded R)) ->
                 agree sg rho rho' (fun x => chunk_mentions x c)).
  { intros c Hc. refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    apply in_app_iff in Hc as [Hc|Hc].
    - rewrite (existsb_in _ _ _ _ Hc Mx). reflexivity.
    - destruct (in_open_chunks _ _ _ Hc) as (g & Hg & _ & Hcg).
      assert (Mg : guarded_mentions x g = true).
      { unfold guarded_mentions. rewrite (existsb_in _ _ _ _ Hcg Mx). rewrite orb_true_r. reflexivity. }
      rewrite (existsb_in _ _ _ _ Hg Mg). rewrite !orb_true_r. reflexivity. }
  unfold eff_chunks. cbn [rename_state rs_chunks rs_guarded].
  rewrite open_chunks_rename, <- map_app, map_map. apply map_ext_in.
  intros c Hc. apply ichunk_rename. exact (Ac c Hc).
Qed.

Lemma eff_tokens_rename : forall iota sg M R, eff_tokens iota M (rename_state sg R) = eff_tokens iota M R.
Proof. intros. unfold eff_tokens. cbn [rename_state rs_releases rs_guarded]. now rewrite open_releases_rename. Qed.

Lemma facts_hold_rename : forall iota sg (rho rho' : list (val Abs)) M R,
  agree sg rho rho' (state_mentions R) -> facts_hold I iota rho M R -> facts_hold I iota rho' M (rename_state sg R).
Proof.
  intros iota sg rho rho' M R A (FP & FX & FN & FG).
  unfold facts_hold. cbn [rename_state rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [|split]].
  - rewrite Forall_map, Forall_forall in *. intros p Hp. refine (proj2 (prov_holds_rename I iota sg rho rho' M p _) (FP p Hp)).
    refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    rewrite (existsb_in _ _ _ _ Hp Mx). rewrite orb_true_r. reflexivity.
  - rewrite Forall_map, Forall_forall in *. intros e He. refine (proj2 (extent_holds_rename I iota sg rho rho' M e _) (FX e He)).
    refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    rewrite (existsb_in _ _ _ _ He Mx). rewrite orb_true_r. reflexivity.
  - exact FN.
  - rewrite Forall_map, Forall_forall in *. intros g Hg. destruct (FG g Hg) as [Same Open].
    assert (Mg : forall x, guarded_mentions x g = true -> state_mentions R x = true).
    { intros x Mx. unfold state_mentions. rewrite (existsb_in _ _ _ _ Hg Mx). rewrite orb_true_r. reflexivity. }
    split; [exact Same|]. unfold is_open. cbn [rename_guarded gd_ptr gd_prov gd_extents].
    intros O. destruct (Open O) as [Pv Xs]. split.
    + refine (proj2 (prov_holds_rename I iota sg rho rho' M (gd_prov g) _) Pv). refine (agree_weaken _ _ _ _ _ _ A).
      intros x Mx. apply Mg. unfold guarded_mentions. rewrite Mx. reflexivity.
    + rewrite Forall_map, Forall_forall in *. intros e He. refine (proj2 (extent_holds_rename I iota sg rho rho' M e _) (Xs e He)).
      refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. apply Mg. unfold guarded_mentions.
      rewrite (existsb_in _ _ _ _ He Mx). rewrite orb_true_r. reflexivity.
Qed.

Lemma facts_hold_overwrite_all : forall iota (rho : list (val Abs)) M ps R,
  facts_hold I iota rho M R -> facts_hold I iota rho M (overwrite_all R ps).
Proof.
  intros iota rho M ps R (FP & FX & FN & FG). destruct (overwrite_all_keeps ps R) as (_ & _ & C & D).
  unfold facts_hold. rewrite C, D. split; [|split; [exact FX|split; [|exact FG]]].
  - apply Forall_forall. intros f Hf. rewrite Forall_forall in FP. exact (FP f (proj1 (in_overwrite_all_provs _ _ _ Hf))).
  - apply Forall_forall. intros q Hq. rewrite Forall_forall in FN. exact (FN q (proj1 (in_overwrite_all_null _ _ _ Hq))).
Qed.

Lemma guarded_ptr_kept : forall (M M' : machine) prs gs,
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> forall g, In g gs -> gd_ptr g <> p) ->
  Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) gs.
Proof.
  intros M M' prs gs Pm U. apply Forall_forall. intros g Hg. apply Pm. intros Hp. exact (U _ Hp g Hg eq_refl).
Qed.

(* The frame read after the call, renamed and without the facts of the
   pointer results, is the frame read before it. *)
Lemma frame_after : forall iota iota' (rho rho' : list (val Abs)) M M' sg prs Rf,
  agree sg rho rho' (state_mentions Rf) -> regions_in (fun r => iota' r = iota r) Rf ->
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  frame_of I iota' rho' M' (overwrite_all (rename_state sg Rf) prs) = frame_of I iota rho M Rf.
Proof.
  intros iota iota' rho rho' M M' sg prs Rf A Rg Pm U.
  destruct (overwrite_all_keeps prs (rename_state sg Rf)) as (Kc & Kr & Kg & _).
  assert (Gp : Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded (rename_state sg Rf))).
  { cbn [rename_state rs_guarded]. rewrite Forall_map.
    exact (guarded_ptr_kept M M' prs (rs_guarded Rf) Pm (fun p Hp => U p Hp)). }
  unfold frame_of. f_equal.
  - unfold eff_chunks at 1. rewrite Kc, Kg. fold (eff_chunks I iota' rho' M' (rename_state sg Rf)).
    rewrite (eff_chunks_ext I iota iota' rho' M M' (rename_state sg Rf) (regions_in_rename _ sg Rf Rg) Gp).
    apply eff_chunks_rename. exact A.
  - unfold eff_tokens at 1. rewrite Kr, Kg. fold (eff_tokens iota' M' (rename_state sg Rf)).
    rewrite (eff_tokens_ext iota iota' M M' (rename_state sg Rf) (regions_in_rename _ sg Rf Rg) Gp).
    apply eff_tokens_rename.
Qed.

Lemma facts_after : forall iota iota' (rho rho' : list (val Abs)) M M' sg prs Rf,
  agree sg rho rho' (state_mentions Rf) -> regions_in (fun r => iota' r = iota r) Rf ->
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  mem_keeps (mc_mem M) (mc_mem M') ->
  facts_hold I iota rho M Rf -> facts_hold I iota' rho' M' (overwrite_all (rename_state sg Rf) prs).
Proof.
  intros iota iota' rho rho' M M' sg prs Rf A Rg Pm U K Fh.
  destruct (overwrite_all_keeps prs (rename_state sg Rf)) as (_ & _ & Kg & _).
  apply (facts_hold_ext I iota iota' rho' M M').
  - apply regions_in_overwrite_all, regions_in_rename, Rg.
  - split; [|split].
    + apply Forall_forall. intros f Hf. apply Pm. exact (proj2 (in_overwrite_all_provs _ _ _ Hf)).
    + apply Forall_forall. intros q Hq. apply Pm. exact (proj2 (in_overwrite_all_null _ _ _ Hq)).
    + rewrite Kg. cbn [rename_state rs_guarded]. rewrite Forall_map.
      exact (guarded_ptr_kept M M' prs (rs_guarded Rf) Pm (fun p Hp => U p Hp)).
  - exact K.
  - apply facts_hold_overwrite_all. exact (facts_hold_rename iota sg rho rho' M Rf A Fh).
Qed.

(* The callee's machine: its pointer variables hold the given values. *)
Definition cmach (ps : list pval) (mem : nat -> option allocation) (next : nat) : machine :=
  {| mc_ptr := fun i => nth i ps PNull; mc_mem := mem; mc_next := next |}.

(* An outcome of the callee, valid in the callee's view with the frame the
   call kept, gives the instantiated outcome with the returned frame valid in
   the caller. *)
Lemma outcome_valid : forall iota (rho rho' : list (val Abs)) M M' F Rf rm fresh iota_c' ml' pm' qs S sg prs mem' next',
  valid_in I iota_c' (map (eval Abs I rho') ml') (cmach qs mem' next') S (frame_union (frame_of I iota rho M Rf) F) ->
  regions_in (fun j => j < List.length rm + List.length fresh)%nat S ->
  ptrs_in (fun i => i < List.length pm')%nat S ->
  map (mc_ptr M') pm' = qs -> mc_mem M' = mem' ->
  fresh_ok (List.length rm) (rcompose iota rm) iota_c' -> NoDup fresh ->
  (forall f, In f fresh -> ~ In f (map fst rm)) ->
  agree sg rho rho' (state_mentions Rf) -> regions_in (fun r => ~ In r fresh) Rf ->
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  mem_keeps (mc_mem M) mem' -> facts_hold I iota rho M Rf ->
  valid_in I (fresh_interp iota fresh (List.length rm) iota_c') rho' M'
    (rs_union (inst_state ml' (after_regions rm fresh) pm' S) (overwrite_all (rename_state sg Rf) prs)) F.
Proof.
  intros iota rho rho' M M' F Rf rm fresh iota_c' ml' pm' qs S sg prs mem' next'
    Vc Rs Ps Eq Em Fo Nf Df A Rff Pm U K Fh.
  assert (Rg : regions_in (fun r => fresh_interp iota fresh (List.length rm) iota_c' r = iota r) Rf).
  { refine (regions_in_impl _ _ _ _ Rff). intros r Hr. unfold fresh_interp. rewrite index_of_none by exact Hr. reflexivity. }
  apply (valid_in_union I). split.
  - rewrite (frame_after iota _ rho rho' M M' sg prs Rf A Rg Pm U).
    apply inst_valid_to.
    refine (valid_in_ext I iota_c' _ _ (cmach qs mem' next') _ _ _ _ _ _ Vc).
    + refine (regions_in_impl _ _ _ _ Rs). intros j Hj. exact (fresh_compose iota iota_c' rm fresh j Nf Df Fo Hj).
    + refine (ptrs_in_impl _ _ _ _ Ps). intros i Hi. cbn [cview cmach mc_ptr]. rewrite <- Eq.
      symmetry. apply nth_map_lt. exact Hi.
    + cbn [cview cmach mc_mem]. exact Em.
  - apply (facts_after iota _ rho rho' M M' sg prs Rf A Rg Pm U); [rewrite Em; exact K|exact Fh].
Qed.

End Frame.

(* ------------------------------------------------------------------------ *)
(* Versions: a call instantiates the summary's version v as the caller's     *)
(* version nth v vm v. Validity does not depend on versions.                 *)

Definition vmap_version (vm : list version) (v : version) : version := nth v vm v.

Definition vmap_chunk (vm : list version) (c : chunk) : chunk := with_version c (vmap_version vm (ch_version c)).

Definition vmap_guarded (vm : list version) (g : guarded) : guarded :=
  {| gd_ptr := gd_ptr g; gd_prov := gd_prov g; gd_chunks := map (vmap_chunk vm) (gd_chunks g);
     gd_releases := gd_releases g; gd_extents := gd_extents g |}.

Definition vmap_stored (vm : list version) (s : stored) : stored :=
  {| sd_holder := vmap_chunk vm (sd_holder s); sd_opened := sd_opened s; sd_nullness := sd_nullness s;
     sd_owns := sd_owns s |}.

Definition vmap_state (vm : list version) (S : rstate) : rstate :=
  {| rs_chunks := map (vmap_chunk vm) (rs_chunks S); rs_releases := rs_releases S;
     rs_guarded := map (vmap_guarded vm) (rs_guarded S); rs_provs := rs_provs S;
     rs_extents := rs_extents S; rs_null := rs_null S; rs_stored := map (vmap_stored vm) (rs_stored S) |}.

Lemma open_chunks_vmap : forall M vm gs, open_chunks M (map (vmap_guarded vm) gs) = map (vmap_chunk vm) (open_chunks M gs).
Proof.
  intros M vm gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_chunks flat_map] in *. unfold open_chunks in IH. rewrite IH, map_app.
  unfold is_open. cbn [vmap_guarded gd_ptr gd_chunks]. destruct (is_null (mc_ptr M (gd_ptr g))); reflexivity.
Qed.

Lemma open_releases_vmap : forall M vm gs, open_releases M (map (vmap_guarded vm) gs) = open_releases M gs.
Proof.
  intros M vm gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_releases flat_map] in *. unfold open_releases in IH. rewrite IH. reflexivity.
Qed.

Section Versions.
Context {Abs : Type} (I : interp Abs).

Lemma valid_in_vmap : forall iota (rho : list (val Abs)) M vm S F,
  valid_in I iota rho M (vmap_state vm S) F <-> valid_in I iota rho M S F.
Proof.
  intros iota rho M vm S F. unfold valid_in, facts_hold, eff_chunks, eff_tokens.
  cbn [vmap_state rs_chunks rs_releases rs_guarded rs_provs rs_extents rs_null].
  rewrite open_chunks_vmap, open_releases_vmap, <- map_app, map_map, Forall_map. reflexivity.
Qed.

Lemma valid_in_union_vmap : forall iota (rho : list (val Abs)) M vm A B F,
  valid_in I iota rho M (rs_union (vmap_state vm A) B) F <-> valid_in I iota rho M (rs_union A B) F.
Proof.
  intros iota rho M vm A B F. rewrite !(valid_in_union I). rewrite (valid_in_vmap iota rho M vm A). reflexivity.
Qed.

End Versions.

(* ------------------------------------------------------------------------ *)
(* The rule.                                                                 *)

Definition call_frame (Rf : rstate) (rs svs : list lvar) (prs : list pvar) : rstate :=
  overwrite_all (rename_state (combine rs svs) Rf) prs.

(* The normal outcome: the summary's normal outcome instantiated with the
   results as further logical and pointer variables and the fresh regions,
   beside the frame; its facts join the renamed context. *)
Definition call_normal (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    : node_state :=
  nstate (rename_context (combine rs svs) G ++
            map (subst_prop (map (rename_term (combine rs svs)) ml ++ map Var rs) 0) (oc_facts (sm_normal sm)))
         (rs_union (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml ++ map Var rs)
                                              (after_regions rm fresh) (ptrs ++ prs) (oc_state (sm_normal sm))))
                   (call_frame Rf rs svs prs)).

(* The exceptional outcome: the summary's, without results; a summary with
   none gives a context that holds nowhere. *)
Definition call_thrown (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    : node_state :=
  match sm_exceptional sm with
  | Some oc =>
      nstate (rename_context (combine rs svs) G ++ map (subst_prop (map (rename_term (combine rs svs)) ml) 0) (oc_facts oc))
             (rs_union (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml) (after_regions rm fresh) ptrs
                                                  (oc_state oc)))
                       (call_frame Rf rs svs prs))
  | None => nstate (rename_context (combine rs svs) G ++ [PFalse]) (call_frame Rf rs svs prs)
  end.

(* The call of callee k by the summary sm (MEM-019): the arguments, ghost
   terms, regions with generation offsets, pointer arguments and version map
   instantiate the summary; the caller's resources are the instantiated
   precondition beside a frame Rf (hand-over); the preconditions are owed. *)
Inductive call_rule (k : nat) (sm : summary) :
    list prop -> rstate -> operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
| RCall : forall G R args ptrs rs svs prs gh rm fresh vm Rf,
    List.length args = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
    List.length ptrs = sm_pointers sm -> List.length rm = sm_regions sm -> List.length fresh = sm_fresh sm ->
    List.length svs = List.length rs -> List.length prs = sm_pointer_results sm ->
    guarded_wf (sm_pre sm) ->
    ptrs_in (fun i => i < sm_pointers sm)%nat (sm_pre sm) ->
    regions_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state (sm_normal sm)) ->
    ptrs_in (fun i => i < sm_pointers sm + sm_pointer_results sm)%nat (oc_state (sm_normal sm)) ->
    (forall oc, sm_exceptional sm = Some oc ->
       regions_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state oc) /\
       ptrs_in (fun i => i < sm_pointers sm)%nat (oc_state oc)) ->
    NoDup rs -> NoDup svs -> NoDup prs -> NoDup fresh ->
    (forall s, In s svs -> ~ In s rs /\ state_mentions Rf s = false /\ context_mentions G s = false /\
                           existsb (term_mentions s) (args ++ gh) = false) ->
    (forall p, In p prs -> ~ In p ptrs /\ unguarded Rf p) ->
    (forall f, In f fresh -> ~ In f (map fst rm)) ->
    regions_in (fun r => ~ In r fresh) Rf ->
    same_linear R (rs_union (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) Rf) ->
    facts_within (rs_union (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) Rf) R ->
    call_rule k sm G R (OCall k args ptrs rs svs prs)
      (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm))
      [(ENormal, call_normal sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf);
       (EExceptional, call_thrown sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf)].

(* What a call may leave of named contents (MEM-062; check_call.cpp `places`
   and `results`): no result or saved variable names a version's contents,
   and no version an outcome holds is instantiated as a named one. *)
Definition call_contents_ok (tbl : list (version * lvar)) (sm : summary) (rs svs : list lvar) (vm : list version) : Prop :=
  (forall x, In x rs -> unnamed tbl x) /\ (forall x, In x svs -> unnamed tbl x) /\
  (forall ch, In ch (held_chunks (oc_state (sm_normal sm))) -> contents_of tbl (vmap_version vm (ch_version ch)) = None) /\
  (forall oc, sm_exceptional sm = Some oc -> forall ch, In ch (held_chunks (oc_state oc)) ->
     contents_of tbl (vmap_version vm (ch_version ch)) = None).

(* The same rule in a function with the contents table tbl, its fresh
   regions named: a checked function's call binds fresh regions at or above
   its contract's regions (check_call.cpp), which therefore keep their
   interpretation across the call. *)
Inductive call_rule_with (tbl : list (version * lvar)) (fresh : list region) (k : nat) (sm : summary) :
    list prop -> rstate -> operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
| RCallWith : forall G R args ptrs rs svs prs gh rm vm Rf,
    List.length args = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
    List.length ptrs = sm_pointers sm -> List.length rm = sm_regions sm -> List.length fresh = sm_fresh sm ->
    List.length svs = List.length rs -> List.length prs = sm_pointer_results sm ->
    guarded_wf (sm_pre sm) ->
    ptrs_in (fun i => i < sm_pointers sm)%nat (sm_pre sm) ->
    regions_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state (sm_normal sm)) ->
    ptrs_in (fun i => i < sm_pointers sm + sm_pointer_results sm)%nat (oc_state (sm_normal sm)) ->
    (forall oc, sm_exceptional sm = Some oc ->
       regions_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state oc) /\
       ptrs_in (fun i => i < sm_pointers sm)%nat (oc_state oc)) ->
    NoDup rs -> NoDup svs -> NoDup prs -> NoDup fresh ->
    (forall s, In s svs -> ~ In s rs /\ state_mentions Rf s = false /\ context_mentions G s = false /\
                           existsb (term_mentions s) (args ++ gh) = false) ->
    (forall p, In p prs -> ~ In p ptrs /\ unguarded Rf p) ->
    (forall f, In f fresh -> ~ In f (map fst rm)) ->
    regions_in (fun r => ~ In r fresh) Rf ->
    same_linear R (rs_union (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) Rf) ->
    facts_within (rs_union (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) Rf) R ->
    call_contents_ok tbl sm rs svs vm ->
    call_rule_with tbl fresh k sm G R (OCall k args ptrs rs svs prs)
      (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm))
      [(ENormal, call_normal sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf);
       (EExceptional, call_thrown sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf)].

Lemma call_rule_with_rule : forall tbl fresh k sm G R op ow outs,
  call_rule_with tbl fresh k sm G R op ow outs -> call_rule k sm G R op ow outs.
Proof. intros tbl fresh k sm G R op ow outs H. destruct H. econstructor; eassumption. Qed.

Lemma call_rule_with_op : forall tbl fresh k sm G R op ow outs, call_rule_with tbl fresh k sm G R op ow outs ->
  exists args ptrs rs svs prs, op = OCall k args ptrs rs svs prs.
Proof. intros tbl fresh k sm G R op ow outs H. destruct H. do 5 eexists. reflexivity. Qed.

Lemma call_contents_nil : forall sm rs svs vm, call_contents_ok [] sm rs svs vm.
Proof.
  intros sm rs svs vm. split; [|split; [|split]].
  - intros x _ w E. discriminate E.
  - intros x _ w E. discriminate E.
  - intros ch _. reflexivity.
  - intros oc _ ch _. reflexivity.
Qed.

Lemma call_rule_fresh : forall k sm G R op ow outs,
  call_rule k sm G R op ow outs -> exists fresh, call_rule_with [] fresh k sm G R op ow outs.
Proof.
  intros k sm G R op ow outs H. destruct H. eexists. econstructor; try eassumption. apply call_contents_nil.
Qed.

(* ------------------------------------------------------------------------ *)
(* Soundness.                                                                *)

Section Call.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* Callee k meets the summary sm: for all argument and ghost values, from a
   state where the precondition is valid with any frame F and the
   preconditions hold, it is memory-defined, and each of its ends keeps every
   block, keeps the leaf values of F's initialized chunks (frame_keeps, which
   MEM-062 needs: a caller's named contents in the frame stay what they were),
   keeps the next block fresh, and is an outcome the summary has for its edge
   kind, valid with the same F, the given regions interpreted as before. *)
Definition meets (k : nat) (sm : summary) : Prop :=
  forall vals gh ps mem next iota F,
    List.length vals = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
    List.length ps = sm_pointers sm -> machine_ok (cmach ps mem next) ->
    valid_in I iota (vals ++ gh) (cmach ps mem next) (sm_pre sm) F ->
    sat I (vals ++ gh) (sm_preconditions sm) ->
    call_defined k vals ps mem next /\
    forall e vs ps' mem' next', call_step k vals ps mem next e vs ps' mem' next' ->
      mem_keeps mem mem' /\ frame_keeps F mem mem' /\ machine_ok (cmach ps mem' next') /\
      ((e = ENormal /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
          valid_in I iota' (vals ++ gh ++ vs) (cmach (ps ++ ps') mem' next') (oc_state (sm_normal sm)) F /\
          sat I (vals ++ gh ++ vs) (oc_facts (sm_normal sm))) \/
       (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
          valid_in I iota' (vals ++ gh) (cmach ps mem' next') (oc_state oc) F /\ sat I (vals ++ gh) (oc_facts oc))).

Lemma step_call_inv : forall rho M k args ptrs rs svs prs e rho' M',
  step I call_step rho M (OCall k args ptrs rs svs prs) e rho' M' ->
  exists vs ps' mem' next',
    call_step k (map (eval Abs I rho) args) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M) e vs ps' mem' next' /\
    ((e = ENormal /\ List.length vs = List.length rs /\ List.length ps' = List.length prs /\
      rho' = assign_all (save_all rho rs svs) rs vs /\ M' = set_ptrs (with_mem M mem' next') prs ps') \/
     (e = EExceptional /\ rho' = save_all rho rs svs /\ M' = with_mem M mem' next')).
Proof.
  intros rho M k args ptrs rs svs prs e rho' M' St. inversion St; subst.
  - do 4 eexists. split; [eassumption|]. left. repeat split; assumption.
  - do 4 eexists. split; [eassumption|]. right. repeat split.
Qed.

(* MEM-019 with MEM-016: the call rule is sound for every callee that meets
   its summary; every block keeps its size, storage and form, and every region
   but the fresh ones keeps its interpretation. *)
Theorem call_sound_with : forall tbl fresh k sm G R op ow outs, meets k sm -> call_rule_with tbl fresh k sm G R op ow outs ->
  rule_sound_in I call_defined call_step (fun r => ~ In r fresh) G R op ow outs.
Proof.
  intros tbl fresh k sm G R op ow outs Mt Rule.
  destruct Rule as [G R args ptrs rs svs prs gh rm vm Rf La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Lin Fw _].
  assert (Kp : forall iota iota_c' r, ~ In r fresh -> fresh_interp iota fresh (List.length rm) iota_c' r = iota r).
  { intros iota0 iota_c0 r Hr. unfold fresh_interp. rewrite index_of_none by exact Hr. reflexivity. }
  intros iota rho M F Ok V SG Ow.
  pose proof (valid_in_arrive I iota rho M R _ F Lin Fw V) as V1.
  apply (valid_in_union_vmap I) in V1. apply (valid_in_union I) in V1 as [VP FRf].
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
    unfold owed_all in Ow. rewrite Forall_map in Ow. unfold sat. rewrite Forall_map. exact Ow. }
  destruct (Mt (map (eval Abs I rho) args) (map (eval Abs I rho) gh) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
              (rcompose iota rm) (frame_union (frame_of I iota rho M Rf) F)) as [Def Post].
  { rewrite length_map. exact La. }
  { rewrite length_map. exact Lg. }
  { rewrite length_map. exact Lp. }
  { exact Ok. }
  { exact VC'. }
  { exact Sp. }
  split; [exact Def|].
  intros e rho' M' St.
  destruct (step_call_inv rho M k args ptrs rs svs prs e rho' M' St) as (vs & ps' & mem' & next' & Cs & Shape).
  destruct (Post e vs ps' mem' next' Cs) as (Keep & _ & Okn & Out).
  assert (Ag : forall rho1 : list (val Abs), (forall x, ~ In x rs -> nth x rho1 dflt = nth x (save_all rho rs svs) dflt) ->
            forall m : nat -> bool, (forall x, m x = true -> ~ In x svs) -> agree (combine rs svs) rho rho1 m).
  { intros rho1 E m Hm. apply agree_results; try assumption. intros s Hs. exact (proj1 (Sv s Hs)). }
  assert (Aml : forall rho1 : list (val Abs), (forall x, ~ In x rs -> nth x rho1 dflt = nth x (save_all rho rs svs) dflt) ->
            map (eval Abs I rho1) (map (rename_term (combine rs svs)) (args ++ gh)) =
            map (eval Abs I rho) args ++ map (eval Abs I rho) gh).
  { intros rho1 E. rewrite map_map, <- map_app. apply map_ext_in. intros t Ht. apply (eval_rename I).
    apply (Ag rho1 E). intros x Mx Hx. destruct (Sv x Hx) as (_ & _ & _ & Nm).
    rewrite (existsb_in _ _ _ _ Ht Mx) in Nm. discriminate. }
  assert (Actx : forall rho1 : list (val Abs), (forall x, ~ In x rs -> nth x rho1 dflt = nth x (save_all rho rs svs) dflt) ->
            sat I rho1 (rename_context (combine rs svs) G)).
  { intros rho1 E.
    assert (Hm : forall x, context_mentions G x = true -> ~ In x svs).
    { intros x Mx Hx. destruct (Sv x Hx) as (_ & _ & Ng & _). congruence. }
    apply (proj2 (sat_rename I (combine rs svs) rho rho1 G (Ag rho1 E _ Hm))). exact SG. }
  assert (Afr : forall rho1 : list (val Abs), (forall x, ~ In x rs -> nth x rho1 dflt = nth x (save_all rho rs svs) dflt) ->
            agree (combine rs svs) rho rho1 (state_mentions Rf)).
  { intros rho1 E. apply (Ag rho1 E). intros x Mx Hx. destruct (Sv x Hx) as (_ & Nr' & _). congruence. }
  assert (Up : forall p, In p prs -> unguarded Rf p) by (intros p Hp; exact (proj2 (Pr p Hp))).
  rewrite <- Lr in Sn. rewrite <- Lf in Sn.
  destruct Shape as [(-> & Lvs & Lps & -> & ->)|(-> & -> & ->)].
  - (* the normal edge *)
    destruct Out as [(_ & iota_c' & Fo & Vn & Sfn)|(Ex & _)]; [|discriminate].
    rewrite <- Lr in Fo.
    assert (E1 : forall x, ~ In x rs -> nth x (assign_all (save_all rho rs svs) rs vs) dflt = nth x (save_all rho rs svs) dflt).
    { intros x Hx. apply assign_all_other. exact Hx. }
    assert (Eml : map (eval Abs I (assign_all (save_all rho rs svs) rs vs))
                    (map (rename_term (combine rs svs)) (args ++ gh) ++ map Var rs) =
                  map (eval Abs I rho) args ++ map (eval Abs I rho) gh ++ vs).
    { assert (Ev : map (eval Abs I (assign_all (save_all rho rs svs) rs vs)) (map Var rs) = vs).
      { rewrite map_map. cbn [eval]. apply assign_all_values; [exact Nr|]. exact (eq_sym Lvs). }
      rewrite map_app, (Aml _ E1), Ev. symmetry. apply app_assoc. }
    split; [rewrite (proj1 (set_ptrs_mem prs ps' (with_mem M mem' next'))); exact Keep|].
    exists (call_normal sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf). split; [reflexivity|].
    split; [|split].
    + unfold call_normal. cbn [ns_context nstate]. apply sat_app. split; [exact (Actx _ E1)|].
      apply (proj2 (sat_subst I _ _ _)). rewrite <- Eml in Sfn. exact Sfn.
    + intros b Hb. destruct (set_ptrs_mem prs ps' (with_mem M mem' next')) as [Em En].
      rewrite Em. apply Okn. rewrite En in Hb. exact Hb.
    + exists (fresh_interp iota fresh (List.length rm) iota_c'). split; [intros r Hr; exact (Kp iota iota_c' r Hr)|].
      unfold call_normal. cbn [ns_resources nstate]. apply (valid_in_union_vmap I).
      destruct (set_ptrs_mem prs ps' (with_mem M mem' next')) as [Em _].
      refine (outcome_valid I iota rho _ M _ F Rf rm fresh iota_c' _ (ptrs ++ prs) (map (mc_ptr M) ptrs ++ ps')
                (oc_state (sm_normal sm)) (combine rs svs) prs mem' next' _ Sn _ _ Em Fo Nf Df (Afr _ E1) Rff _ Up Keep FRf).
      * rewrite <- Eml in Vn. exact Vn.
      * refine (ptrs_in_impl _ _ _ _ Spn). intros i Hi. rewrite length_app. lia.
      * rewrite map_app. f_equal.
        -- apply map_ext_in. intros p Hp. rewrite set_ptrs_other; [reflexivity|].
           intros Hq. exact (proj1 (Pr p Hq) Hp).
        -- apply set_ptrs_values; [exact Np|lia].
      * intros p Hp. rewrite set_ptrs_other by exact Hp. reflexivity.
  - (* the exceptional edge *)
    destruct Out as [(Ex & _)|(_ & oc & Eoc & iota_c' & Fo & Ve & Sfe)]; [discriminate|].
    rewrite <- Lr in Fo. destruct (Se oc Eoc) as [Seo Spe]. rewrite <- Lr, <- Lf in Seo.
    assert (E1 : forall x, ~ In x rs -> nth x (save_all rho rs svs) dflt = nth x (save_all rho rs svs) dflt)
      by reflexivity.
    split; [exact Keep|].
    exists (call_thrown sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf). split; [reflexivity|].
    unfold call_thrown. rewrite Eoc. split; [|split].
    + cbn [ns_context nstate]. apply sat_app. split; [exact (Actx _ E1)|].
      apply (proj2 (sat_subst I _ _ _)). rewrite <- (Aml _ E1) in Sfe. exact Sfe.
    + exact Okn.
    + exists (fresh_interp iota fresh (List.length rm) iota_c'). split; [intros r Hr; exact (Kp iota iota_c' r Hr)|].
      cbn [ns_resources nstate]. apply (valid_in_union_vmap I).
      refine (outcome_valid I iota rho (save_all rho rs svs) M (with_mem M mem' next') F Rf rm fresh iota_c' _ ptrs
                (map (mc_ptr M) ptrs)
                (oc_state oc) (combine rs svs) prs mem' next' _ Seo _ _ eq_refl Fo Nf Df (Afr _ E1) Rff _ Up Keep FRf).
      * rewrite <- (Aml _ E1) in Ve. exact Ve.
      * refine (ptrs_in_impl _ _ _ _ Spe). intros i Hi. lia.
      * reflexivity.
      * intros p _. reflexivity.
Qed.

(* The lane-5 statement, unchanged. *)
Theorem call_sound : forall k sm G R op ow outs, meets k sm -> call_rule k sm G R op ow outs ->
  rule_sound I call_defined call_step G R op ow outs.
Proof.
  intros k sm G R op ow outs Mt Rule. destruct (call_rule_fresh k sm G R op ow outs Rule) as [fresh Rw].
  exact (rule_sound_in_sound I call_defined call_step _ G R op ow outs (call_sound_with [] fresh k sm G R op ow outs Mt Rw)).
Qed.

(* Every one of the 20 operations: a node derived by a rule of
   ResourceJudgment.rule (Assume under its boundary's trust assumption), by
   the call rule for a callee that meets its summary, or a Return or Unwind,
   which have no transition, is sound with the frame. *)
Definition node_derived (G : list prop) (R : rstate) (op : operation) (ow : list (option prop))
    (outs : list (edge_kind * node_state)) : Prop :=
  (rule [] G R op ow outs /\ (forall granted boundary, op = OAssume granted boundary -> boundary_holds I R granted)) \/
  (exists k sm, meets k sm /\ call_rule k sm G R op ow outs) \/
  (((exists ts ps, op = OReturn ts ps) \/ op = OUnwind) /\ ow = [] /\ outs = []).

Theorem operation_sound : forall G R op ow outs, node_derived G R op ow outs ->
  rule_sound I call_defined call_step G R op ow outs.
Proof.
  intros G R op ow outs [[H B]|[(k & sm & Mt & H)|(H & -> & ->)]].
  - exact (rule_node_sound I call_defined call_step G R op ow outs H B).
  - exact (call_sound k sm G R op ow outs Mt H).
  - exact (exit_sound I call_defined call_step G R op H).
Qed.

(* A certificate whose every node is derived by the rules, with what each
   node owes entailed by its context and a sound proof for each edge. *)
Definition certificate_derived (fc : function_certificate) : Prop :=
  forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
    exists ow outs,
      node_derived (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
      entails I (ns_context (np_input np)) (fun rho => owed_all I rho ow) /\
      forall j ed, nth_error (n_edges nd) j = Some ed ->
        exists s, out_for outs (e_kind ed) = Some s /\
          forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
            edge_proof_sound I fc ep s (e_target ed).

Lemma certificate_derived_sound : forall fc, certificate_derived fc -> certificate_sound I call_defined call_step fc.
Proof.
  intros fc D n nd np Hn Hnp. destruct (D n nd np Hn Hnp) as (ow & outs & Nd & Ent & Edges).
  exists ow, outs. split; [apply operation_sound, Nd|]. split; [exact Ent|exact Edges].
Qed.

(* MEM-023: from a valid entry state, every finite execution prefix of a
   function whose certificate is complete and derived by the rules keeps the
   certificate's invariant and reaches no undefined operation. *)
Theorem derived_prefix_sound : forall fc F n0 rho0 M0 n rho M,
  structurally_covered fc = true -> certificate_derived fc -> invariant I fc F n0 rho0 M0 ->
  exec I call_step (fc_program fc) n0 rho0 M0 n rho M ->
  invariant I fc F n rho M /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I call_defined rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M C D Inv X.
  exact (prefix_sound I call_defined call_step fc F n0 rho0 M0 n rho M C (certificate_derived_sound fc D) Inv X).
Qed.

End Call.
