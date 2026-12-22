(* Soundness of the rules that allocate, release and test storage
   (docs/SPEC.md MEM-008, MEM-012, MEM-014, MEM-016; RFC 0031 section 5):
   Acquire with both outcomes (success, and failure as an exceptional exit or
   as a null result), Release (by its form, at any generation, a second
   release undefined), and TestNull with the guarded-resource rule.

   Each named theorem states one of the cases the maintainer requires to be
   handled explicitly: allocation failure by an exceptional exit
   (acquire_throw_unchanged) and by null (acquire_null_valid), null
   capabilities (guarded_dropped_null, null_fact_no_provenance,
   null_no_access), resource invalidation after a release
   (release_invalidates, released_no_access). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceJudgment ResourceUpdate.

Open Scope Z_scope.

Lemma rupdate_same : forall iota r x, rupdate iota r x r = x.
Proof. intros. unfold rupdate. now rewrite Nat.eqb_refl. Qed.

(* Resources of the guarded entries whose pointer is open. *)
Definition open_sel {A : Type} (M : machine) (sel : guarded -> list A) (gs : list guarded) : list A :=
  flat_map (fun g => if is_open M g then sel g else []) gs.

Lemma open_sel_split : forall (A : Type) M (sel : guarded -> list A) p gs,
  Permutation (open_sel M sel gs)
              (open_sel M sel (filter (of_ptr p) gs) ++ open_sel M sel (filter (fun g => negb (of_ptr p g)) gs)).
Proof.
  intros A M sel p gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [filter]. unfold open_sel in *. cbn [flat_map].
  destruct (of_ptr p g); cbn [negb flat_map].
  - rewrite <- app_assoc. apply Permutation_app_head. exact IH.
  - eapply perm_trans; [apply Permutation_app_head; exact IH|].
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma open_sel_mine_open : forall (A : Type) M (sel : guarded -> list A) p gs,
  is_null (mc_ptr M p) = false -> open_sel M sel (filter (of_ptr p) gs) = flat_map sel (filter (of_ptr p) gs).
Proof.
  intros A M sel p gs N. induction gs as [|g gs IH]; [reflexivity|].
  cbn [filter]. destruct (of_ptr p g) eqn:E; [|exact IH].
  unfold open_sel in *. cbn [flat_map]. rewrite IH.
  unfold is_open. unfold of_ptr in E. apply Nat.eqb_eq in E. rewrite E, N. reflexivity.
Qed.

Lemma open_sel_mine_closed : forall (A : Type) M (sel : guarded -> list A) p gs,
  is_null (mc_ptr M p) = true -> open_sel M sel (filter (of_ptr p) gs) = [].
Proof.
  intros A M sel p gs N. induction gs as [|g gs IH]; [reflexivity|].
  cbn [filter]. destruct (of_ptr p g) eqn:E; [|exact IH].
  unfold open_sel in *. cbn [flat_map]. rewrite IH.
  unfold is_open. unfold of_ptr in E. apply Nat.eqb_eq in E. rewrite E, N. reflexivity.
Qed.

Lemma in_mine : forall p gs g, In g (filter (of_ptr p) gs) -> In g gs /\ gd_ptr g = p.
Proof.
  intros p gs g H. apply filter_In in H as [H E]. unfold of_ptr in E. apply Nat.eqb_eq in E. auto.
Qed.

Lemma in_filter_in : forall (A : Type) (f : A -> bool) xs x, In x (filter f xs) -> In x xs.
Proof. intros A f xs x H. apply filter_In in H as [H _]. exact H. Qed.

Section Alloc.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* TestNull and the guarded-resource rule (MEM-014; RFC 0031 section 5).     *)

(* Where the pointer is not null, its guarded resources are held. *)
Theorem guarded_open_not_null : forall iota rho M R F p,
  is_null (mc_ptr M p) = false -> valid_in I iota rho M R F -> valid_in I iota rho M (open_guarded R p) F.
Proof.
  intros iota rho M R F p N [V (FP & FX & FN & FG)].
  assert (Pc : Permutation (eff_chunks I iota rho M R) (eff_chunks I iota rho M (open_guarded R p))).
  { unfold eff_chunks, open_guarded. cbn [rs_chunks rs_guarded]. apply Permutation_map.
    rewrite <- app_assoc. apply Permutation_app_head.
    change (open_chunks M (rs_guarded R)) with (open_sel M gd_chunks (rs_guarded R)).
    change (open_chunks M (filter (fun g => negb (of_ptr p g)) (rs_guarded R)))
      with (open_sel M gd_chunks (filter (fun g => negb (of_ptr p g)) (rs_guarded R))).
    eapply perm_trans; [apply (open_sel_split _ M gd_chunks p (rs_guarded R))|].
    rewrite (open_sel_mine_open _ M gd_chunks p (rs_guarded R) N). reflexivity. }
  assert (Pt : Permutation (eff_tokens iota M R) (eff_tokens iota M (open_guarded R p))).
  { unfold eff_tokens, open_guarded. cbn [rs_releases rs_guarded]. apply Permutation_map.
    rewrite <- app_assoc. apply Permutation_app_head.
    change (open_releases M (rs_guarded R)) with (open_sel M gd_releases (rs_guarded R)).
    change (open_releases M (filter (fun g => negb (of_ptr p g)) (rs_guarded R)))
      with (open_sel M gd_releases (filter (fun g => negb (of_ptr p g)) (rs_guarded R))).
    eapply perm_trans; [apply (open_sel_split _ M gd_releases p (rs_guarded R))|].
    rewrite (open_sel_mine_open _ M gd_releases p (rs_guarded R) N). reflexivity. }
  assert (Open : forall g, In g (filter (of_ptr p) (rs_guarded R)) ->
                   prov_holds I iota rho M (gd_prov g) /\ Forall (extent_holds I iota rho M) (gd_extents g)).
  { intros g Hg. apply in_mine in Hg as [Hg E]. rewrite Forall_forall in FG.
    destruct (FG g Hg) as [_ O]. apply O. unfold is_open. rewrite E, N. reflexivity. }
  split.
  - exact (cvalid_perm _ _ _ _ _ (Permutation_app_tail _ Pc) (Permutation_app_tail _ Pt) V).
  - unfold facts_hold, open_guarded. cbn [rs_provs rs_extents rs_null rs_guarded].
    split; [|split; [|split]].
    + apply Forall_app. split; [exact FP|]. apply Forall_forall. intros q Hq.
      apply in_map_iff in Hq as (g & <- & Hg). exact (proj1 (Open g Hg)).
    + apply Forall_app. split; [exact FX|]. apply Forall_forall. intros x Hx.
      apply in_flat_map in Hx as (g & Hg & Hx). destruct (Open g Hg) as [_ Xs].
      rewrite Forall_forall in Xs. exact (Xs x Hx).
    + exact FN.
    + exact (forall_sub _ _ _ _ (in_filter_in _ _ _) FG).
Qed.

(* Where the pointer is null, its guarded resources are dropped and the null
   fact holds: a null capability carries no resource. *)
Theorem guarded_dropped_null : forall iota rho M R F p,
  is_null (mc_ptr M p) = true -> valid_in I iota rho M R F -> valid_in I iota rho M (close_guarded R p) F.
Proof.
  intros iota rho M R F p N [V (FP & FX & FN & FG)].
  assert (Pc : Permutation (eff_chunks I iota rho M R) (eff_chunks I iota rho M (close_guarded R p))).
  { unfold eff_chunks, close_guarded. cbn [rs_chunks rs_guarded]. apply Permutation_map.
    apply Permutation_app_head.
    change (open_chunks M (rs_guarded R)) with (open_sel M gd_chunks (rs_guarded R)).
    change (open_chunks M (filter (fun g => negb (of_ptr p g)) (rs_guarded R)))
      with (open_sel M gd_chunks (filter (fun g => negb (of_ptr p g)) (rs_guarded R))).
    eapply perm_trans; [apply (open_sel_split _ M gd_chunks p (rs_guarded R))|].
    rewrite (open_sel_mine_closed _ M gd_chunks p (rs_guarded R) N). reflexivity. }
  assert (Pt : Permutation (eff_tokens iota M R) (eff_tokens iota M (close_guarded R p))).
  { unfold eff_tokens, close_guarded. cbn [rs_releases rs_guarded]. apply Permutation_map.
    apply Permutation_app_head.
    change (open_releases M (rs_guarded R)) with (open_sel M gd_releases (rs_guarded R)).
    change (open_releases M (filter (fun g => negb (of_ptr p g)) (rs_guarded R)))
      with (open_sel M gd_releases (filter (fun g => negb (of_ptr p g)) (rs_guarded R))).
    eapply perm_trans; [apply (open_sel_split _ M gd_releases p (rs_guarded R))|].
    rewrite (open_sel_mine_closed _ M gd_releases p (rs_guarded R) N). reflexivity. }
  split.
  - exact (cvalid_perm _ _ _ _ _ (Permutation_app_tail _ Pc) (Permutation_app_tail _ Pt) V).
  - unfold facts_hold, close_guarded. cbn [rs_provs rs_extents rs_null rs_guarded].
    split; [exact FP|]. split; [exact FX|]. split.
    + destruct (existsb (Nat.eqb p) (rs_null R)); [exact FN|]. apply Forall_app. split; [exact FN|].
      constructor; [|constructor]. unfold null_holds. destruct (mc_ptr M p); [reflexivity|discriminate].
    + exact (forall_sub _ _ _ _ (in_filter_in _ _ _) FG).
Qed.

Theorem testnull_sound_k : forall G R p,
  rule_sound_k I call_defined call_step (fun _ => True) G R (OTestNull p) []
    [(ENotNull, nstate G (open_guarded R p)); (ENull, nstate G (close_guarded R p))].
Proof.
  intros G R p iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  - eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact Ok|].
    exists iota. split; [intros ? ?; reflexivity|]. apply guarded_open_not_null; assumption.
  - eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact Ok|].
    exists iota. split; [intros ? ?; reflexivity|]. apply guarded_dropped_null; assumption.
Qed.

(* A pointer known null has no provenance fact in a valid state: no rule that
   goes through a pointer's provenance applies to a null capability. *)
Theorem null_fact_no_provenance : forall iota rho M R F p f,
  valid_in I iota rho M R F -> In p (rs_null R) -> prov_for R p f -> False.
Proof.
  intros iota rho M R F p f V Hn Hf. pose proof (prov_of I iota rho M R F p f V Hf) as [Ptr _].
  destruct V as [_ (_ & _ & FN & _)]. rewrite Forall_forall in FN. pose proof (FN p Hn) as Np.
  unfold null_holds in Np. rewrite Np in Ptr. discriminate.
Qed.

Theorem null_no_access : forall M p n need, null_holds M p -> ~ access_ok M p n need.
Proof. intros M p n need H. apply access_null_undefined. exact H. Qed.

(* ------------------------------------------------------------------------ *)
(* Acquire (MEM-008, MEM-012, MEM-014).                                      *)

(* Success: a fresh block, the region bound to it at generation 0. *)
Theorem acquire_success_valid : forall iota rho M R F res r st f d n s mn,
  machine_ok M -> region_free R r -> unguarded R res -> 0 <= value Abs I rho n ->
  valid_in I iota rho M R F ->
  valid_in I (rupdate iota r (mc_next M, 0%nat)) rho
    (set_ptr (with_mem M (set_block (mc_mem M) (mc_next M) (fresh_alloc st f d (value Abs I rho n)))
                       (S (mc_next M)))
             res (PAddr (mc_next M) 0 0 0 (value Abs I rho n) s))
    (acquired R res r st f d n s mn) F.
Proof.
  intros iota rho M R F res r st f d n s mn Ok Free U N0 V.
  pose proof (valid_in_rupdate I iota rho M R F r (mc_next M, 0%nat) Free V) as V1.
  remember (rupdate iota r (mc_next M, 0%nat)) as iota' eqn:Hi.
  assert (Hr : iota' r = (mc_next M, 0%nat)) by (subst; apply rupdate_same).
  remember (fresh_alloc st f d (value Abs I rho n)) as a eqn:Ha.
  remember (with_mem M (set_block (mc_mem M) (mc_next M) a) (S (mc_next M))) as M1 eqn:HM1.
  remember (PAddr (mc_next M) 0 0 0 (value Abs I rho n) s) as v eqn:Hv.
  assert (Hnb : mc_mem M (mc_next M) = None) by (apply Ok; lia).
  assert (Ich : ichunk I iota' rho (acq_chunk r n) =
                {| cc_block := mc_next M; cc_gen := 0; cc_lo := 0; cc_hi := value Abs I rho n;
                   cc_perm := whole; cc_state := Absent |}).
  { unfold ichunk, acq_chunk. cbn [ch_fp fp_region fp_gen fp_lo fp_hi ch_perm ch_state]. rewrite Hr. reflexivity. }
  assert (Itk : itoken iota' (acq_token r f d) = {| ct_block := mc_next M; ct_form := f; ct_dealloc := d |}).
  { unfold itoken, acq_token. cbn [rl_region rl_form rl_dealloc]. rewrite Hr. reflexivity. }
  assert (Fresh : cvalid (mc_mem M1)
                    (ichunk I iota' rho (acq_chunk r n) :: eff_chunks I iota' rho M R ++ fr_chunks F)
                    (itoken iota' (acq_token r f d) :: eff_tokens iota' M R ++ fr_tokens F)).
  { rewrite HM1, Ich, Itk. cbn [mc_mem with_mem].
    apply cvalid_fresh; [exact Hnb|exact (proj1 V1)|reflexivity|reflexivity| |reflexivity|].
    - exists a. cbn [cc_block cc_lo cc_hi cc_perm cc_gen cc_state]. rewrite set_block_same. subst a.
      cbn [fresh_alloc al_size al_live al_leaf].
      refine (conj eq_refl (conj (Z.le_refl 0) (conj N0 (conj (Z.le_refl _)
                (conj (fun _ => eq_refl) (conj perm_ok_whole _)))))).
      intros i _. split; [reflexivity|exact Logic.I].
    - exists a. cbn [ct_block ct_form ct_dealloc]. rewrite set_block_same. subst a.
      split; [reflexivity|]. split; [reflexivity|]. right. split; reflexivity. }
  assert (VM1 : valid_in I iota' rho M1 R F).
  { apply (valid_in_mem I iota' rho M M1 R F); [intros q; subst M1; reflexivity| | |exact V1].
    - subst M1. cbn [mc_mem with_mem]. apply mem_keeps_fresh. exact Hnb.
    - refine (cvalid_drop_perm _ _ _ [ichunk I iota' rho (acq_chunk r n)] _ _
                [itoken iota' (acq_token r f d)] _ _ Fresh); apply Permutation_cons_append. }
  pose proof (valid_in_overwrite I iota' rho M1 R F res v U VM1) as VM'.
  assert (Pf : prov_holds I iota' rho (set_ptr M1 res v) (acq_prov res r n s)).
  { unfold prov_holds, acq_prov. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same, Hr, Hv. split; [reflexivity|]. rewrite (value_integer' I rho 0). lia. }
  assert (Xf : extent_holds I iota' rho (set_ptr M1 res v) (acq_extent r n st)).
  { unfold extent_holds, acq_extent. cbn [ex_region ex_leaves ex_storage]. rewrite Hr. exists a.
    cbn [fst]. subst M1 a. cbn [mc_mem set_ptr with_mem]. split; [apply set_block_same|]. split; reflexivity. }
  assert (Oc : open_chunks (set_ptr M1 res v) (rs_guarded R) = open_chunks M (rs_guarded R)).
  { rewrite open_chunks_set_ptr by exact U. apply open_chunks_ptr. intros q. subst M1. reflexivity. }
  assert (Or : open_releases (set_ptr M1 res v) (rs_guarded R) = open_releases M (rs_guarded R)).
  { rewrite open_releases_set_ptr by exact U. apply open_releases_ptr. intros q. subst M1. reflexivity. }
  assert (Op : is_null (mc_ptr (set_ptr M1 res v) res) = false) by (rewrite set_ptr_same, Hv; reflexivity).
  destruct VM' as [_ (FP & FX & FN & FG)].
  destruct mn; split.
  - refine (cvalid_perm _ _ _ _ _ _ _ Fresh).
    + unfold eff_chunks. cbn [acquired overwrite rs_chunks rs_guarded].
      rewrite open_chunks_app, Oc, open_chunks_single_open by (unfold is_open; cbn [gd_ptr]; rewrite Op; reflexivity).
      cbn [gd_chunks]. rewrite app_comm_cons. apply Permutation_app_tail. rewrite !map_app. cbn [map].
      rewrite app_assoc. apply Permutation_cons_append.
    + unfold eff_tokens. cbn [acquired overwrite rs_releases rs_guarded].
      rewrite open_releases_app, Or, open_releases_single_open
        by (unfold is_open; cbn [gd_ptr]; rewrite Op; reflexivity).
      cbn [gd_releases]. rewrite app_comm_cons. apply Permutation_app_tail. rewrite !map_app. cbn [map].
      rewrite app_assoc. apply Permutation_cons_append.
  - unfold facts_hold. cbn [acquired overwrite rs_provs rs_extents rs_null rs_guarded].
    split; [exact FP|]. split; [exact FX|]. split; [exact FN|].
    apply Forall_app. split; [exact FG|]. constructor; [|constructor].
    split; [reflexivity|]. intros _. split; [exact Pf|constructor; [exact Xf|constructor]].
  - refine (cvalid_perm _ _ _ _ _ _ _ Fresh).
    + unfold eff_chunks. cbn [acquired overwrite rs_chunks rs_guarded]. rewrite Oc.
      rewrite app_comm_cons. apply Permutation_app_tail. rewrite !map_app. cbn [map].
      rewrite <- app_assoc. cbn [app]. apply Permutation_middle.
    + unfold eff_tokens. cbn [acquired overwrite rs_releases rs_guarded]. rewrite Or.
      rewrite app_comm_cons. apply Permutation_app_tail. rewrite !map_app. cbn [map].
      rewrite <- app_assoc. cbn [app]. apply Permutation_middle.
  - unfold facts_hold. cbn [acquired overwrite rs_provs rs_extents rs_null rs_guarded].
    split; [apply Forall_app; split; [exact FP|constructor; [exact Pf|constructor]]|].
    split; [apply Forall_app; split; [exact FX|constructor; [exact Xf|constructor]]|].
    split; [exact FN|exact FG].
Qed.

(* Failure as null: the result is null, every resource of the allocation is
   guarded by it and never opened (allocation failure, null capability). *)
Theorem acquire_null_valid : forall iota rho M R F res r st f d n s,
  unguarded R res -> valid_in I iota rho M R F ->
  valid_in I iota rho (set_ptr M res PNull) (acquired R res r st f d n s true) F.
Proof.
  intros iota rho M R F res r st f d n s U V.
  pose proof (valid_in_overwrite I iota rho M R F res PNull U V) as [Vc (FP & FX & FN & FG)].
  assert (Cl : is_null (mc_ptr (set_ptr M res PNull) res) = true) by (rewrite set_ptr_same; reflexivity).
  split.
  - unfold eff_chunks, eff_tokens in *. cbn [acquired overwrite rs_chunks rs_releases rs_guarded] in *.
    rewrite open_chunks_app, open_releases_app, open_chunks_single_closed, open_releases_single_closed
      by (unfold is_open; cbn [gd_ptr]; rewrite Cl; reflexivity).
    rewrite !app_nil_r. exact Vc.
  - unfold facts_hold. cbn [acquired overwrite rs_provs rs_extents rs_null rs_guarded].
    split; [exact FP|]. split; [exact FX|]. split; [exact FN|].
    apply Forall_app. split; [exact FG|]. constructor; [|constructor].
    split; [reflexivity|]. unfold is_open. cbn [gd_ptr]. rewrite Cl. intros H. discriminate.
Qed.

(* Failure as an exceptional exit: nothing changes, and only an allocation
   that reports failure by an exception takes that edge. *)
Theorem acquire_throw_unchanged : forall rho M res r st f d n s mn rho' M',
  step I call_step rho M (OAcquire res r st f d n s mn) EExceptional rho' M' ->
  acquire_throws st f mn = true /\ rho' = rho /\ M' = M.
Proof. intros rho M res r st f d n s mn rho' M' S. inversion S; subst. auto. Qed.

Theorem acquire_sound_k : forall G R res r st f d n s mn,
  region_free R r -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun r' => r' <> r) G R (OAcquire res r st f d n s mn)
    [owe_at_most (integer 0) n]
    [(ENormal, nstate G (acquired R res r st f d n s mn)); (EExceptional, nstate G R)].
Proof.
  intros G R res r st f d n s mn Free U iota rho M F Ok V SG OW.
  assert (N0 : 0 <= value Abs I rho n).
  { pose proof (owed_1 I rho _ OW) as H. apply owe_at_most_value in H.
    rewrite (value_integer' I rho 0) in H. exact H. }
  split; [exact N0|].
  intros e rho' M' S. inversion S; subst.
  - eexists. split; [reflexivity|]. split; [exact SG|].
    split; [apply machine_ok_set_ptr, machine_ok_fresh, Ok|].
    exists (rupdate iota r (mc_next M, 0%nat)). split.
    + intros r' Ne. unfold rupdate. now rewrite (proj2 (Nat.eqb_neq _ _) Ne).
    + apply (acquire_success_valid iota); assumption.
  - eexists. split; [reflexivity|]. split; [exact SG|]. split; [apply machine_ok_set_ptr, Ok|].
    exists iota. split; [intros ? ?; reflexivity|]. apply acquire_null_valid; assumption.
  - eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact Ok|].
    exists iota. split; [intros ? ?; reflexivity|]. exact V.
Qed.

(* ------------------------------------------------------------------------ *)
(* Release (MEM-012).                                                        *)

Theorem release_sound_k : forall G R p fm d k j f c tk x,
  prov_for R p f -> through R k f false c -> ch_perm c = whole -> ch_state c = Absent ->
  nth_error (rs_releases R) j = Some tk -> rl_region tk = pv_region f -> rl_form tk = fm ->
  rl_dealloc tk = d -> fm <> Unspecified -> In x (rs_extents R) -> ex_region x = pv_region f ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (ORelease p fm d)
    [owe_equal (pv_off f) (integer 0); owe_equal (fp_lo (ch_fp c)) (integer 0);
     owe_equal (fp_hi (ch_fp c)) (ex_leaves x)]
    [(ENormal, nstate G (released R k j))].
Proof.
  intros G R p fm d k j f c tk x Hf (Hk & Reg & _) W Ab Hj Rt Fm Dl NU Inx Rx iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]].
  apply owe_equal_value in O1, O2, O3. rewrite (value_integer' I rho 0) in O1, O2.
  destruct (prov_of I iota rho M R F p f V Hf) as [Ptr _]. rewrite O1 in Ptr.
  pose proof V as [_ (_ & FX & _)]. rewrite Forall_forall in FX.
  destruct (FX x Inx) as (a & Ha & Sz & _). rewrite Rx in Ha.
  pose proof (valid_take I iota rho M R F k c Hk V) as Vt.
  assert (Vk : cvalid (mc_mem M) (ichunk I iota rho c :: eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F)
                      (itoken iota tk :: eff_tokens iota M (drop_release R j) ++ fr_tokens F)).
  { refine (cvalid_perm _ _ _ _ _ (Permutation_refl _) _ Vt). rewrite app_comm_cons.
    apply Permutation_app_tail. apply eff_take_token. exact Hj. }
  pose proof Vk as (_ & _ & Tk & _). destruct (Forall_inv Tk) as (a' & Ha' & Live & Form).
  cbn [itoken ct_block ct_form ct_dealloc] in Ha', Form. rewrite Rt, Ha in Ha'. injection Ha' as <-.
  destruct Form as [Un|[Fa Da]]; [exfalso; apply NU; rewrite <- Fm; exact Un|].
  rewrite Fm in Fa. rewrite Dl in Da.
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat,
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    exact (conj Ptr (conj Ha (conj Live (conj Fa Da)))).
  - intros e rho' M' S.
    apply step_release_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
    rewrite Ptr in P0. injection P0 as Eb _ _ _ _ _. subst b0. rewrite Ha in A0. injection A0 as <-.
    exists (nstate G (released R k j)). split; [reflexivity|]. split; [exact SG|].
    split; [exact (machine_ok_update M _ a (kill a) Ok Ha)|]. exists iota. split; [intros ? ?; reflexivity|].
    assert (Kc : cvalid (set_block (mc_mem M) (fst (iota (pv_region f))) (kill a))
                        (eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F)
                        (eff_tokens iota M (drop_release R j) ++ fr_tokens F)).
    { apply (cvalid_kill (mc_mem M) _ a (ichunk I iota rho c) _ (itoken iota tk) _ Ha Vk).
      - unfold ichunk. cbn [cc_block]. rewrite Reg. reflexivity.
      - exact W.
      - exact O2.
      - unfold ichunk. cbn [cc_hi]. rewrite O3. symmetry. exact Sz.
      - unfold itoken. cbn [ct_block]. rewrite Rt. reflexivity. }
    split.
    + unfold update_mem.
      rewrite (eff_chunks_ptr I iota rho M (with_mem M _ _) _ (fun q => eq_refl)),
              (eff_tokens_ptr iota M (with_mem M _ _) _ (fun q => eq_refl)).
      exact Kc.
    + apply (facts_hold_mem I iota rho M (update_mem M (fst (iota (pv_region f))) (kill a)) (released R k j)
               (fun q => eq_refl)); [|exact (proj2 V)].
      unfold update_mem, with_mem. cbn [mc_mem]. apply mem_keeps_kill. exact Ha.
Qed.

(* Resource invalidation: after a release, no pointer into the released
   block accesses anything, whatever its generation. *)
Theorem release_invalidates : forall rho M p fm d rho' M' b g off lo hi s q n need g' off' lo' hi' s',
  step I call_step rho M (ORelease p fm d) ENormal rho' M' -> mc_ptr M p = PAddr b g off lo hi s ->
  mc_ptr M' q = PAddr b g' off' lo' hi' s' -> ~ access_ok M' q n need.
Proof.
  intros rho M p fm d rho' M' b g off lo hi s q n need g' off' lo' hi' s' S P Q.
  apply step_release_inv in S as (_ & _ & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
  rewrite P in P0. injection P0 as Eb _ _ _ _ _. subst b0.
  apply (access_released_undefined _ q n need b g' off' lo' hi' s' (kill a0) Q).
  - unfold update_mem, with_mem. cbn [mc_mem]. apply set_block_same.
  - reflexivity.
Qed.

(* And no rule can justify an access to it: a valid state holds no chunk
   over a leaf of a block that is no longer live, so what an access owes is
   false there (a stale pointer after a release justifies nothing). *)
Theorem released_no_access : forall iota rho M R F k c f n,
  valid_in I iota rho M R F -> nth_error (rs_chunks R) k = Some c ->
  (forall a, mc_mem M (fst (iota (fp_region (ch_fp c)))) = Some a -> al_live a = false) ->
  (1 <= n)%nat -> ~ owed_all I rho (owe_access c f n).
Proof.
  intros iota rho M R F k c f n V Hk Dead N OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 _]]. apply owe_at_most_value in O1, O2.
  rewrite value_span in O2.
  pose proof (cvalid_head _ _ _ _ (valid_take I iota rho M R F k c Hk V)) as (a & Ha & _ & _ & _ & Live & _).
  unfold ichunk in Ha, Live. cbn [cc_block cc_lo cc_hi] in Ha, Live. rewrite (Dead a Ha) in Live.
  assert (Lt : value Abs I rho (fp_lo (ch_fp c)) < value Abs I rho (fp_hi (ch_fp c))) by lia.
  specialize (Live Lt). discriminate.
Qed.

(* The lane-5 statements, unchanged. *)
Theorem testnull_sound : forall G R p,
  rule_sound I call_defined call_step G R (OTestNull p) []
    [(ENotNull, nstate G (open_guarded R p)); (ENull, nstate G (close_guarded R p))].
Proof. intros. eapply rule_sound_k_sound. apply testnull_sound_k. Qed.

Theorem acquire_sound : forall G R res r st f d n s mn,
  region_free R r -> unguarded R res ->
  rule_sound I call_defined call_step G R (OAcquire res r st f d n s mn) [owe_at_most (integer 0) n]
    [(ENormal, nstate G (acquired R res r st f d n s mn)); (EExceptional, nstate G R)].
Proof. intros. eapply rule_sound_k_sound. apply acquire_sound_k; assumption. Qed.

Theorem release_sound : forall G R p fm d k j f c tk x,
  prov_for R p f -> through R k f false c -> ch_perm c = whole -> ch_state c = Absent ->
  nth_error (rs_releases R) j = Some tk -> rl_region tk = pv_region f -> rl_form tk = fm ->
  rl_dealloc tk = d -> fm <> Unspecified -> In x (rs_extents R) -> ex_region x = pv_region f ->
  rule_sound I call_defined call_step G R (ORelease p fm d)
    [owe_equal (pv_off f) (integer 0); owe_equal (fp_lo (ch_fp c)) (integer 0);
     owe_equal (fp_hi (ch_fp c)) (ex_leaves x)]
    [(ENormal, nstate G (released R k j))].
Proof. intros. eapply rule_sound_k_sound. eapply release_sound_k; eassumption. Qed.

End Alloc.
