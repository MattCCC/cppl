(* Soundness of the two stored-pointer rules that move ownership (docs/SPEC.md
   MEM-071; resource/src/check_stored.cpp open_owned and close_owned), whose
   relations ResourceStored states:

   - ReadStored of a closed leaf that owns storage (owned_rule): the leaf's
     pointer goes to the target, and the block the leaf owned, its whole chunk
     and its release authority, opens in a region mentioned nowhere. Where the
     leaf may hold the null pointer, the storage is guarded by the target
     (owned_read_sound);
   - Close over storage (owned_ghost_rule): the pointer the leaf is open with
     designates the start of a whole dynamic block; the block's chunk and
     authority leave the state and are held with the leaf
     (owned_ghost_sound).

   Both move atoms between the state and the storage held with a stored leaf
   (ResourceStored.sframe) and copy none: the lists of concrete chunks and
   authorities of ResourceModel.cvalid are the same before and after, up to
   their order and the forgetting of a chunk's state. So no authority is held
   twice (ResourceStored.stored_authority_once holds after each).

   With stored_rule_sound and stored_ghost_sound of ResourceStored, every rule
   of the five constructors Store, ReadStored, Close, Weaken and Unhold has a
   soundness theorem. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceAllocSound ResourceGhostSound
  ResourceContents ResourceStored.

Open Scope Z_scope.

Section Owned.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* Storage held elsewhere, held by the state instead.                        *)

(* One chunk and one authority, with the facts of their block. *)
Lemma valid_in_gain : forall iota rho M R F c t f x ss,
  valid_in I iota rho M R {| fr_chunks := ichunk I iota rho c :: fr_chunks F;
                             fr_tokens := itoken iota t :: fr_tokens F |} ->
  prov_holds I iota rho M f -> extent_holds I iota rho M x ->
  valid_in I iota rho M
    {| rs_chunks := rs_chunks R ++ [c]; rs_releases := rs_releases R ++ [t]; rs_guarded := rs_guarded R;
       rs_provs := rs_provs R ++ [f]; rs_extents := rs_extents R ++ [x]; rs_null := rs_null R; rs_stored := ss |} F.
Proof.
  intros iota rho M R F c t f x ss [V (FP & FX & FN & FG)] Hf Hx. split.
  - refine (cvalid_perm _ _ _ _ _ _ _ V).
    + unfold eff_chunks. cbn [rs_chunks rs_guarded fr_chunks]. rewrite !map_app, <- !app_assoc. cbn [map app].
      apply Permutation_app_head. apply Permutation_sym. apply Permutation_middle.
    + unfold eff_tokens. cbn [rs_releases rs_guarded fr_tokens]. rewrite !map_app, <- !app_assoc. cbn [map app].
      apply Permutation_app_head. apply Permutation_sym. apply Permutation_middle.
  - unfold facts_hold. cbn [rs_provs rs_extents rs_null rs_guarded].
    split; [apply Forall_app; split; [exact FP|constructor; [exact Hf|constructor]]|].
    split; [apply Forall_app; split; [exact FX|constructor; [exact Hx|constructor]]|].
    split; [exact FN|exact FG].
Qed.

(* The state with one more guarded resource. *)
Definition with_guard (R : rstate) (g : guarded) (ss : list stored) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R ++ [g];
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := ss |}.

(* Its pointer not null: what it guards is held. *)
Lemma valid_in_gain_guarded : forall iota rho M R F g ss,
  is_open M g = true -> guard_holds I iota rho M g ->
  valid_in I iota rho M R {| fr_chunks := map (ichunk I iota rho) (gd_chunks g) ++ fr_chunks F;
                             fr_tokens := map (itoken iota) (gd_releases g) ++ fr_tokens F |} ->
  valid_in I iota rho M (with_guard R g ss) F.
Proof.
  intros iota rho M R F g ss O Hg [V (FP & FX & FN & FG)]. split.
  - refine (cvalid_perm _ _ _ _ _ _ _ V).
    + unfold eff_chunks, with_guard. cbn [rs_chunks rs_guarded fr_chunks].
      rewrite open_chunks_app, (open_chunks_single_open M g O), !map_app, <- !app_assoc. apply Permutation_refl.
    + unfold eff_tokens, with_guard. cbn [rs_releases rs_guarded fr_tokens].
      rewrite open_releases_app, (open_releases_single_open M g O), !map_app, <- !app_assoc.
      apply Permutation_refl.
  - unfold facts_hold, with_guard. cbn [rs_provs rs_extents rs_null rs_guarded].
    split; [exact FP|]. split; [exact FX|]. split; [exact FN|].
    apply Forall_app. split; [exact FG|constructor; [exact Hg|constructor]].
Qed.

(* Its pointer null: it holds nothing. *)
Lemma valid_in_shut_guarded : forall iota rho M R F g ss,
  is_open M g = false -> pv_ptr (gd_prov g) = gd_ptr g ->
  valid_in I iota rho M R F -> valid_in I iota rho M (with_guard R g ss) F.
Proof.
  intros iota rho M R F g ss O Hg [V (FP & FX & FN & FG)]. split.
  - unfold eff_chunks, eff_tokens, with_guard. cbn [rs_chunks rs_releases rs_guarded].
    rewrite open_chunks_app, open_releases_app, (open_chunks_single_closed M g O),
      (open_releases_single_closed M g O), !app_nil_r. exact V.
  - unfold facts_hold, with_guard. cbn [rs_provs rs_extents rs_null rs_guarded].
    split; [exact FP|]. split; [exact FX|]. split; [exact FN|].
    apply Forall_app. split; [exact FG|constructor; [|constructor]].
    split; [exact Hg|]. intros O'. rewrite O in O'. discriminate O'.
Qed.

(* ------------------------------------------------------------------------ *)
(* Small facts.                                                              *)

(* A region a state is free of is no held chunk's. *)
Lemma region_free_held : forall R r M ch, region_free R r ->
  In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> fp_region (ch_fp ch) <> r.
Proof.
  intros R r M ch (Fc & _ & Fg & _) H. apply in_app_or in H as [H|H]; [exact (Fc ch H)|].
  destruct (in_open_chunks _ _ _ H) as (g & Hg & _ & Hc). exact (proj1 (proj2 (Fg g Hg)) ch Hc).
Qed.

(* A pointer no stored leaf is open with gets a new value, and a region of no
   holder a new block: every stored leaf holds what it held. *)
Lemma stored_ok_repoint : forall iota iota' rho M t x ss cs ts,
  stored_ok I iota rho M ss cs ts -> (forall s, In s ss -> sd_opened s <> Some t) ->
  (forall s, In s ss -> iota' (fp_region (ch_fp (sd_holder s))) = iota (fp_region (ch_fp (sd_holder s)))) ->
  stored_ok I iota' rho (set_ptr M t x) ss cs ts.
Proof.
  intros iota iota' rho M t x ss cs ts So Un Ag.
  apply (stored_ok_keep I iota rho M iota' rho (set_ptr M t x) ss cs ts So).
  - intros s Hs. unfold ichunk. rewrite (Ag s Hs). reflexivity.
  - intros s q Hs Eq. apply set_ptr_other. intros ->. exact (Un s Hs Eq).
  - apply mem_keeps_refl.
  - intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
Qed.

(* The value a read of the leaf a holder starts at gives is the one pointer
   whose code the leaf holds. *)
Lemma stored_leaf_read : forall iota rho M R F p f s lf x0,
  valid_in I iota rho M R F -> prov_for R p f -> fp_region (ch_fp (sd_holder s)) = pv_region f ->
  value Abs I rho (fp_lo (ch_fp (sd_holder s))) = value Abs I rho (pv_off f) + Z.of_nat lf ->
  leaf_holds (mc_mem M) (ichunk I iota rho (sd_holder s)) x0 -> forall x, read_stored M p lf x -> x = x0.
Proof.
  intros iota rho M R F p f s lf x0 V Hf Reg Lo (_ & _ & _ & a & Hb & Hv) x Hx.
  destruct (prov_of I iota rho M R F p f V Hf) as [Ptr _].
  unfold ichunk in Hb, Hv. cbn [cc_block cc_lo] in Hb, Hv. rewrite Reg in Hb. rewrite Lo in Hv.
  exact (Hx _ _ _ _ _ _ a x0 Ptr Hb Hv).
Qed.

(* ------------------------------------------------------------------------ *)
(* ReadStored of a closed leaf that owns storage (MEM-071).                  *)

Theorem owned_read_sound : forall tbl G R t p lf r v f s o pre post (maybe : bool),
  prov_for R p f -> rs_stored R = pre ++ s :: post ->
  fp_region (ch_fp (sd_holder s)) = pv_region f -> fp_gen (ch_fp (sd_holder s)) = pv_gen f ->
  (lf < pv_stride f)%nat -> sd_opened s = None -> sd_owns s = Some o ->
  sd_nullness s = (if maybe then SMaybeNull else SNotNull) ->
  unguarded R t -> unopened R t -> region_free R r -> stored_free R r -> contents_of tbl v = None ->
  stored_sound I call_defined call_step tbl (fun r' => r' <> r) G R (OReadStored t p lf r v) (read_owes f s lf)
    [(ENormal, nstate G (with_stored (opened_owned R t r o v maybe) (pre ++ opened_leaf s t :: post)))].
Proof.
  intros tbl G R t p lf r v f s o pre post maybe Hf Es Reg Gen Lf Ec Ho En U Un Free SF Nm
    iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  assert (Hin : In s (rs_stored R)) by (rewrite Es; apply in_or_app; right; left; reflexivity).
  assert (Hr : reads_leaf R p lf f s)
    by (split; [exact Hf|split; [exact Hin|split; [exact Reg|split; [exact Gen|exact Lf]]]]).
  destruct (read_stored_pre I call_defined call_step R t p lf r v f s iota rho M F cs ts Hr So V OW) as (Def & _).
  split; [exact Def|]. intros e rho' M' S. apply step_read_stored_inv in S as (-> & -> & x & Hx & ->).
  unfold read_owes in OW. destruct (owed_2 I rho _ _ OW) as [_ O2].
  apply owe_equal_value in O2. unfold member_base in O2. rewrite value_plus', value_integer' in O2.
  rewrite Es in So.
  destruct (stored_ok_split I iota rho M pre (s :: post) cs ts So) as (cs1 & ts1 & cs2 & ts2 & S1 & S2 & -> & ->).
  cbn [stored_ok] in S2. destruct S2 as (x0 & hc & ht & cs3 & ts3 & Ha & Hp & S3 & -> & ->).
  rewrite (stored_leaf_read iota rho M R _ p f s lf x0 V Hf Reg O2 Ha x Hx). clear x Hx.
  assert (Un1 : forall s', In s' pre -> sd_opened s' <> Some t)
    by (intros s' Hs'; apply Un; rewrite Es; apply in_or_app; left; exact Hs').
  assert (Un3 : forall s', In s' post -> sd_opened s' <> Some t)
    by (intros s' Hs'; apply Un; rewrite Es; apply in_or_app; right; right; exact Hs').
  assert (SFs : forall s', In s' (rs_stored R) -> forall y, rupdate iota r y (fp_region (ch_fp (sd_holder s'))) =
            iota (fp_region (ch_fp (sd_holder s')))).
  { intros s' Hs' y. unfold rupdate. rewrite (proj2 (Nat.eqb_neq _ _) (SF s' Hs')). reflexivity. }
  split; [apply mem_keeps_refl|]. split; [apply frame_keeps_refl|].
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  cbn [ns_resources nstate].
  unfold holds_ptr in Hp. rewrite Ec in Hp.
  destruct Hp as [(Nn & -> & -> & ->)|(Nn & o' & b & g & a & Ho' & Hb & Sz & Stg & -> & -> & ->)].
  - (* the leaf holds the null pointer *)
    destruct maybe; [|exfalso; exact (Nn En)].
    exists iota. split; [intros ? ?; reflexivity|].
    assert (Cl : is_null (mc_ptr (set_ptr M t PNull) t) = true) by (rewrite set_ptr_same; reflexivity).
    split.
    + exists (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)), (ts1 ++ ([] ++ ts3)). split.
      * cbn [with_stored rs_stored]. apply stored_ok_app.
        -- exact (stored_ok_repoint iota iota rho M t PNull pre cs1 ts1 S1 Un1 (fun _ _ => eq_refl)).
        -- cbn [stored_ok]. exists PNull, [], [], cs3, ts3.
           split; [exact Ha|]. split; [|split; [|split; reflexivity]].
           ++ unfold holds_ptr. cbn [opened_leaf sd_opened].
              split; [symmetry; apply set_ptr_same|split; reflexivity].
           ++ exact (stored_ok_repoint iota iota rho M t PNull post cs3 ts3 S3 Un3 (fun _ _ => eq_refl)).
      * apply (valid_in_shut_guarded iota rho (set_ptr M t PNull) (overwrite R t)
                 (sframe (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)) (ts1 ++ ([] ++ ts3)) F)
                 {| gd_ptr := t; gd_prov := own_prov t r o; gd_chunks := [own_chunk r o v];
                    gd_releases := [own_token r o]; gd_extents := [own_extent r o] |}
                 (pre ++ opened_leaf s t :: post)).
        -- unfold is_open. cbn [gd_ptr]. rewrite Cl. reflexivity.
        -- reflexivity.
        -- exact (valid_in_overwrite I iota rho M R _ t PNull U V).
    + apply (contents_sub I tbl iota iota rho M (set_ptr M t PNull) R _ Cn); [|apply values_kept_refl].
      intros ch Hch _ _. split; [|reflexivity].
      cbn [with_stored opened_owned overwrite rs_chunks rs_guarded] in Hch.
      rewrite open_chunks_app, open_chunks_single_closed in Hch by (unfold is_open; cbn [gd_ptr]; rewrite Cl; reflexivity).
      rewrite app_nil_r, open_chunks_set_ptr in Hch by exact U. exact Hch.
  - (* the leaf owns the block b, which opens in region r *)
    rewrite Ho in Ho'. injection Ho' as <-.
    exists (rupdate iota r (b, g)).
    split; [intros r' Ne; unfold rupdate; rewrite (proj2 (Nat.eqb_neq _ _) Ne); reflexivity|].
    assert (Hi : rupdate iota r (b, g) r = (b, g)) by apply rupdate_same.
    remember (rupdate iota r (b, g)) as iota' eqn:Ei.
    assert (Ich : ichunk I iota' rho (own_chunk r o v) = owned_chunk b g o).
    { unfold ichunk, own_chunk, owned_chunk. cbn [ch_fp fp_region fp_gen fp_lo fp_hi ch_perm ch_state].
      rewrite Hi. cbn [fst snd]. rewrite Nat.add_0_r. reflexivity. }
    assert (Itk : itoken iota' (own_token r o) = owned_token b o).
    { unfold itoken, own_token, owned_token. cbn [rl_region rl_form rl_dealloc]. rewrite Hi. reflexivity. }
    assert (Pf : prov_holds I iota' rho (set_ptr M t (owned_ptr b g o)) (own_prov t r o)).
    { unfold prov_holds, own_prov, owned_ptr. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
      rewrite set_ptr_same, Hi. cbn [fst snd]. rewrite Nat.add_0_r, !value_integer'.
      split; [reflexivity|]. lia. }
    assert (Xf : extent_holds I iota' rho (set_ptr M t (owned_ptr b g o)) (own_extent r o)).
    { unfold extent_holds, own_extent. cbn [ex_region ex_leaves ex_storage]. rewrite Hi. cbn [fst].
      exists a. cbn [set_ptr mc_mem]. split; [exact Hb|]. split; [rewrite value_integer'; exact Sz|exact Stg]. }
    assert (Hch : ichunk I iota' rho (sd_holder s) = ichunk I iota rho (sd_holder s)).
    { unfold ichunk. rewrite Ei, (SFs s Hin). reflexivity. }
    assert (V1 : valid_in I iota' rho (set_ptr M t (owned_ptr b g o)) (overwrite R t)
                   {| fr_chunks := ichunk I iota' rho (own_chunk r o v) ::
                        fr_chunks (sframe (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)) (ts1 ++ ([] ++ ts3)) F);
                      fr_tokens := itoken iota' (own_token r o) ::
                        fr_tokens (sframe (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)) (ts1 ++ ([] ++ ts3)) F) |}).
    { apply valid_in_overwrite; [exact U|]. rewrite Ei. apply valid_in_rupdate; [exact Free|].
      rewrite <- Ei, Ich, Itk. refine (valid_in_frame I iota rho M R _ _ _ _ V).
      - cbn [sframe fr_chunks fr_tokens app]. rewrite <- !app_assoc. cbn [app].
        apply Permutation_sym. eapply perm_trans; [apply Permutation_middle|].
        apply Permutation_app_head. apply perm_swap.
      - cbn [sframe fr_chunks fr_tokens app]. rewrite <- !app_assoc. cbn [app].
        apply Permutation_sym. apply Permutation_middle. }
    split.
    + exists (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)), (ts1 ++ ([] ++ ts3)). split.
      * cbn [with_stored rs_stored]. apply stored_ok_app.
        -- apply (stored_ok_repoint iota iota' rho M t (owned_ptr b g o) pre cs1 ts1 S1 Un1).
           intros s' Hs'. rewrite Ei. apply SFs. rewrite Es. apply in_or_app. left. exact Hs'.
        -- cbn [stored_ok]. exists (owned_ptr b g o), [], [], cs3, ts3.
           cbn [opened_leaf sd_holder]. rewrite Hch.
           split; [exact Ha|]. split; [|split; [|split; reflexivity]].
           ++ unfold holds_ptr. cbn [opened_leaf sd_opened].
              split; [symmetry; apply set_ptr_same|split; reflexivity].
           ++ apply (stored_ok_repoint iota iota' rho M t (owned_ptr b g o) post cs3 ts3 S3 Un3).
              intros s' Hs'. rewrite Ei. apply SFs. rewrite Es. apply in_or_app. right. right. exact Hs'.
      * destruct maybe.
        -- apply (valid_in_gain_guarded iota' rho (set_ptr M t (owned_ptr b g o)) (overwrite R t)
                    (sframe (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)) (ts1 ++ ([] ++ ts3)) F)
                    {| gd_ptr := t; gd_prov := own_prov t r o; gd_chunks := [own_chunk r o v];
                       gd_releases := [own_token r o]; gd_extents := [own_extent r o] |}
                    (pre ++ opened_leaf s t :: post)).
           ++ unfold is_open. cbn [gd_ptr]. rewrite set_ptr_same. reflexivity.
           ++ split; [reflexivity|]. intros _. cbn [gd_prov gd_extents].
              split; [exact Pf|constructor; [exact Xf|constructor]].
           ++ exact V1.
        -- exact (valid_in_gain iota' rho (set_ptr M t (owned_ptr b g o)) (overwrite R t)
                    (sframe (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)) (ts1 ++ ([] ++ ts3)) F)
                    (own_chunk r o v) (own_token r o) (own_prov t r o) (own_extent r o)
                    (pre ++ opened_leaf s t :: post) V1 Pf Xf).
    + apply (contents_sub I tbl iota iota' rho M (set_ptr M t (owned_ptr b g o)) R _ Cn); [|apply values_kept_refl].
      intros ch Hc _ Nn'.
      assert (H0 : In ch (rs_chunks R ++ open_chunks M (rs_guarded R))).
      { destruct maybe; cbn [with_stored opened_owned overwrite rs_chunks rs_guarded] in Hc.
        - rewrite open_chunks_app, open_chunks_set_ptr in Hc by exact U.
          rewrite open_chunks_single_open in Hc
            by (unfold is_open; cbn [gd_ptr]; rewrite set_ptr_same; reflexivity).
          cbn [gd_chunks] in Hc. rewrite app_assoc in Hc. apply in_app_or in Hc as [Hc|[<-|[]]]; [exact Hc|].
          exfalso. exact (Nn' Nm).
        - rewrite open_chunks_set_ptr in Hc by exact U.
          rewrite <- app_assoc in Hc. apply in_app_or in Hc as [Hc|Hc]; [apply in_or_app; left; exact Hc|].
          apply in_app_or in Hc as [[<-|[]]|Hc]; [exfalso; exact (Nn' Nm)|apply in_or_app; right; exact Hc]. }
      split; [exact H0|]. rewrite Ei. unfold rupdate.
      rewrite (proj2 (Nat.eqb_neq _ _) (region_free_held R r M ch Free H0)). reflexivity.
Qed.

(* What an owned read binds anew is the operation's region only. *)
Definition read_region (op : operation) (r : region) : Prop :=
  match op with OReadStored _ _ _ r' _ => r = r' | _ => False end.

Theorem owned_rule_sound : forall tbl G R op ow outs, owned_rule tbl G R op ow outs ->
  stored_sound I call_defined call_step tbl (fun r => ~ read_region op r) G R op ow outs.
Proof.
  intros tbl G R op ow outs H.
  destruct H as [t p lf r v f s o pre post maybe Hf Es Reg Gen Lf Ec Ho En U Un Free SF Nm].
  exact (owned_read_sound tbl G R t p lf r v f s o pre post maybe Hf Es Reg Gen Lf Ec Ho En U Un Free SF Nm).
Qed.

(* ------------------------------------------------------------------------ *)
(* Close over storage (MEM-071).                                             *)

Lemma owed_6 : forall rho a b c d e g, owed_all I rho [a; b; c; d; e; g] ->
  owed_holds Abs I rho a /\ owed_holds Abs I rho b /\ owed_holds Abs I rho c /\
  owed_holds Abs I rho d /\ owed_holds Abs I rho e /\ owed_holds Abs I rho g.
Proof.
  intros rho a b c d e g H. unfold owed_all in H. repeat split.
  - exact (Forall_inv H).
  - exact (Forall_inv (Forall_inv_tail H)).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail H))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail H)))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail H))))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail H)))))).
Qed.

Lemma at_least_trans : forall a b l, at_least a b -> at_least b l -> at_least a l.
Proof.
  intros a b l H1 H2. destruct a; cbn [at_least] in *; [exact Logic.I| |].
  - destruct b; cbn [at_least] in H2; [exfalso; exact (H1 eq_refl)|exact H2|rewrite H2; discriminate].
  - rewrite H1 in H2. cbn [at_least] in H2. exact H2.
Qed.

Theorem owned_ghost_sound : forall R g ow R', owned_ghost_rule R g ow R' ->
  forall iota rho M F, valid_s I iota rho M R F -> owed_all I rho ow -> valid_s I iota rho M R' F.
Proof.
  intros R g ow R' H iota rho M F (cs & ts & So & V) OW.
  destruct H as [pre s post q o kc kt f c tk x Es Eo Wf U Hf Ht W Live Al Hk Rt Fm Dl Str Hx Rx Stg Fr SF].
  destruct (owed_6 rho _ _ _ _ _ _ OW) as (O1 & O2 & O3 & O4 & O5 & O6).
  apply owe_equal_value in O1, O2, O3, O4, O5, O6. rewrite value_integer' in O1, O2, O3, O4, O5, O6.
  rewrite Es in So.
  destruct (stored_ok_split I iota rho M pre (s :: post) cs ts So) as (cs1 & ts1 & cs2 & ts2 & S1 & S2 & -> & ->).
  cbn [stored_ok] in S2. destruct S2 as (x0 & hc & ht & cs3 & ts3 & Ha & Hp & S3 & -> & ->).
  unfold holds_ptr in Hp. rewrite Eo in Hp. destruct Hp as (-> & -> & ->).
  destruct (prov_of I iota rho M R _ q f V Hf) as [Ptr _]. rewrite O1, O2, O3, Str in Ptr.
  destruct Ht as (Hkc & Reg & Gen). specialize (Gen eq_refl).
  pose proof V as [Vc (FP & FX & FN & FG)].
  pose proof FX as FX'. rewrite Forall_forall in FX'. destruct (FX' x Hx) as (a & Hb & Sz & Sg).
  rewrite Rx in Hb. rewrite O6 in Sz. rewrite Stg in Sg.
  remember (fst (iota (pv_region f))) as b eqn:Eb. remember (snd (iota (pv_region f)) + pv_gen f)%nat as g eqn:Eg.
  assert (Itk : itoken iota tk = owned_token b o).
  { unfold itoken, owned_token. rewrite Rt, Fm, Dl, Eb. reflexivity. }
  exists (cs1 ++ (ichunk I iota rho (sd_holder s) :: [owned_chunk b g o] ++ cs3)), (ts1 ++ ([owned_token b o] ++ ts3)).
  split.
  - cbn [with_stored rs_stored].
    apply (stored_ok_app I iota rho M pre (closed_leaf s SNotNull o :: post) cs1 ts1 _ _ S1).
    cbn [stored_ok]. exists (mc_ptr M q), [owned_chunk b g o], [owned_token b o], cs3, ts3.
    split; [exact Ha|]. split; [|split; [exact S3|split; reflexivity]].
    unfold holds_ptr. cbn [closed_leaf sd_opened sd_nullness sd_owns]. right. split; [discriminate|].
    exists o, b, g, a. split; [reflexivity|]. split; [exact Hb|]. split; [exact Sz|]. split; [exact Sg|].
    split; [exact Ptr|split; reflexivity].
  - split.
    + pose proof (valid_take I iota rho M R _ kc c Hkc V) as Vt.
      apply (cvalid_weaken _ _ (owned_chunk b g o)) in Vt.
      * refine (cvalid_perm _ _ _ _ _ _ _ Vt).
        -- change (eff_chunks I iota rho M (with_stored (closed_over R kc kt (pv_region f))
                                              (pre ++ closed_leaf s SNotNull o :: post)))
             with (eff_chunks I iota rho M (drop_chunk R kc)).
           cbn [sframe fr_chunks app]. rewrite <- !app_assoc. cbn [app].
           eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head.
           eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head. apply perm_swap.
        -- change (eff_tokens iota M (with_stored (closed_over R kc kt (pv_region f))
                                        (pre ++ closed_leaf s SNotNull o :: post)))
             with (eff_tokens iota M (drop_release R kt)).
           cbn [sframe fr_tokens app]. rewrite <- !app_assoc. cbn [app].
           eapply perm_trans; [apply Permutation_app_tail; exact (eff_take_token iota M R kt tk Hk)|].
           rewrite Itk. cbn [app]. eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head.
           apply Permutation_middle.
      * unfold ichunk, owned_chunk. cbn [cc_block]. rewrite Reg. exact Eb.
      * unfold ichunk, owned_chunk. cbn [cc_gen]. rewrite Reg, Gen. exact Eg.
      * unfold ichunk, owned_chunk. cbn [cc_lo]. symmetry. exact O4.
      * unfold ichunk, owned_chunk. cbn [cc_hi]. symmetry. exact O5.
      * unfold ichunk, owned_chunk. cbn [cc_perm]. symmetry. exact W.
      * unfold ichunk, owned_chunk. cbn [cc_state]. intros l. exact (at_least_trans _ _ l Al).
    + unfold facts_hold. cbn [with_stored closed_over rs_provs rs_extents rs_null rs_guarded].
      split; [exact (forall_sub _ _ _ _ (in_filter_in _ _ _) FP)|].
      split; [exact (forall_sub _ _ _ _ (in_filter_in _ _ _) FX)|]. split; [exact FN|exact FG].
Qed.

(* MEM-062 across Close over storage: every chunk left was held before. *)
Theorem owned_ghost_contents : forall tbl R g ow R', owned_ghost_rule R g ow R' ->
  forall iota rho M, contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M R'.
Proof.
  intros tbl R g ow R' H iota rho M Cn.
  destruct H as [pre s post q o kc kt f c tk x Es Eo Wf U Hf Ht W Live Al Hk Rt Fm Dl Str Hx Rx Stg Fr SF].
  intros ch x0 Hin Sc Nm.
  change (In ch (remove_at kc (rs_chunks R) ++ open_chunks M (rs_guarded R))) in Hin.
  apply (Cn ch x0); [|exact Sc|exact Nm].
  apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left|right; exact Hin].
  exact (Permutation_in _ (Permutation_sym (remove_at_perm _ kc (rs_chunks R) c (proj1 Ht))) (or_intror Hin)).
Qed.

End Owned.
