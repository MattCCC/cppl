(* Soundness of the rules that go through a pointer's provenance and a chunk
   (docs/SPEC.md MEM-011, MEM-013, MEM-016; RFC 0031 section 5): Offset with
   its bounds, Read, ReadPointer, Write, Begin, End, then Launder and Member.

   Named for the cases the maintainer requires: pointer provenance (each
   access goes through the block, generation and array object the pointer's
   provenance names, access_view), object lifetime by generations (End moves
   the leaves to the next generation, end_invalidates; no chunk of an earlier
   generation covers them, stale_generation_no_chunk). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate.

Open Scope Z_scope.

Lemma at_least_refl : forall s, at_least s s.
Proof. intros []; cbn; [exact I|discriminate|reflexivity]. Qed.

Lemma at_least_initialized : forall s, at_least s Initialized.
Proof. intros []; cbn; [exact I|discriminate|reflexivity]. Qed.

Lemma at_least_live : forall s l, s <> Absent -> at_least s l -> l <> Absent.
Proof. intros [] l N H; cbn in H; [contradiction|exact H|congruence]. Qed.

Lemma agree_rebind : forall {Abs} t s (rho : list (val Abs)) x (m : nat -> bool), t <> s -> m s = false ->
  agree [(t, s)] rho (rebind rho t s x) m.
Proof.
  intros Abs t s rho x m Ne Ms y My. unfold target, rebind. cbn [lookup].
  destruct (Nat.eqb t y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. rewrite nth_update.
    rewrite (proj2 (Nat.eqb_neq s t) (fun H => Ne (eq_sym H))). rewrite nth_update, Nat.eqb_refl. reflexivity.
  - apply Nat.eqb_neq in E. rewrite nth_update.
    rewrite (proj2 (Nat.eqb_neq y t) (fun H => E (eq_sym H))). rewrite nth_update.
    destruct (Nat.eqb y s) eqn:Ys; [apply Nat.eqb_eq in Ys; subst; congruence|reflexivity].
Qed.

Section Access.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* Transitions, inverted.                                                    *)

Lemma step_read_inv : forall rho M t sv p n v e rho' M', step I call_step rho M (ORead t sv p n v) e rho' M' ->
  e = ENormal /\ M' = M /\ exists x, rho' = rebind rho t sv x.
Proof. intros rho M t sv p n v e rho' M' S. inversion S; subst. eauto. Qed.

Lemma step_read_pointer_inv : forall rho M t p v e rho' M',
  step I call_step rho M (OReadPointer t p v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists x, M' = set_ptr M t x.
Proof. intros rho M t p v e rho' M' S. inversion S; subst. eauto. Qed.

Lemma step_write_inv : forall rho M p n v e rho' M', step I call_step rho M (OWrite p n v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a vals, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\ M' = update_mem M b (write_leaves a off (off + Z.of_nat n) Initialized vals).
Proof.
  intros rho M p n v e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 8 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

Lemma step_end_inv : forall rho M p n v e rho' M', step I call_step rho M (OEnd p n v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\ M' = update_mem M b (end_leaves a off (off + Z.of_nat n)).
Proof.
  intros rho M p n v e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 7 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

Lemma step_begin_inv : forall rho M res p n s est v e rho' M',
  step I call_step rho M (OBegin res p n s est v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a vals, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\
    M' = set_ptr (update_mem M b (write_leaves a off (off + Z.of_nat n) est vals)) res
                 (PAddr b (lf_gen (al_leaf a off)) off off (off + Z.of_nat n) s).
Proof.
  intros rho M res p n s est v e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 8 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

Lemma step_launder_inv : forall rho M res p n s e rho' M',
  step I call_step rho M (OLaunder res p n s) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\
    M' = set_ptr M res (PAddr b (lf_gen (al_leaf a off)) off off (off + Z.of_nat n) s).
Proof.
  intros rho M res p n s e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 7 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

Lemma step_offset_inv : forall rho M res p i e rho' M', step I call_step rho M (OOffset res p i) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp, mc_ptr M p = PAddr b g off lo hi sp /\
    M' = set_ptr M res (PAddr b g (off + value Abs I rho i * Z.of_nat sp) lo hi sp).
Proof.
  intros rho M res p i e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 6 eexists. split; [eassumption|reflexivity].
Qed.

Lemma step_member_inv : forall rho M res p lofs n s e rho' M',
  step I call_step rho M (OMember res p lofs n s) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp, mc_ptr M p = PAddr b g off lo hi sp /\
    M' = set_ptr M res (PAddr b g (off + Z.of_nat lofs) (off + Z.of_nat lofs)
                              (off + Z.of_nat lofs + Z.of_nat n) s).
Proof.
  intros rho M res p lofs n s e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 6 eexists. split; [eassumption|reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* Pointer provenance: what an access through a fact and a chunk sees.       *)

Theorem access_view : forall iota rho M R F p f k c gen,
  valid_in I iota rho M R F -> prov_for R p f -> through R k f gen c ->
  mc_ptr M p = PAddr (fst (iota (pv_region f))) (snd (iota (pv_region f)) + pv_gen f)%nat
                     (value Abs I rho (pv_off f)) (value Abs I rho (pv_lo f)) (value Abs I rho (pv_hi f))
                     (pv_stride f) /\
  value Abs I rho (pv_lo f) <= value Abs I rho (pv_off f) <= value Abs I rho (pv_hi f) /\
  exists a, mc_mem M (fst (iota (pv_region f))) = Some a /\
    0 <= value Abs I rho (fp_lo (ch_fp c)) /\
    value Abs I rho (fp_lo (ch_fp c)) <= value Abs I rho (fp_hi (ch_fp c)) /\
    value Abs I rho (fp_hi (ch_fp c)) <= al_size a /\
    (value Abs I rho (fp_lo (ch_fp c)) < value Abs I rho (fp_hi (ch_fp c)) -> al_live a = true) /\
    (forall i, value Abs I rho (fp_lo (ch_fp c)) <= i < value Abs I rho (fp_hi (ch_fp c)) ->
       lf_gen (al_leaf a i) = (snd (iota (pv_region f)) + fp_gen (ch_fp c))%nat /\
       at_least (ch_state c) (lf_state (al_leaf a i))).
Proof.
  intros iota rho M R F p f k c gen V Hf (Hk & Reg & _).
  destruct (prov_of I iota rho M R F p f V Hf) as [Ptr Bd]. split; [exact Ptr|]. split; [exact Bd|].
  destruct (cvalid_head _ _ _ _ (valid_take I iota rho M R F k c Hk V)) as (a & Ha & L0 & L1 & L2 & Live & _ & Lv).
  unfold ichunk in Ha, L0, L1, L2, Live, Lv. cbn [cc_block cc_lo cc_hi] in Ha, L0, L1, L2, Live, Lv.
  rewrite Reg in Ha, Lv.
  exists a. refine (conj Ha (conj L0 (conj L1 (conj L2 (conj Live _))))).
  intros i Hi. destruct (Lv i Hi) as [G S]. exact (conj G S).
Qed.

Lemma access_defined : forall iota rho M R F p f k c n (need : ostate -> Prop),
  valid_in I iota rho M R F -> prov_for R p f -> through R k f true c -> (1 <= n)%nat ->
  value Abs I rho (fp_lo (ch_fp c)) <= value Abs I rho (pv_off f) ->
  value Abs I rho (pv_off f) + Z.of_nat n <= value Abs I rho (fp_hi (ch_fp c)) ->
  value Abs I rho (pv_off f) + Z.of_nat n <= value Abs I rho (pv_hi f) ->
  (forall l, at_least (ch_state c) l -> need l) ->
  access_ok M p (Z.of_nat n) need.
Proof.
  intros iota rho M R F p f k c n need V Hf Ht N Lo Hi Ob Need.
  destruct (access_view iota rho M R F p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  destruct Ht as (_ & _ & Gen). specialize (Gen eq_refl).
  exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
    (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
  split; [exact Ptr|]. split; [exact Ha|]. split; [apply Live; lia|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros i Hi'. destruct (Lv i ltac:(lia)) as [Lg Ls]. split; [rewrite Lg, Gen; reflexivity|exact (Need _ Ls)].
Qed.

(* A chunk held whole, its leaves updated within its bounds, replaced. *)
Lemma valid_replace_whole : forall iota rho M R F k c c' b a lo hi fl,
  valid_in I iota rho M R F -> nth_error (rs_chunks R) k = Some c -> mc_mem M b = Some a ->
  cc_block (ichunk I iota rho c) = b -> ch_perm c = whole -> ch_perm c' = whole ->
  cc_lo (ichunk I iota rho c) <= lo -> hi <= cc_hi (ichunk I iota rho c) ->
  cc_block (ichunk I iota rho c') = b -> cc_lo (ichunk I iota rho c') = cc_lo (ichunk I iota rho c) ->
  cc_hi (ichunk I iota rho c') = cc_hi (ichunk I iota rho c) ->
  (forall i, cc_lo (ichunk I iota rho c) <= i < cc_hi (ichunk I iota rho c) ->
     leaf_ok (ichunk I iota rho c') (al_leaf (set_leaves a lo hi fl) i)) ->
  valid_in I iota rho (update_mem M b (set_leaves a lo hi fl)) (replace_taken R k c') F.
Proof.
  intros iota rho M R F k c c' b a lo hi fl V Hk Ha B W W' Lo Hi B' Lo' Hi' Leaves.
  pose proof (valid_take I iota rho M R F k c Hk V) as Vt.
  split.
  - rewrite (eff_chunks_ptr I iota rho M (update_mem M b (set_leaves a lo hi fl)) _ (fun q => eq_refl)),
            (eff_tokens_ptr iota M (update_mem M b (set_leaves a lo hi fl)) _ (fun q => eq_refl)).
    refine (cvalid_perm _ _ _ _ _ (Permutation_app_tail _ (Permutation_sym (eff_replace I iota rho M R k c')))
              (Permutation_refl _) _).
    exact (cvalid_set_leaves_whole (mc_mem M) b a lo hi fl (ichunk I iota rho c) (ichunk I iota rho c') _ _
             Ha Vt B W Lo Hi B' Lo' Hi' W' Leaves).
  - apply (facts_hold_mem I iota rho M (update_mem M b (set_leaves a lo hi fl)) (replace_taken R k c')
             (fun q => eq_refl)); [|exact (proj2 V)].
    unfold update_mem, with_mem. cbn [mc_mem]. apply mem_keeps_set_leaves. exact Ha.
Qed.

(* ------------------------------------------------------------------------ *)
(* Offset (MEM-013): pointer arithmetic inside the array object.            *)

Lemma value_moved : forall rho f i,
  value Abs I rho (moved f i) = value Abs I rho (pv_off f) + value Abs I rho i * Z.of_nat (pv_stride f).
Proof. intros rho f i. unfold moved. rewrite value_plus', value_times', value_integer'. reflexivity. Qed.

Theorem offset_sound_k : forall G R res p i k f c,
  prov_for R p f -> through R k f true c -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OOffset res p i)
    [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c)); owe_at_most (pv_lo f) (moved f i);
     owe_at_most (moved f i) (pv_hi f)]
    [(ENormal, nstate G (add_prov (overwrite R res) (offset_prov res f i)))].
Proof.
  intros G R res p i k f c Hf Ht U iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]].
  apply owe_below_value in O1. apply owe_at_most_value in O2, O3. rewrite value_moved in O2, O3.
  destruct (access_view iota rho M R F p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Ha|]. split; [exact (Live O1)|]. exact (conj O2 O3).
  - intros e rho' M' S.
    apply step_offset_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & P0 & ->).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
    exists iota. split; [intros ? ?; reflexivity|]. apply valid_in_repoint; [exact U|exact V|].
    unfold prov_holds, offset_prov. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same, value_moved. split; [reflexivity|exact (conj O2 O3)].
Qed.

(* ------------------------------------------------------------------------ *)
(* Read and ReadPointer (MEM-011, MEM-020).                                  *)

Theorem read_sound_k : forall G R t sv p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_state c = Initialized ->
  t <> sv -> state_mentions R sv = false -> context_mentions G sv = false ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (ORead t sv p n v) (owe_access c f n)
    [(ENormal, nstate (rename_context [(t, sv)] G) (rename_state [(t, sv)] R))].
Proof.
  intros G R t sv p n v k f c Hf Ht N St Ne Ms Mg iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]]. apply owe_at_most_value in O1, O2, O3.
  rewrite value_span in O2, O3.
  split.
  - apply (access_defined iota rho M R F p f k c n _ V Hf Ht N O1 O2 O3).
    intros l Hl. rewrite St in Hl. exact Hl.
  - intros e rho' M' S. apply step_read_inv in S as (-> & -> & x & ->).
    eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
    split; [apply (proj2 (sat_rename I [(t, sv)] rho _ G (agree_rebind t sv rho x _ Ne Mg))); exact SG|].
    split; [exact Ok|]. exists iota. split; [intros ? ?; reflexivity|].
    exact (valid_in_rename I iota [(t, sv)] rho _ M R F (agree_rebind t sv rho x _ Ne Ms) V).
Qed.

Theorem read_pointer_sound_k : forall G R t p v k f c,
  prov_for R p f -> through R k f true c -> ch_state c = Initialized -> unguarded R t ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OReadPointer t p v) (owe_access c f 1)
    [(ENormal, nstate G (overwrite R t))].
Proof.
  intros G R t p v k f c Hf Ht St U iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]]. apply owe_at_most_value in O1, O2, O3.
  rewrite value_span in O2, O3.
  split.
  - change 1 with (Z.of_nat 1). apply (access_defined iota rho M R F p f k c 1 _ V Hf Ht (le_n 1) O1 O2 O3).
    intros l Hl. rewrite St in Hl. exact Hl.
  - intros e rho' M' S. apply step_read_pointer_inv in S as (-> & -> & x & ->).
    eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
    exists iota. split; [intros ? ?; reflexivity|]. exact (valid_in_overwrite I iota rho M R F t x U V).
Qed.

(* ------------------------------------------------------------------------ *)
(* Write (MEM-011).                                                          *)

Theorem write_sound_k : forall G R p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OWrite p n v) (owe_access c f n)
    [(ENormal, nstate G (replace_taken R k (restate c (written c f n) v)))].
Proof.
  intros G R p n v k f c Hf Ht N W St iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]]. apply owe_at_most_value in O1, O2, O3.
  rewrite value_span in O2, O3.
  split.
  - apply (access_defined iota rho M R F p f k c n _ V Hf Ht N O1 O2 O3).
    intros l Hl. exact (at_least_live _ _ St Hl).
  - intros e rho' M' S.
    apply step_write_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
    destruct (access_view iota rho M R F p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    rewrite Ha in A0. injection A0 as <-.
    destruct Ht as (Hk & Reg & _).
    eexists. split; [reflexivity|]. split; [exact SG|].
    split; [exact (machine_ok_update M _ a _ Ok Ha)|]. exists iota. split; [intros ? ?; reflexivity|].
    refine (valid_replace_whole iota rho M R F k c (restate c (written c f n) v) _ a _ _ _ V Hk Ha _ W eq_refl _ _ _ eq_refl eq_refl _).
    + unfold ichunk. cbn [cc_block]. rewrite Reg. reflexivity.
    + exact O1.
    + exact O2.
    + unfold ichunk. cbn [cc_block restate ch_fp]. rewrite Reg. reflexivity.
    + intros i Hi. unfold ichunk in Hi. cbn [cc_lo cc_hi] in Hi. destruct (Lv i Hi) as [Lg Ls].
      unfold leaf_ok, ichunk. cbn [al_leaf set_leaves cc_gen cc_state restate ch_fp ch_state].
      rewrite Reg. destruct (in_range _ _ i) eqn:Rg; cbn [lf_gen lf_state].
      * split; [exact Lg|apply at_least_initialized].
      * split; [exact Lg|]. revert Ls. unfold written.
        destruct (ch_state c) eqn:Sc; intros Ls; [exfalso; apply St; first [reflexivity|exact Sc]| |exact Ls].
        destruct (exact c f n) eqn:Ex; [|exact Ls]. exfalso.
        unfold exact in Ex. apply andb_true_iff in Ex as [E1 E2]. apply term_eqb_eq in E1, E2.
        rewrite E1 in Hi. rewrite E2, value_span in Hi.
        assert (Ir : in_range (value Abs I rho (pv_off f)) (value Abs I rho (pv_off f) + Z.of_nat n) i = true)
          by (apply in_range_true; lia).
        rewrite Ir in Rg. discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* Begin and End (MEM-011): lifetimes, by generations.                       *)

Theorem begin_sound_k : forall G R res p n s est v k f c,
  prov_for R p f -> through R k f false c -> (1 <= n)%nat ->
  ch_perm c = whole -> ch_state c = Absent -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OBegin res p n s est v)
    [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)]
    [(ENormal, nstate G (add_prov (overwrite (replace_taken R k (restate c est v)) res)
                                  (begin_prov res f c n s)))].
Proof.
  intros G R res p n s est v k f c Hf Ht N W St U iota rho M F Ok V SG OW.
  destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_equal_value in O1, O2. rewrite value_span in O2.
  destruct (access_view iota rho M R F p f k c false V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Ha|]. split; [apply Live; lia|]. lia.
  - intros e rho' M' S.
    apply step_begin_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    rewrite Ha in A0. injection A0 as <-.
    destruct Ht as (Hk & Reg & _).
    destruct (Lv (value Abs I rho (pv_off f)) ltac:(lia)) as [G0 _].
    eexists. split; [reflexivity|]. split; [exact SG|].
    split; [exact (machine_ok_set_ptr _ _ _ (machine_ok_update M _ a _ Ok Ha))|]. exists iota. split; [intros ? ?; reflexivity|].
    apply valid_in_repoint; [exact U| |].
    + refine (valid_replace_whole iota rho M R F k c (restate c est v) _ a _ _ _ V Hk Ha _ W eq_refl _ _ _ eq_refl eq_refl _).
      * unfold ichunk. cbn [cc_block]. rewrite Reg. reflexivity.
      * unfold ichunk. cbn [cc_lo]. lia.
      * unfold ichunk. cbn [cc_hi]. lia.
      * unfold ichunk. cbn [cc_block restate ch_fp]. rewrite Reg. reflexivity.
      * intros i Hi. unfold ichunk in Hi. cbn [cc_lo cc_hi] in Hi. destruct (Lv i Hi) as [Lg _].
        unfold leaf_ok, ichunk. cbn [al_leaf set_leaves cc_gen cc_state restate ch_fp ch_state].
        rewrite Reg.
        assert (Ir : in_range (value Abs I rho (pv_off f)) (value Abs I rho (pv_off f) + Z.of_nat n) i = true)
          by (apply in_range_true; lia).
        rewrite Ir. cbn [lf_gen lf_state]. split; [exact Lg|apply at_least_refl].
    + unfold prov_holds, begin_prov. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
      rewrite set_ptr_same, value_span, G0. split; [reflexivity|lia].
Qed.

Theorem end_sound_k : forall G R p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OEnd p n v)
    [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n);
     owe_at_most (span f n) (pv_hi f)]
    [(ENormal, nstate G (replace_taken R k (ended c v)))].
Proof.
  intros G R p n v k f c Hf Ht N W St iota rho M F Ok V SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]].
  apply owe_equal_value in O1, O2. apply owe_at_most_value in O3. rewrite value_span in O2, O3.
  split.
  - apply (access_defined iota rho M R F p f k c n _ V Hf Ht N); [lia|lia|exact O3|].
    intros l Hl. exact (at_least_live _ _ St Hl).
  - intros e rho' M' S.
    apply step_end_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
    destruct (access_view iota rho M R F p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    rewrite Ha in A0. injection A0 as <-.
    destruct Ht as (Hk & Reg & _).
    eexists. split; [reflexivity|]. split; [exact SG|].
    split; [exact (machine_ok_update M _ a _ Ok Ha)|]. exists iota. split; [intros ? ?; reflexivity|].
    refine (valid_replace_whole iota rho M R F k c (ended c v) _ a _ _ _ V Hk Ha _ W eq_refl _ _ _ eq_refl eq_refl _).
    + unfold ichunk. cbn [cc_block]. rewrite Reg. reflexivity.
    + unfold ichunk. cbn [cc_lo]. lia.
    + unfold ichunk. cbn [cc_hi]. lia.
    + unfold ichunk. cbn [cc_block ended end_fp ch_fp fp_region]. rewrite Reg. reflexivity.
    + intros i Hi. unfold ichunk in Hi. cbn [cc_lo cc_hi] in Hi. destruct (Lv i Hi) as [Lg _].
      unfold leaf_ok, ichunk. cbn [al_leaf set_leaves cc_gen cc_state ended end_fp ch_fp ch_state fp_region fp_gen].
      rewrite Reg.
      assert (Ir : in_range (value Abs I rho (pv_off f)) (value Abs I rho (pv_off f) + Z.of_nat n) i = true)
        by (apply in_range_true; lia).
      rewrite Ir. cbn [lf_gen lf_state]. split; [rewrite Lg; lia|exact Logic.I].
Qed.

(* Object lifetime: after End, every pointer formed at the earlier
   generation of an ended leaf accesses nothing there (a stale pointer after
   End is undefined to use). *)
Theorem end_invalidates : forall rho M p n v rho' M' b g off lo hi s q g' off' lo' hi' s' m need a,
  step I call_step rho M (OEnd p n v) ENormal rho' M' -> mc_ptr M p = PAddr b g off lo hi s ->
  mc_mem M b = Some a -> off <= off' < off + Z.of_nat n -> lf_gen (al_leaf a off') = g' ->
  mc_ptr M' q = PAddr b g' off' lo' hi' s' -> 0 < m -> ~ access_ok M' q m need.
Proof.
  intros rho M p n v rho' M' b g off lo hi s q g' off' lo' hi' s' m need a S P A In G Q Pos.
  apply step_end_inv in S as (_ & _ & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
  rewrite P in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
  rewrite A in A0. injection A0 as <-.
  apply (access_stale_undefined _ q m need b g' off' lo' hi' s' (end_leaves a off (off + Z.of_nat n)) Q).
  - unfold update_mem, with_mem. cbn [mc_mem]. apply set_block_same.
  - exact Pos.
  - unfold end_leaves. cbn [al_leaf set_leaves].
    rewrite (proj2 (in_range_true off (off + Z.of_nat n) off') In). cbn [lf_gen]. lia.
Qed.

(* And in a valid state no chunk of another generation than a leaf's covers
   it: a stale provenance names no chunk an access could go through. *)
Theorem stale_generation_no_chunk : forall iota rho M R F c b a i,
  valid_in I iota rho M R F -> In c (eff_chunks I iota rho M R) -> cc_block c = b -> mc_mem M b = Some a ->
  cc_lo c <= i < cc_hi c -> lf_gen (al_leaf a i) = cc_gen c.
Proof.
  intros iota rho M R F c b a i [(C & _) _] In B A Hi.
  rewrite Forall_forall in C. destruct (C c (in_or_app _ _ _ (or_introl In))) as (a' & Ha' & _ & _ & _ & _ & _ & Lv).
  rewrite B, A in Ha'. injection Ha' as <-. destruct (Lv i Hi) as [G _]. exact G.
Qed.

(* ------------------------------------------------------------------------ *)
(* Launder and Member (MEM-013).                                             *)

Theorem launder_sound_k : forall G R res p n s k f c,
  prov_for R p f -> through R k f false c -> (1 <= n)%nat -> ch_state c <> Absent -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OLaunder res p n s)
    [owe_at_most (fp_lo (ch_fp c)) (pv_off f); owe_at_most (span f n) (fp_hi (ch_fp c))]
    [(ENormal, nstate G (add_prov (overwrite R res) (begin_prov res f c n s)))].
Proof.
  intros G R res p n s k f c Hf Ht N St U iota rho M F Ok V SG OW.
  destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_at_most_value in O1, O2. rewrite value_span in O2.
  destruct (access_view iota rho M R F p f k c false V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  destruct (Lv (value Abs I rho (pv_off f)) ltac:(lia)) as [G0 _].
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Ha|]. split; [apply Live; lia|]. split; [lia|]. split; [lia|].
    intros i Hi. destruct (Lv i ltac:(lia)) as [Lg Ls]. split; [rewrite Lg, G0; reflexivity|].
    exact (at_least_live _ _ St Ls).
  - intros e rho' M' S.
    apply step_launder_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    rewrite Ha in A0. injection A0 as <-.
    eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
    exists iota. split; [intros ? ?; reflexivity|]. apply valid_in_repoint; [exact U|exact V|].
    unfold prov_holds, begin_prov. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same, value_span, G0. split; [reflexivity|lia].
Qed.

Theorem member_sound_k : forall G R res p lofs n s k f c,
  prov_for R p f -> through R k f true c -> (lofs + n <= pv_stride f)%nat -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OMember res p lofs n s)
    [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c));
     owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f)]
    [(ENormal, nstate G (add_prov (overwrite R res) (member_prov res f lofs n s)))].
Proof.
  intros G R res p lofs n s k f c Hf Ht Fit U iota rho M F Ok V SG OW.
  destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_below_value in O1. apply owe_at_most_value in O2.
  rewrite value_plus', value_integer' in O2.
  destruct (access_view iota rho M R F p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Ha|]. split; [exact (Live O1)|]. split; [lia|]. split; [lia|exact Fit].
  - intros e rho' M' S.
    apply step_member_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & P0 & ->).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
    exists iota. split; [intros ? ?; reflexivity|]. apply valid_in_repoint; [exact U|exact V|].
    unfold prov_holds, member_prov, member_base. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same, !value_plus', !value_integer'. split; [reflexivity|lia].
Qed.

(* The lane-5 statements, unchanged: each rule above keeps the whole region
   interpretation, so it is sound in the plain sense too. *)
Local Ltac from_k H := intros; eapply rule_sound_k_sound; eapply H; eassumption.

Theorem offset_sound : forall G R res p i k f c,
  prov_for R p f -> through R k f true c -> unguarded R res ->
  rule_sound I call_defined call_step G R (OOffset res p i)
    [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c)); owe_at_most (pv_lo f) (moved f i);
     owe_at_most (moved f i) (pv_hi f)]
    [(ENormal, nstate G (add_prov (overwrite R res) (offset_prov res f i)))].
Proof. from_k offset_sound_k. Qed.

Theorem read_sound : forall G R t sv p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_state c = Initialized ->
  t <> sv -> state_mentions R sv = false -> context_mentions G sv = false ->
  rule_sound I call_defined call_step G R (ORead t sv p n v) (owe_access c f n)
    [(ENormal, nstate (rename_context [(t, sv)] G) (rename_state [(t, sv)] R))].
Proof. from_k read_sound_k. Qed.

Theorem read_pointer_sound : forall G R t p v k f c,
  prov_for R p f -> through R k f true c -> ch_state c = Initialized -> unguarded R t ->
  rule_sound I call_defined call_step G R (OReadPointer t p v) (owe_access c f 1)
    [(ENormal, nstate G (overwrite R t))].
Proof. from_k read_pointer_sound_k. Qed.

Theorem write_sound : forall G R p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
  rule_sound I call_defined call_step G R (OWrite p n v) (owe_access c f n)
    [(ENormal, nstate G (replace_taken R k (restate c (written c f n) v)))].
Proof. from_k write_sound_k. Qed.

Theorem begin_sound : forall G R res p n s est v k f c,
  prov_for R p f -> through R k f false c -> (1 <= n)%nat ->
  ch_perm c = whole -> ch_state c = Absent -> unguarded R res ->
  rule_sound I call_defined call_step G R (OBegin res p n s est v)
    [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)]
    [(ENormal, nstate G (add_prov (overwrite (replace_taken R k (restate c est v)) res)
                                  (begin_prov res f c n s)))].
Proof. from_k begin_sound_k. Qed.

Theorem end_sound : forall G R p n v k f c,
  prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
  rule_sound I call_defined call_step G R (OEnd p n v)
    [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n);
     owe_at_most (span f n) (pv_hi f)]
    [(ENormal, nstate G (replace_taken R k (ended c v)))].
Proof. from_k end_sound_k. Qed.

Theorem launder_sound : forall G R res p n s k f c,
  prov_for R p f -> through R k f false c -> (1 <= n)%nat -> ch_state c <> Absent -> unguarded R res ->
  rule_sound I call_defined call_step G R (OLaunder res p n s)
    [owe_at_most (fp_lo (ch_fp c)) (pv_off f); owe_at_most (span f n) (fp_hi (ch_fp c))]
    [(ENormal, nstate G (add_prov (overwrite R res) (begin_prov res f c n s)))].
Proof. from_k launder_sound_k. Qed.

Theorem member_sound : forall G R res p lofs n s k f c,
  prov_for R p f -> through R k f true c -> (lofs + n <= pv_stride f)%nat -> unguarded R res ->
  rule_sound I call_defined call_step G R (OMember res p lofs n s)
    [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c));
     owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f)]
    [(ENormal, nstate G (add_prov (overwrite R res) (member_prov res f lofs n s)))].
Proof. from_k member_sound_k. Qed.

End Access.
