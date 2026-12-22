(* Soundness of the ghost steps (docs/SPEC.md MEM-018): each step, with what
   it owes, turns a state valid with a frame into one valid with the same
   frame in the same runtime state. Splits and joins of ranges and of
   permissions keep the load over every leaf exactly; Forget weakens an
   object state; Revise changes a version, which carries no runtime meaning;
   drops only leak. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceJudgment ResourceUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Lists.                                                                    *)

Lemma nth_error_remove_at_lt : forall (A : Type) k (xs : list A) i,
  (i < k)%nat -> nth_error (remove_at k xs) i = nth_error xs i.
Proof.
  induction k as [|k IH]; intros xs i H; [lia|].
  destruct xs as [|x xs]; [reflexivity|]. destruct i as [|i]; cbn; [reflexivity|]. apply IH. lia.
Qed.

Lemma erase_two_perm : forall (A : Type) i j (xs : list A) x y,
  i <> j -> nth_error xs i = Some x -> nth_error xs j = Some y ->
  Permutation xs (x :: y :: erase_two i j xs).
Proof.
  intros A i j xs x y Ne Hi Hj. unfold erase_two.
  destruct (Nat.lt_ge_cases i j) as [Lt|Ge].
  - rewrite Nat.max_r, Nat.min_l by lia.
    pose proof (remove_at_perm A j xs y Hj) as P1.
    assert (Hi' : nth_error (remove_at j xs) i = Some x) by (rewrite nth_error_remove_at_lt by lia; exact Hi).
    pose proof (remove_at_perm A i (remove_at j xs) x Hi') as P2.
    eapply perm_trans; [exact P1|]. eapply perm_trans; [apply perm_skip; exact P2|]. apply perm_swap.
  - rewrite Nat.max_l, Nat.min_r by lia.
    pose proof (remove_at_perm A i xs x Hi) as P1.
    assert (Hj' : nth_error (remove_at i xs) j = Some y) by (rewrite nth_error_remove_at_lt by lia; exact Hj).
    pose proof (remove_at_perm A j (remove_at i xs) y Hj') as P2.
    eapply perm_trans; [exact P1|]. apply perm_skip. exact P2.
Qed.

Lemma perm_front1 : forall (A : Type) (x : A) l1 l2, Permutation (x :: l1 ++ l2) (l1 ++ [x] ++ l2).
Proof. intros. cbn [app]. apply Permutation_middle. Qed.

Lemma perm_front2 : forall (A : Type) (x y : A) l1 l2, Permutation (x :: y :: l1 ++ l2) (l1 ++ [x; y] ++ l2).
Proof.
  intros. cbn [app]. eapply perm_trans; [apply perm_skip; apply Permutation_middle|].
  apply (Permutation_middle l1 (y :: l2) x).
Qed.

(* ------------------------------------------------------------------------ *)
(* Concrete validity under the rearrangements.                               *)

Lemma cvalid_split : forall mem cc cl ch rest ts,
  cvalid mem (cc :: rest) ts ->
  cc_block cl = cc_block cc -> cc_block ch = cc_block cc -> cc_gen cl = cc_gen cc -> cc_gen ch = cc_gen cc ->
  cc_perm cl = cc_perm cc -> cc_perm ch = cc_perm cc -> cc_state cl = cc_state cc -> cc_state ch = cc_state cc ->
  cc_lo cl = cc_lo cc -> cc_hi cl = cc_lo ch -> cc_hi ch = cc_hi cc -> cc_lo cc <= cc_hi cl <= cc_hi cc ->
  cvalid mem (cl :: ch :: rest) ts.
Proof.
  intros mem cc cl ch rest ts (C & L & T & N) Bl Bh Gl Gh Pl Ph Sl Sh Lo Md Hi Bd.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & P & Lv). pose proof (Forall_inv_tail C) as Cr.
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [|constructor; [|exact Cr]].
    + exists a. rewrite Bl. refine (conj Ha (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); [lia|lia|lia| | |].
      * intros H. apply Live. lia.
      * rewrite Pl. exact P.
      * intros i Hi'. destruct (Lv i ltac:(lia)) as [G S]. split; [rewrite Gl; exact G|rewrite Sl; exact S].
    + exists a. rewrite Bh. refine (conj Ha (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); [lia|lia|lia| | |].
      * intros H. apply Live. lia.
      * rewrite Ph. exact P.
      * intros i Hi'. destruct (Lv i ltac:(lia)) as [G S]. split; [rewrite Gh; exact G|rewrite Sh; exact S].
  - intros b i. specialize (L b i). cbn [load] in *.
    unfold coversb in *. rewrite Bl, Bh, Lo, Hi, Pl, Ph. rewrite <- Md.
    destruct (Nat.eqb (cc_block cc) b); cbn [andb] in *; [|lia].
    destruct (Z.leb_spec (cc_lo cc) i); destruct (Z.ltb_spec i (cc_hi cl));
      destruct (Z.leb_spec (cc_hi cl) i); destruct (Z.ltb_spec i (cc_hi cc)); cbn [andb] in *; lia.
Qed.

Lemma cvalid_join : forall mem cl ch cj rest ts,
  cvalid mem (cl :: ch :: rest) ts ->
  cc_block ch = cc_block cl -> cc_gen ch = cc_gen cl -> cc_perm ch = cc_perm cl -> cc_state ch = cc_state cl ->
  cc_lo ch = cc_hi cl ->
  cc_block cj = cc_block cl -> cc_gen cj = cc_gen cl -> cc_perm cj = cc_perm cl -> cc_state cj = cc_state cl ->
  cc_lo cj = cc_lo cl -> cc_hi cj = cc_hi ch ->
  cvalid mem (cj :: rest) ts.
Proof.
  intros mem cl ch cj rest ts (C & L & T & N) Bh Gh Ph Sh Md Bj Gj Pj Sj Lj Hj.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & P & Lv).
  pose proof (Forall_inv (Forall_inv_tail C)) as (a' & Ha' & M0 & M1 & M2 & Live' & P' & Lv').
  pose proof (Forall_inv_tail (Forall_inv_tail C)) as Cr.
  rewrite Bh, Ha in Ha'. injection Ha' as <-.
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [|exact Cr].
    exists a. rewrite Bj. refine (conj Ha (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); [lia|lia|lia| | |].
    + intros H. destruct (Z_lt_le_dec (cc_lo cl) (cc_hi cl)) as [Lt|Ge]; [exact (Live Lt)|]. apply Live'. lia.
    + rewrite Pj. exact P.
    + intros i Hi. destruct (Z_lt_le_dec i (cc_hi cl)) as [Lt|Ge].
      * destruct (Lv i ltac:(lia)) as [G S]. split; [rewrite Gj; exact G|rewrite Sj; exact S].
      * destruct (Lv' i ltac:(lia)) as [G S]. split; [rewrite Gj, <- Gh; exact G|rewrite Sj, <- Sh; exact S].
  - intros b i. specialize (L b i). cbn [load] in *.
    unfold coversb in *. rewrite Bj, Bh, Lj, Hj, Pj, Ph, Md in *.
    destruct (Nat.eqb (cc_block cl) b); cbn [andb] in *; [|lia].
    destruct (Z.leb_spec (cc_lo cl) i); destruct (Z.ltb_spec i (cc_hi cl));
      destruct (Z.leb_spec (cc_hi cl) i); destruct (Z.ltb_spec i (cc_hi ch)); cbn [andb] in *; lia.
Qed.

Lemma cvalid_split_perm : forall mem cc cp rest ts,
  cvalid mem (cc :: rest) ts -> cc_block cp = cc_block cc -> cc_gen cp = cc_gen cc -> cc_lo cp = cc_lo cc ->
  cc_hi cp = cc_hi cc -> cc_state cp = cc_state cc -> perm_ok (cc_perm cp) ->
  2 * pvalue (cc_perm cp) = pvalue (cc_perm cc) ->
  cvalid mem (cp :: cp :: rest) ts.
Proof.
  intros mem cc cp rest ts (C & L & T & N) B G Lo Hi S Pk Pv.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & P & Lv). pose proof (Forall_inv_tail C) as Cr.
  assert (Ok : chunk_ok mem cp).
  { exists a. rewrite B, Lo, Hi. refine (conj Ha (conj L0 (conj L1 (conj L2 (conj Live (conj Pk _)))))).
    intros i Hi'. destruct (Lv i Hi') as [Gi Si]. split; [rewrite G; exact Gi|rewrite S; exact Si]. }
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [exact Ok|constructor; [exact Ok|exact Cr]].
  - intros b i. specialize (L b i). cbn [load] in *.
    assert (E : coversb cp b i = coversb cc b i) by (unfold coversb; rewrite B, Lo, Hi; reflexivity).
    rewrite E. destruct (coversb cc b i); lia.
Qed.

Lemma cvalid_join_perm : forall mem c1 c2 cj rest ts,
  cvalid mem (c1 :: c2 :: rest) ts -> cc_block c2 = cc_block c1 -> cc_lo c2 = cc_lo c1 -> cc_hi c2 = cc_hi c1 ->
  cc_block cj = cc_block c1 -> cc_gen cj = cc_gen c1 -> cc_lo cj = cc_lo c1 -> cc_hi cj = cc_hi c1 ->
  cc_state cj = cc_state c1 -> perm_ok (cc_perm cj) ->
  pvalue (cc_perm cj) = pvalue (cc_perm c1) + pvalue (cc_perm c2) ->
  cvalid mem (cj :: rest) ts.
Proof.
  intros mem c1 c2 cj rest ts (C & L & T & N) B2 L2' H2 B G Lo Hi S Pk Pv.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & P & Lv).
  pose proof (Forall_inv_tail (Forall_inv_tail C)) as Cr.
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [|exact Cr]. exists a. rewrite B, Lo, Hi.
    refine (conj Ha (conj L0 (conj L1 (conj L2 (conj Live (conj Pk _)))))).
    intros i Hi'. destruct (Lv i Hi') as [Gi Si]. split; [rewrite G; exact Gi|rewrite S; exact Si].
  - intros b i. specialize (L b i). cbn [load] in *.
    assert (E1 : coversb cj b i = coversb c1 b i) by (unfold coversb; rewrite B, Lo, Hi; reflexivity).
    assert (E2 : coversb c2 b i = coversb c1 b i) by (unfold coversb; rewrite B2, L2', H2; reflexivity).
    rewrite E1. rewrite E2 in L. destruct (coversb c1 b i); lia.
Qed.

Lemma cvalid_weaken : forall mem cc cw rest ts,
  cvalid mem (cc :: rest) ts -> cc_block cw = cc_block cc -> cc_gen cw = cc_gen cc -> cc_lo cw = cc_lo cc ->
  cc_hi cw = cc_hi cc -> cc_perm cw = cc_perm cc ->
  (forall l, at_least (cc_state cc) l -> at_least (cc_state cw) l) -> cvalid mem (cw :: rest) ts.
Proof.
  intros mem cc cw rest ts (C & L & T & N) B G Lo Hi P W.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & Pk & Lv). pose proof (Forall_inv_tail C) as Cr.
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [|exact Cr]. exists a. rewrite B, Lo, Hi, P.
    refine (conj Ha (conj L0 (conj L1 (conj L2 (conj Live (conj Pk _)))))).
    intros i Hi'. destruct (Lv i Hi') as [Gi Si]. split; [rewrite G; exact Gi|exact (W _ Si)].
  - intros b i. specialize (L b i). cbn [load] in *.
    assert (E : coversb cw b i = coversb cc b i) by (unfold coversb; rewrite B, Lo, Hi; reflexivity).
    rewrite E, P. exact L.
Qed.

(* A chunk of no leaf in any object state: nothing is said of a leaf. *)
Lemma cvalid_restate_empty : forall mem cc cw rest ts,
  cvalid mem (cc :: rest) ts -> cc_block cw = cc_block cc -> cc_lo cw = cc_lo cc ->
  cc_hi cw = cc_hi cc -> cc_perm cw = cc_perm cc -> cc_hi cc <= cc_lo cc -> cvalid mem (cw :: rest) ts.
Proof.
  intros mem cc cw rest ts (C & L & T & N) B Lo Hi P Em.
  pose proof (Forall_inv C) as (a & Ha & L0 & L1 & L2 & Live & Pk & Lv). pose proof (Forall_inv_tail C) as Cr.
  split; [|split; [|split; [exact T|exact N]]].
  - constructor; [|exact Cr]. exists a. rewrite B, Lo, Hi, P.
    refine (conj Ha (conj L0 (conj L1 (conj L2 (conj Live (conj Pk _)))))).
    intros i Hi'. exfalso. lia.
  - intros b i. specialize (L b i). cbn [load] in *.
    assert (E : coversb cw b i = coversb cc b i) by (unfold coversb; rewrite B, Lo, Hi; reflexivity).
    rewrite E, P. exact L.
Qed.

Section Ghost.
Context {Abs : Type} (I : interp Abs).

Lemma valid_chunks_perm : forall iota rho M R F cs,
  valid_in I iota rho M R F -> Permutation (rs_chunks R) cs ->
  cvalid (mc_mem M) (map (ichunk I iota rho) cs ++ map (ichunk I iota rho) (open_chunks M (rs_guarded R)) ++ fr_chunks F)
         (eff_tokens iota M R ++ fr_tokens F).
Proof.
  intros iota rho M R F cs [Vc _] P. refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Vc).
  unfold eff_chunks. rewrite map_app, <- app_assoc. apply Permutation_app_tail. apply Permutation_map. exact P.
Qed.

Lemma valid_with_chunks : forall iota rho M R F cs,
  facts_hold I iota rho M R ->
  cvalid (mc_mem M) (map (ichunk I iota rho) cs ++ map (ichunk I iota rho) (open_chunks M (rs_guarded R)) ++ fr_chunks F)
         (eff_tokens iota M R ++ fr_tokens F) ->
  valid_in I iota rho M (with_chunks R cs) F.
Proof.
  intros iota rho M R F cs Fs X. split; [|exact Fs].
  unfold eff_chunks, with_chunks. cbn [rs_chunks rs_guarded]. rewrite map_app, <- app_assoc. exact X.
Qed.

(* Rearranging the chunks: the concrete list taken apart at the front and
   put back at the end. *)
Lemma valid_rechunk1 : forall iota rho M R F k c cs' x,
  valid_in I iota rho M R F -> nth_error (rs_chunks R) k = Some c ->
  (forall rest ts, cvalid (mc_mem M) (ichunk I iota rho c :: rest) ts -> cvalid (mc_mem M) (ichunk I iota rho x :: rest) ts) ->
  cs' = remove_at k (rs_chunks R) ++ [x] ->
  valid_in I iota rho M (with_chunks R cs') F.
Proof.
  intros iota rho M R F k c cs' x V Hk Step ->.
  apply valid_with_chunks; [exact (proj2 V)|].
  pose proof (Step _ _ (valid_chunks_perm iota rho M R F _ V (remove_at_perm _ k _ c Hk))) as X.
  refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) X).
  rewrite map_app. cbn [map]. rewrite <- app_assoc. apply perm_front1.
Qed.

Theorem ghost_sound : forall tbl R s ow R', ghost_rule tbl R s ow R' ->
  forall iota rho M F, valid_in I iota rho M R F -> owed_all I rho ow -> valid_in I iota rho M R' F.
Proof.
  intros tbl R s ow R' H iota rho M F V OW.
  destruct H as [k m c Hk|i j v c1 c2 v' Ne Hi Hj Hr Hg Hm Hp Hs _|k c h Hk Hh|i j c1 c2 t Ne Hi Hj Hf Hs Ht
                |k c Hk Hin|k c Hk|j t Hj|j g Hj|k c v ow Hk _|k c Hk Hin].
  - (* SplitRange *)
    destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_at_most_value in O1, O2.
    apply valid_with_chunks; [exact (proj2 V)|].
    pose proof (valid_chunks_perm iota rho M R F _ V (remove_at_perm _ k _ c Hk)) as X.
    pose proof (cvalid_split _ _ (ichunk I iota rho (with_bounds c (fp_lo (ch_fp c)) m (ch_version c)))
                  (ichunk I iota rho (with_bounds c m (fp_hi (ch_fp c)) (ch_version c))) _ _ X
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  (conj O1 O2)) as Y.
    refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Y).
    rewrite map_app. cbn [map]. rewrite <- app_assoc. apply perm_front2.
  - (* JoinRange *)
    apply valid_with_chunks; [exact (proj2 V)|].
    pose proof (valid_chunks_perm iota rho M R F _ V (erase_two_perm _ i j _ c1 c2 Ne Hi Hj)) as X.
    assert (Bh : cc_block (ichunk I iota rho c2) = cc_block (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_block]; rewrite Hr; reflexivity).
    assert (Gh : cc_gen (ichunk I iota rho c2) = cc_gen (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_gen]; rewrite Hr, Hg; reflexivity).
    assert (Ph : cc_perm (ichunk I iota rho c2) = cc_perm (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_perm]; rewrite Hp; reflexivity).
    assert (Sh : cc_state (ichunk I iota rho c2) = cc_state (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_state]; rewrite Hs; reflexivity).
    assert (Md : cc_lo (ichunk I iota rho c2) = cc_hi (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_lo cc_hi]; rewrite Hm; reflexivity).
    pose proof (cvalid_join _ (ichunk I iota rho c1) (ichunk I iota rho c2)
                  (ichunk I iota rho (with_bounds c1 (fp_lo (ch_fp c1)) (fp_hi (ch_fp c2)) v')) _ _ X
                  Bh Gh Ph Sh Md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as Y.
    refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Y).
    rewrite map_app. cbn [map]. rewrite <- app_assoc. apply perm_front1.
  - (* SplitPerm *)
    destruct (half_value _ _ Hh) as [Pk Pv].
    apply valid_with_chunks; [exact (proj2 V)|].
    pose proof (valid_chunks_perm iota rho M R F _ V (remove_at_perm _ k _ c Hk)) as X.
    pose proof (cvalid_split_perm _ _ (ichunk I iota rho (with_perm c h)) _ _ X
                  eq_refl eq_refl eq_refl eq_refl eq_refl Pk Pv) as Y.
    refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Y).
    rewrite map_app. cbn [map]. rewrite <- app_assoc. apply perm_front2.
  - (* JoinPerm *)
    destruct (sum_value _ _ _ Ht) as [Pk Pv].
    apply valid_with_chunks; [exact (proj2 V)|].
    pose proof (valid_chunks_perm iota rho M R F _ V (erase_two_perm _ i j _ c1 c2 Ne Hi Hj)) as X.
    assert (B2 : cc_block (ichunk I iota rho c2) = cc_block (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_block]; rewrite Hf; reflexivity).
    assert (L2 : cc_lo (ichunk I iota rho c2) = cc_lo (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_lo]; rewrite Hf; reflexivity).
    assert (H2 : cc_hi (ichunk I iota rho c2) = cc_hi (ichunk I iota rho c1))
      by (unfold ichunk; cbn [cc_hi]; rewrite Hf; reflexivity).
    pose proof (cvalid_join_perm _ (ichunk I iota rho c1) (ichunk I iota rho c2) (ichunk I iota rho (with_perm c1 t))
                  _ _ X B2 L2 H2 eq_refl eq_refl eq_refl eq_refl eq_refl Pk Pv) as Y.
    refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Y).
    rewrite map_app. cbn [map]. rewrite <- app_assoc. apply perm_front1.
  - (* Forget *)
    apply (valid_rechunk1 iota rho M R F k c _ (with_state c Indeterminate) V Hk); [|reflexivity].
    intros rest ts X.
    apply (cvalid_weaken _ (ichunk I iota rho c) (ichunk I iota rho (with_state c Indeterminate)) _ _ X
             eq_refl eq_refl eq_refl eq_refl eq_refl).
    unfold ichunk. cbn [cc_state with_state ch_state]. rewrite Hin. intros l Hl. cbn in Hl. cbn. congruence.
  - (* DropChunk *)
    refine (valid_in_shrink I iota rho M R _ F [c] [] [] _ _ _ _ V).
    + cbn [with_chunks rs_chunks]. eapply perm_trans; [apply remove_at_perm; exact Hk|].
      apply Permutation_cons_append.
    + cbn [with_chunks rs_releases]. rewrite app_nil_r. reflexivity.
    + cbn [with_chunks rs_guarded]. rewrite app_nil_r. reflexivity.
    + split; [apply incl_refl|split; apply incl_refl].
  - (* DropRelease *)
    refine (valid_in_shrink I iota rho M R _ F [] [t] [] _ _ _ _ V).
    + cbn [with_releases rs_chunks]. rewrite app_nil_r. reflexivity.
    + cbn [with_releases rs_releases]. eapply perm_trans; [apply remove_at_perm; exact Hj|].
      apply Permutation_cons_append.
    + cbn [with_releases rs_guarded]. rewrite app_nil_r. reflexivity.
    + split; [apply incl_refl|split; apply incl_refl].
  - (* DropGuarded *)
    refine (valid_in_shrink I iota rho M R _ F [] [] [g] _ _ _ _ V).
    + cbn [with_guarded rs_chunks]. rewrite app_nil_r. reflexivity.
    + cbn [with_guarded rs_releases]. rewrite app_nil_r. reflexivity.
    + cbn [with_guarded rs_guarded]. eapply perm_trans; [apply remove_at_perm; exact Hj|].
      apply Permutation_cons_append.
    + split; [apply incl_refl|split; apply incl_refl].
  - (* Revise *)
    apply (valid_rechunk1 iota rho M R F k c _ (with_version c v) V Hk); [|reflexivity].
    intros rest ts X. exact X.
  - (* Forget, of an indeterminate chunk owed empty *)
    pose proof (owed_1 I rho _ OW) as O1. apply owe_at_most_value in O1.
    apply (valid_rechunk1 iota rho M R F k c _ (with_state c Initialized) V Hk); [|reflexivity].
    intros rest ts X.
    apply (cvalid_restate_empty _ (ichunk I iota rho c) (ichunk I iota rho (with_state c Initialized)) _ _ X
             eq_refl eq_refl eq_refl eq_refl).
    exact O1.
Qed.

Theorem ghosts_sound : forall tbl R ss ow R', ghost_rules tbl R ss ow R' ->
  forall iota rho M F, valid_in I iota rho M R F -> owed_all I rho ow -> valid_in I iota rho M R' F.
Proof.
  intros tbl. induction 1 as [R|R s ss o os R1 R2 G Gs IH]; intros iota rho M F V OW; [exact V|].
  unfold owed_all in OW. apply Forall_app in OW as [O Os].
  exact (IH iota rho M F (ghost_sound tbl R s o R1 G iota rho M F V O) Os).
Qed.

End Ghost.
