(* What a step does to validity, independent of the rule that justifies it:
   an update of the leaves of a chunk held whole, the release of a block
   held whole with its authority, the allocation of a fresh block, a new
   pointer value with its facts, and the bookkeeping of which chunk of a state
   a rule takes (docs/SPEC.md MEM-010 to MEM-016).

   The frame is part of every concrete list here, so each lemma is a frame
   lemma: what is held elsewhere stays valid. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceJudgment.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Concrete validity under memory updates.                                   *)

(* A chunk held whole is the only chunk over each of its leaves. *)
Lemma whole_excludes : forall mem cc rest ts c b i,
  cvalid mem (cc :: rest) ts -> cc_perm cc = whole -> cc_block cc = b -> cc_lo cc <= i < cc_hi cc ->
  In c rest -> cc_block c = b -> cc_lo c <= i < cc_hi c -> False.
Proof.
  intros mem cc rest ts c b i (C & L & _) W B Hi In Bc Hc.
  pose proof (Forall_inv_tail C) as Cr.
  assert (Cv : coversb cc b i = true) by (apply coversb_true; auto).
  pose proof (whole_exclusive cc rest b i (chunks_perms_ok _ _ Cr) (L b i) W Cv c In) as E.
  assert (coversb c b i = true) by (apply coversb_true; auto). congruence.
Qed.

Lemma load_none : forall cs b i, (forall c, In c cs -> cc_block c <> b) -> load cs b i = 0.
Proof.
  induction cs as [|c cs IH]; intros b i H; [reflexivity|]. cbn [load].
  assert (E : coversb c b i = false).
  { unfold coversb. rewrite (proj2 (Nat.eqb_neq _ _) (H c (or_introl eq_refl))). reflexivity. }
  rewrite E, IH; [reflexivity|]. intros c' In. apply H. right. exact In.
Qed.

Lemma unit_perm_pos : 0 < unit_perm.
Proof. apply pow2_pos. Qed.

(* The leaves of a chunk held whole updated within its bounds. *)
Lemma cvalid_set_leaves_whole : forall mem b a lo hi f cc cc' rest ts,
  mem b = Some a -> cvalid mem (cc :: rest) ts -> cc_block cc = b -> cc_perm cc = whole ->
  cc_lo cc <= lo -> hi <= cc_hi cc ->
  cc_block cc' = b -> cc_lo cc' = cc_lo cc -> cc_hi cc' = cc_hi cc -> cc_perm cc' = whole ->
  (forall i, cc_lo cc <= i < cc_hi cc -> leaf_ok cc' (al_leaf (set_leaves a lo hi f) i)) ->
  cvalid (set_block mem b (set_leaves a lo hi f)) (cc' :: rest) ts.
Proof.
  intros mem b a lo hi f cc cc' rest ts Hb V B W Lo Hi B' Lo' Hi' W' Leaves.
  pose proof V as (C & L & T & N).
  pose proof (Forall_inv C) as Cc. pose proof (Forall_inv_tail C) as Cr.
  destruct Cc as (a0 & Ha0 & L0 & L1 & L2 & Live & P & Lv).
  rewrite B, Hb in Ha0. injection Ha0 as <-.
  split; [|split; [|split]].
  - constructor.
    + exists (set_leaves a lo hi f). rewrite B', set_block_same, Lo', Hi', W'.
      refine (conj eq_refl (conj L0 (conj L1 (conj L2 (conj Live (conj perm_ok_whole _)))))).
      intros i Hi0. exact (Leaves i Hi0).
    + rewrite Forall_forall in *. intros c In. apply chunk_ok_set_leaves; [exact Hb|exact (Cr c In)|].
      intros i Bc Hc Hr. exfalso.
      apply (whole_excludes mem cc rest ts c b i V W B); [lia|exact In|exact Bc|exact Hc].
  - intros b' i. specialize (L b' i). cbn [load] in *.
    assert (E : coversb cc' b' i = coversb cc b' i) by (unfold coversb; rewrite B', Lo', Hi', B; reflexivity).
    rewrite E, W', <- W. exact L.
  - rewrite Forall_forall in *. intros t In. apply token_ok_set_leaves; [exact Hb|exact (T t In)].
  - exact N.
Qed.

(* A block held whole, with its authority, released: what is left is valid
   in the memory where the block is no longer live. *)
Lemma cvalid_kill : forall mem b a cc rest t ts,
  mem b = Some a -> cvalid mem (cc :: rest) (t :: ts) -> cc_block cc = b -> cc_perm cc = whole ->
  cc_lo cc = 0 -> cc_hi cc = al_size a -> ct_block t = b ->
  cvalid (set_block mem b (kill a)) rest ts.
Proof.
  intros mem b a cc rest t ts Hb V B W Lo Hi Bt.
  pose proof V as (C & L & T & N).
  pose proof (Forall_inv_tail C) as Cr.
  split; [|split; [|split]].
  - rewrite Forall_forall in *. intros c In. apply chunk_ok_kill; [exact Hb|exact (Cr c In)|].
    intros Bc. destruct (Z_lt_le_dec (cc_lo c) (cc_hi c)) as [Lt|Ge]; [|exact Ge]. exfalso.
    destruct (Cr c In) as (a' & Ha' & L0 & L1 & L2 & _). rewrite Bc, Hb in Ha'. injection Ha' as <-.
    apply (whole_excludes mem cc rest (t :: ts) c b (cc_lo c) V W B); [lia|exact In|exact Bc|lia].
  - intros b' i. specialize (L b' i). cbn [load] in L. rewrite W, pvalue_whole in L.
    pose proof unit_perm_pos. destruct (coversb cc b' i); lia.
  - rewrite Forall_forall in *. cbn [map] in N. apply NoDup_cons_iff in N as [Nin _].
    intros t' In'. apply token_ok_kill; [|apply T; right; exact In'].
    intros E. apply Nin. rewrite Bt, <- E. apply in_map. exact In'.
  - cbn [map] in N. apply NoDup_cons_iff in N as [_ Nd]. exact Nd.
Qed.

(* A fresh block with one chunk held whole and its authority. *)
Lemma cvalid_fresh : forall mem b a cs ts cc t,
  mem b = None -> cvalid mem cs ts -> cc_block cc = b -> cc_perm cc = whole ->
  chunk_ok (set_block mem b a) cc -> ct_block t = b -> token_ok (set_block mem b a) t ->
  cvalid (set_block mem b a) (cc :: cs) (t :: ts).
Proof.
  intros mem b a cs ts cc t Hb (C & L & T & N) B W Cc Bt Tt.
  assert (Other : forall c, In c cs -> cc_block c <> b).
  { intros c In E. rewrite Forall_forall in C. destruct (C c In) as (a' & Ha' & _).
    rewrite E, Hb in Ha'. discriminate. }
  assert (OtherT : forall t', In t' ts -> ct_block t' <> b).
  { intros t' In E. rewrite Forall_forall in T. destruct (T t' In) as (a' & Ha' & _).
    rewrite E, Hb in Ha'. discriminate. }
  split; [|split; [|split]].
  - constructor; [exact Cc|]. rewrite Forall_forall in *. intros c In.
    apply chunk_ok_fresh; [exact Hb|exact (C c In)].
  - intros b' i. cbn [load]. destruct (Nat.eq_dec b' b) as [->|Ne].
    + rewrite (load_none cs b i Other), W, pvalue_whole. pose proof unit_perm_pos.
      destruct (coversb cc b i); lia.
    + assert (E : coversb cc b' i = false).
      { unfold coversb. rewrite B, (proj2 (Nat.eqb_neq _ _) (fun H => Ne (eq_sym H))). reflexivity. }
      rewrite E. specialize (L b' i). lia.
  - constructor; [exact Tt|]. rewrite Forall_forall in *. intros t' In.
    apply token_ok_fresh; [exact Hb|exact (T t' In)].
  - cbn [map]. constructor; [|exact N]. rewrite Bt. intros In.
    apply in_map_iff in In as (t' & E & In). exact (OtherT t' In E).
Qed.

(* ------------------------------------------------------------------------ *)
(* Machines.                                                                 *)

Lemma machine_ok_update : forall M b a a',
  machine_ok M -> mc_mem M b = Some a -> machine_ok (update_mem M b a').
Proof.
  intros M b a a' Ok Hb b' Le. unfold update_mem, with_mem. cbn [mc_mem mc_next] in *.
  rewrite set_block_other; [exact (Ok b' Le)|]. intros ->. rewrite (Ok b Le) in Hb. discriminate.
Qed.

Lemma machine_ok_set_ptr : forall M p v, machine_ok M -> machine_ok (set_ptr M p v).
Proof. intros M p v Ok. exact Ok. Qed.

Lemma machine_ok_fresh : forall M a,
  machine_ok M -> machine_ok (with_mem M (set_block (mc_mem M) (mc_next M) a) (S (mc_next M))).
Proof.
  intros M a Ok b' Le. unfold with_mem in *. cbn [mc_mem mc_next] in *.
  rewrite set_block_other by lia. apply Ok. lia.
Qed.

Lemma machine_ok_some : forall M b a, machine_ok M -> mc_mem M b = Some a -> (b < mc_next M)%nat.
Proof.
  intros M b a Ok H. destruct (Nat.lt_ge_cases b (mc_next M)) as [Lt|Ge]; [exact Lt|].
  rewrite (Ok b Ge) in H. discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* Which chunk and authority a rule takes, and the rest.                     *)

Lemma eff_replace : forall {Abs} (I : interp Abs) iota rho M R k c,
  Permutation (eff_chunks I iota rho M (replace_taken R k c))
              (ichunk I iota rho c :: eff_chunks I iota rho M (drop_chunk R k)).
Proof.
  intros Abs I iota rho M R k c. unfold eff_chunks, replace_taken, with_chunks, drop_chunk.
  cbn [rs_chunks rs_guarded]. rewrite <- app_assoc. cbn [app]. rewrite map_app. cbn [map].
  rewrite map_app. apply Permutation_sym, Permutation_middle.
Qed.

Definition drop_release (R : rstate) (j : nat) : rstate := with_releases R (remove_at j (rs_releases R)).

Lemma eff_take_token : forall iota M R j t, nth_error (rs_releases R) j = Some t ->
  Permutation (eff_tokens iota M R) (itoken iota t :: eff_tokens iota M (drop_release R j)).
Proof.
  intros iota M R j t H. unfold eff_tokens, drop_release, with_releases. cbn [rs_releases rs_guarded].
  change (itoken iota t :: map (itoken iota) (remove_at j (rs_releases R) ++ open_releases M (rs_guarded R)))
    with (map (itoken iota) ((t :: remove_at j (rs_releases R)) ++ open_releases M (rs_guarded R))).
  apply Permutation_map. apply Permutation_app_tail. apply remove_at_perm. exact H.
Qed.

(* The chunk a rule takes, at the front of the concrete list. *)
Lemma valid_take : forall {Abs} (I : interp Abs) iota rho M R F k c,
  nth_error (rs_chunks R) k = Some c -> valid_in I iota rho M R F ->
  cvalid (mc_mem M) (ichunk I iota rho c :: eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F)
         (eff_tokens iota M R ++ fr_tokens F).
Proof.
  intros Abs I iota rho M R F k c H [V _]. refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) V).
  change (ichunk I iota rho c :: eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F)
    with ((ichunk I iota rho c :: eff_chunks I iota rho M (drop_chunk R k)) ++ fr_chunks F).
  apply Permutation_app_tail. apply eff_take. exact H.
Qed.

Lemma cvalid_head : forall mem c cs ts, cvalid mem (c :: cs) ts -> chunk_ok mem c.
Proof. intros mem c cs ts (C & _). exact (Forall_inv C). Qed.

Lemma nth_error_in : forall (A : Type) (xs : list A) k x, nth_error xs k = Some x -> In x xs.
Proof. intros A xs k x H. eapply nth_error_In. exact H. Qed.

(* ------------------------------------------------------------------------ *)
(* Facts.                                                                    *)

Section Facts.
Context {Abs : Type} (I : interp Abs).

Lemma valid_in_add_prov : forall iota rho M R F f,
  valid_in I iota rho M R F -> prov_holds I iota rho M f -> valid_in I iota rho M (add_prov R f) F.
Proof.
  intros iota rho M R F f [V (FP & FX & FN & FG)] Hf. split; [exact V|].
  split; [|exact (conj FX (conj FN FG))]. cbn [add_prov rs_provs].
  apply Forall_app. split; [exact FP|constructor; [exact Hf|constructor]].
Qed.

Lemma valid_in_add_null : forall iota rho M R F p,
  valid_in I iota rho M R F -> null_holds M p -> valid_in I iota rho M (add_null R p) F.
Proof.
  intros iota rho M R F p [V (FP & FX & FN & FG)] Hp. split; [exact V|].
  split; [exact FP|split; [exact FX|split; [|exact FG]]]. cbn [add_null rs_null].
  apply Forall_app. split; [exact FN|constructor; [exact Hp|constructor]].
Qed.

(* A pointer variable no guarded resource is held under, given a new value
   with a new fact. *)
Lemma valid_in_repoint : forall iota rho M R F p v f,
  unguarded R p -> valid_in I iota rho M R F -> prov_holds I iota rho (set_ptr M p v) f ->
  valid_in I iota rho (set_ptr M p v) (add_prov (overwrite R p) f) F.
Proof.
  intros iota rho M R F p v f U V Hf. apply valid_in_add_prov; [|exact Hf].
  apply valid_in_overwrite; assumption.
Qed.

Lemma set_ptr_same : forall M p v, mc_ptr (set_ptr M p v) p = v.
Proof. intros M p v. unfold set_ptr. cbn [mc_ptr]. now rewrite Nat.eqb_refl. Qed.

Lemma set_ptr_other : forall M p v q, q <> p -> mc_ptr (set_ptr M p v) q = mc_ptr M q.
Proof. intros M p v q H. unfold set_ptr. cbn [mc_ptr]. now rewrite (proj2 (Nat.eqb_neq _ _) H). Qed.

(* A memory change that keeps pointers and block metadata, with the
   concrete resources valid in the new memory. *)
Lemma valid_in_mem : forall iota rho M M' R F,
  (forall p, mc_ptr M' p = mc_ptr M p) -> mem_keeps (mc_mem M) (mc_mem M') ->
  cvalid (mc_mem M') (eff_chunks I iota rho M R ++ fr_chunks F) (eff_tokens iota M R ++ fr_tokens F) ->
  valid_in I iota rho M R F -> valid_in I iota rho M' R F.
Proof.
  intros iota rho M M' R F Hp Hm V [_ Fs]. split.
  - rewrite (eff_chunks_ptr I iota rho M M' R Hp), (eff_tokens_ptr iota M M' R Hp). exact V.
  - exact (facts_hold_mem I iota rho M M' R Hp Hm Fs).
Qed.

(* The facts of a state with a chunk replaced are its facts. *)
Lemma facts_replace : forall iota rho M R k c,
  facts_hold I iota rho M R -> facts_hold I iota rho M (replace_taken R k c).
Proof. intros iota rho M R k c H. exact H. Qed.

Lemma owed_1 : forall rho a, owed_all I rho [a] -> owed_holds Abs I rho a.
Proof. intros rho a H. exact (Forall_inv H). Qed.

Lemma owed_2 : forall rho a b, owed_all I rho [a; b] -> owed_holds Abs I rho a /\ owed_holds Abs I rho b.
Proof. intros rho a b H. split; [exact (Forall_inv H)|exact (Forall_inv (Forall_inv_tail H))]. Qed.

Lemma owed_3 : forall rho a b c, owed_all I rho [a; b; c] ->
  owed_holds Abs I rho a /\ owed_holds Abs I rho b /\ owed_holds Abs I rho c.
Proof.
  intros rho a b c H. split; [exact (Forall_inv H)|].
  split; [exact (Forall_inv (Forall_inv_tail H))|exact (Forall_inv (Forall_inv_tail (Forall_inv_tail H)))].
Qed.

(* The value of an access's end. *)
Lemma value_span : forall rho f n, value Abs I rho (span f n) = value Abs I rho (pv_off f) + Z.of_nat n.
Proof. intros rho f n. unfold span. rewrite value_plus', value_integer'. reflexivity. Qed.

(* The provenance fact of a pointer: its value, read in the state. *)
Lemma prov_of : forall iota rho M R F p f, valid_in I iota rho M R F -> prov_for R p f ->
  mc_ptr M p = PAddr (fst (iota (pv_region f))) (snd (iota (pv_region f)) + pv_gen f)%nat
                     (value Abs I rho (pv_off f)) (value Abs I rho (pv_lo f)) (value Abs I rho (pv_hi f))
                     (pv_stride f) /\
  value Abs I rho (pv_lo f) <= value Abs I rho (pv_off f) <= value Abs I rho (pv_hi f).
Proof.
  intros iota rho M R F p f [_ (FP & _)] [In Pf]. rewrite Forall_forall in FP.
  destruct (FP f In) as [Ptr Bd]. rewrite Pf in Ptr. exact (conj Ptr Bd).
Qed.

Lemma open_chunks_single_open : forall M g, is_open M g = true -> open_chunks M [g] = gd_chunks g.
Proof. intros M g H. unfold open_chunks. cbn [flat_map]. rewrite H. apply app_nil_r. Qed.

Lemma open_chunks_single_closed : forall M g, is_open M g = false -> open_chunks M [g] = [].
Proof. intros M g H. unfold open_chunks. cbn [flat_map]. rewrite H. reflexivity. Qed.

Lemma open_releases_single_open : forall M g, is_open M g = true -> open_releases M [g] = gd_releases g.
Proof. intros M g H. unfold open_releases. cbn [flat_map]. rewrite H. apply app_nil_r. Qed.

Lemma open_releases_single_closed : forall M g, is_open M g = false -> open_releases M [g] = [].
Proof. intros M g H. unfold open_releases. cbn [flat_map]. rewrite H. reflexivity. Qed.

End Facts.
