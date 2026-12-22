(* The contents of a version (docs/SPEC.md MEM-062): a function's table
   names the contents of some versions by logical variables
   (Function::contents, fn_contents). An initialized chunk at a named version
   holds the variable's value at every leaf it covers (contents_ok). A read of
   one leaf gives the leaf's value (ResourceStep.read_value); a write, or an
   initializing lifetime start, of one leaf at a named version stores the
   variable's value, which the lowering assigned it just before
   (stores_named: the lowering's correspondence, TCB-RES-008, an assumption
   on the execution, not a check).

   Proven here, for the rules check_rules.cpp applies with a contents table:
   - read_contents: a read of one leaf at a named version, from a valid state
     with contents_ok, gives the variable's value, so the equality
     check_contents.cpp read_contents adds to the context holds;
   - write_contents, begin_contents: a write of one leaf whose chunk is
     exactly that leaf, an initializing start of one leaf, keep contents_ok
     (every other chunk over that block is disjoint from the whole chunk
     written);
   - assign_contents: an assignment keeps it while no chunk holds a version
     its target names and its saved variable names none
     (check_contents.cpp assigns_contents);
   - assume_contents: a trusted boundary keeps it when it grants no named
     version (check_contents.cpp name_contents);
   - frame_contents: an operation that changes no logical variable a table
     names, no leaf and no chunk keeps it.
   Not proven here (tmp notes, NOT PROVEN): the other rules, the ghost steps,
   the call rule (it needs a summary to keep the leaf values of the caller's
   frame, which ResourceCall.meets does not state), and the composition of
   contents_ok with the prefix theorems of ResourceComposition and
   ResourceProgram. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceUpdate ResourceAccessSound.

Open Scope Z_scope.

(* name_contents: each version named once, by a variable that is no
   parameter of the contract (ghosts included) and names no other, every
   version below the function's. *)
Definition contents_wf (params versions nlogical : nat) (tbl : list (version * lvar)) : Prop :=
  NoDup (map fst tbl) /\ NoDup (map snd tbl) /\
  Forall (fun e => (fst e < versions)%nat /\ (params <= snd e < nlogical)%nat) tbl.

Section Contents.
Context {Abs : Type} (I : interp Abs).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Lemma step_read_value_inv : forall rho M t sv p n v e rho' M',
  step I call_step rho M (ORead t sv p n v) e rho' M' ->
  e = ENormal /\ M' = M /\ exists x, read_value M p n x /\ rho' = rebind rho t sv x.
Proof. intros rho M t sv p n v e rho' M' S. inversion S; subst. eauto. Qed.

Lemma in_remove_at : forall (A : Type) k (xs : list A) x, In x (remove_at k xs) -> In x xs.
Proof.
  intros A k. induction k as [|k IH]; intros [|y xs] x H; cbn in H; try contradiction.
  - right. exact H.
  - destruct H as [<-|H]; [left; reflexivity|right; exact (IH xs x H)].
Qed.

Lemma nth_rebind_other : forall (rho : list (val Abs)) t s x c, c <> t -> c <> s ->
  nth c (rebind rho t s x) dflt = nth c rho dflt.
Proof.
  intros rho t s x c Ht Hs. unfold rebind. rewrite !nth_update.
  rewrite (proj2 (Nat.eqb_neq c t) Ht), (proj2 (Nat.eqb_neq c s) Hs). reflexivity.
Qed.

Lemma nth_rebind_target : forall (rho : list (val Abs)) t s x, nth t (rebind rho t s x) dflt = x.
Proof. intros rho t s x. unfold rebind. rewrite nth_update, Nat.eqb_refl. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Read: the equality MEM-062 adds.                                          *)

Theorem read_contents : forall tbl R t sv p n v k f c x0 T iota rho M F rho' M',
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R k f true c -> ch_state c = Initialized -> ch_version c = v ->
  n = 1%nat -> contents_of tbl v = Some x0 -> x0 <> t -> x0 <> sv ->
  owed_all I rho (owe_access c f n) ->
  step I call_step rho M (ORead t sv p n v) ENormal rho' M' ->
  holds Abs I rho' (PEq T (Var t) (Var x0)).
Proof.
  intros tbl R t sv p n v k f c x0 T iota rho M F rho' M' V Cn Hf Ht St Ver N Nm Xt Xs OW S. subst n.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 _]]. apply owe_at_most_value in O1, O2.
  rewrite value_span in O2.
  apply step_read_value_inv in S as (_ & -> & x & Rd & ->).
  destruct (access_view I iota rho M R F p f k c true V Hf Ht) as (Ptr & _ & a & Ha & _).
  pose proof Ht as (Hk & Reg & _).
  assert (Hin : In c (rs_chunks R ++ open_chunks M (rs_guarded R)))
    by (apply in_or_app; left; exact (nth_error_In _ _ Hk)).
  rewrite <- Ver in Nm.
  assert (O2' : value Abs I rho (pv_off f) < value Abs I rho (fp_hi (ch_fp c))) by (cbn in O2; lia).
  destruct (Cn c x0 Hin St Nm (value Abs I rho (pv_off f)) (conj O1 O2')) as (a' & Ha' & Val).
  rewrite Reg, Ha in Ha'. injection Ha' as <-.
  rewrite (Rd eq_refl _ _ _ _ _ _ a Ptr Ha) in *.
  cbn [holds eval]. rewrite nth_rebind_target, (nth_rebind_other rho t sv _ x0 Xt Xs). exact Val.
Qed.

(* ------------------------------------------------------------------------ *)
(* Disjointness: a whole chunk covers its leaves alone.                      *)

Lemma whole_alone : forall iota rho M R F k c ch i,
  valid_in I iota rho M R F -> nth_error (rs_chunks R) k = Some c -> ch_perm c = whole ->
  In ch (remove_at k (rs_chunks R) ++ open_chunks M (rs_guarded R)) ->
  fst (iota (fp_region (ch_fp ch))) = fst (iota (fp_region (ch_fp c))) ->
  value Abs I rho (fp_lo (ch_fp c)) <= i < value Abs I rho (fp_hi (ch_fp c)) ->
  value Abs I rho (fp_lo (ch_fp ch)) <= i < value Abs I rho (fp_hi (ch_fp ch)) -> False.
Proof.
  intros iota rho M R F k c ch i V Hk W Hin Bk Ic Ich.
  destruct (valid_take I iota rho M R F k c Hk V) as (C & L & _).
  assert (Out : coversb (ichunk I iota rho ch) (fst (iota (fp_region (ch_fp c)))) i = false).
  { apply (whole_exclusive (ichunk I iota rho c) (eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F));
      [exact (chunks_perms_ok _ _ (Forall_inv_tail C))|apply L|exact W| |].
    - apply coversb_true. split; [reflexivity|exact Ic].
    - apply in_or_app. left. unfold eff_chunks. apply in_map. exact Hin. }
  assert (In' : coversb (ichunk I iota rho ch) (fst (iota (fp_region (ch_fp c)))) i = true)
    by (apply coversb_true; split; [exact Bk|exact Ich]).
  congruence.
Qed.

(* The leaves [lo, hi) of block b rewritten: every chunk other than the
   whole chunk over them keeps its contents. *)
Lemma contents_rest : forall tbl iota rho M R F k c lo hi vals st x0 ch i,
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  nth_error (rs_chunks R) k = Some c -> ch_perm c = whole ->
  value Abs I rho (fp_lo (ch_fp c)) <= lo -> hi <= value Abs I rho (fp_hi (ch_fp c)) ->
  In ch (remove_at k (rs_chunks R) ++ open_chunks M (rs_guarded R)) ->
  ch_state ch = Initialized -> contents_of tbl (ch_version ch) = Some x0 ->
  value Abs I rho (fp_lo (ch_fp ch)) <= i < value Abs I rho (fp_hi (ch_fp ch)) ->
  forall a, mc_mem M (fst (iota (fp_region (ch_fp c)))) = Some a ->
  exists a1, set_block (mc_mem M) (fst (iota (fp_region (ch_fp c)))) (write_leaves a lo hi st vals)
               (fst (iota (fp_region (ch_fp ch)))) = Some a1 /\
    VZ (lf_value (al_leaf a1 i)) = nth x0 rho dflt.
Proof.
  intros tbl iota rho M R F k c lo hi vals st x0 ch i V Cn Hk W Lo Hi Hin St Nm Ich a Ha.
  assert (Hin0 : In ch (rs_chunks R ++ open_chunks M (rs_guarded R))).
  { apply in_app_or in Hin as [H|H]; apply in_or_app; [left; exact (in_remove_at _ _ _ _ H)|right; exact H]. }
  destruct (Cn ch x0 Hin0 St Nm i Ich) as (a0 & Ha0 & Val).
  destruct (Nat.eq_dec (fst (iota (fp_region (ch_fp ch)))) (fst (iota (fp_region (ch_fp c))))) as [Eb|Nb].
  - rewrite Eb, set_block_same. eexists. split; [reflexivity|].
    rewrite Eb, Ha in Ha0. injection Ha0 as <-.
    unfold write_leaves, set_leaves. cbn [al_leaf]. destruct (in_range lo hi i) eqn:R0; [|exact Val].
    apply in_range_true in R0. exfalso.
    apply (whole_alone iota rho M R F k c ch i V Hk W Hin Eb); [lia|exact Ich].
  - rewrite (set_block_other _ _ _ _ Nb). exists a0. split; [exact Ha0|exact Val].
Qed.

Lemma open_chunks_ptrs : forall M M' gs, Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) gs ->
  open_chunks M' gs = open_chunks M gs.
Proof.
  intros M M' gs H. induction H as [|g gs Hg _ IH]; cbn [open_chunks flat_map]; [reflexivity|].
  unfold open_chunks in IH. rewrite IH. unfold is_open. rewrite Hg. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Write and Begin at a named version: one leaf, the whole chunk.            *)

Theorem write_contents : forall tbl R p n v k f c iota rho M F rho' M',
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R k f true c -> ch_perm c = whole ->
  owed_all I rho (owe_access c f n) ->
  (forall x0, contents_of tbl v = Some x0 -> n = 1%nat /\
     owed_all I rho [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)]) ->
  step I call_step rho M (OWrite p n v) ENormal rho' M' -> stores_named tbl rho M (OWrite p n v) M' ->
  contents_ok I tbl iota rho' M' (replace_taken R k (restate c (written c f n) v)).
Proof.
  intros tbl R p n v k f c iota rho M F rho' M' V Cn Hf Ht W OW Named S Sn.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 _]]. apply owe_at_most_value in O1, O2.
  rewrite value_span in O2.
  apply step_write_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
  destruct (access_view I iota rho M R F p f k c true V Hf Ht) as (Ptr & _ & a & Ha & _).
  rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
  rewrite Ha in A0. injection A0 as <-.
  pose proof Ht as (Hk & Reg & _). cbn [stores_named] in Sn.
  rewrite <- Reg in Ha, Ptr, Sn |- *.
  intros ch x0 Hin St Nm i Ich.
  unfold replace_taken, with_chunks in Hin. cbn [rs_chunks rs_guarded] in Hin.
  change (open_chunks (update_mem M _ _) (rs_guarded R)) with (open_chunks M (rs_guarded R)) in Hin.
  rewrite <- app_assoc in Hin. cbn [app] in Hin. apply in_app_or in Hin as [Hin|[<-|Hin]].
  - exact (contents_rest tbl iota rho M R F k c _ _ vals Initialized x0 ch i V Cn Hk W O1 O2
             (in_or_app _ _ _ (or_introl Hin)) St Nm Ich a Ha).
  - cbn [ch_version restate] in Nm. destruct (Named x0 Nm) as [-> O34].
    destruct (owed_2 I rho _ _ O34) as [O3 O4]. apply owe_equal_value in O3, O4. rewrite value_span in O4.
    cbn [ch_fp restate] in Ich |- *. cbn [mc_mem update_mem with_mem]. rewrite set_block_same.
    eexists. split; [reflexivity|].
    replace i with (value Abs I rho (pv_off f)) by lia.
    apply (Sn x0 Nm _ _ _ _ _ _ _ Ptr). cbn [mc_mem update_mem with_mem]. apply set_block_same.
  - exact (contents_rest tbl iota rho M R F k c _ _ vals Initialized x0 ch i V Cn Hk W O1 O2
             (in_or_app _ _ _ (or_intror Hin)) St Nm Ich a Ha).
Qed.

Theorem begin_contents : forall tbl R res p n s est v k f c iota rho M F rho' M',
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R k f false c -> ch_perm c = whole -> unguarded R res ->
  owed_all I rho [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)] ->
  (forall x0, est = Initialized -> contents_of tbl v = Some x0 -> n = 1%nat) ->
  step I call_step rho M (OBegin res p n s est v) ENormal rho' M' ->
  stores_named tbl rho M (OBegin res p n s est v) M' ->
  contents_ok I tbl iota rho' M' (add_prov (overwrite (replace_taken R k (restate c est v)) res)
                                         (begin_prov res f c n s)).
Proof.
  intros tbl R res p n s est v k f c iota rho M F rho' M' V Cn Hf Ht W U OW Named S Sn.
  destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_equal_value in O1, O2. rewrite value_span in O2.
  apply step_begin_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
  destruct (access_view I iota rho M R F p f k c false V Hf Ht) as (Ptr & _ & a & Ha & _).
  rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
  rewrite Ha in A0. injection A0 as <-.
  pose proof Ht as (Hk & Reg & _).
  rewrite <- Reg in Ha, Ptr, Sn |- *.
  intros ch x0 Hin St Nm i Ich.
  cbn [add_prov overwrite replace_taken with_chunks rs_chunks rs_guarded] in Hin.
  rewrite (open_chunks_ptrs M) in Hin.
  2:{ apply Forall_forall. intros g Hg. cbn [set_ptr update_mem with_mem mc_ptr].
      rewrite (proj2 (Nat.eqb_neq (gd_ptr g) res) (U g Hg)). reflexivity. }
  assert (L1 : value Abs I rho (fp_lo (ch_fp c)) <= value Abs I rho (pv_off f)) by lia.
  assert (L2 : value Abs I rho (pv_off f) + Z.of_nat n <= value Abs I rho (fp_hi (ch_fp c))) by lia.
  rewrite <- app_assoc in Hin. cbn [app] in Hin. apply in_app_or in Hin as [Hin|[<-|Hin]].
  - exact (contents_rest tbl iota rho M R F k c _ _ vals est x0 ch i V Cn Hk W L1 L2
             (in_or_app _ _ _ (or_introl Hin)) St Nm Ich a Ha).
  - cbn [ch_version ch_state restate] in Nm, St. subst est. rewrite (Named x0 eq_refl Nm) in O2.
    cbn [ch_fp restate] in Ich |- *. cbn [mc_mem set_ptr update_mem with_mem]. rewrite set_block_same.
    eexists. split; [reflexivity|].
    replace i with (value Abs I rho (pv_off f)) by lia.
    cbn [stores_named] in Sn. apply (Sn x0 Nm _ _ _ _ _ _ _ Ptr). cbn [mc_mem set_ptr update_mem with_mem].
    apply set_block_same.
  - exact (contents_rest tbl iota rho M R F k c _ _ vals est x0 ch i V Cn Hk W L1 L2
             (in_or_app _ _ _ (or_intror Hin)) St Nm Ich a Ha).
Qed.

(* ------------------------------------------------------------------------ *)
(* Assign: the variable is not assigned while a chunk holds its version.     *)

Lemma existsb_false_in : forall (A : Type) (g : A -> bool) l x, existsb g l = false -> In x l -> g x = false.
Proof.
  intros A g l x E Hx. destruct (g x) eqn:G; [|reflexivity].
  assert (T : existsb g l = true) by (apply existsb_exists; exists x; split; assumption). congruence.
Qed.

Lemma chunk_unmentioned : forall R M s ch, state_mentions R s = false ->
  In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> chunk_mentions s ch = false.
Proof.
  intros R M s ch Ms Hin. unfold state_mentions in Ms.
  apply orb_false_iff in Ms as [Ms Hg]. apply orb_false_iff in Ms as [Ms _]. apply orb_false_iff in Ms as [Hc _].
  apply in_app_or in Hin as [Hin|Hin]; [exact (existsb_false_in _ _ _ _ Hc Hin)|].
  unfold open_chunks in Hin. apply in_flat_map in Hin as (g & Hg' & Hin).
  destruct (is_open M g); [|destruct Hin].
  pose proof (existsb_false_in _ _ _ _ Hg Hg') as Gm. unfold guarded_mentions in Gm.
  apply orb_false_iff in Gm as [Gm _]. apply orb_false_iff in Gm as [_ Gc].
  exact (existsb_false_in _ _ _ _ Gc Hin).
Qed.

Theorem assign_contents : forall tbl R t v s iota rho M,
  t <> s -> state_mentions R s = false ->
  (forall ch, In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> contents_of tbl (ch_version ch) <> Some t) ->
  (forall w, contents_of tbl w <> Some s) ->
  contents_ok I tbl iota rho M R ->
  contents_ok I tbl iota (rebind rho t s (eval Abs I rho v)) M (rename_state [(t, s)] R).
Proof.
  intros tbl R t v s iota rho M Ne Ms Held Saved Cn ch' c Hin St Nm i Ich.
  cbn [rename_state rs_chunks rs_guarded] in Hin. rewrite open_chunks_rename, <- map_app in Hin.
  apply in_map_iff in Hin as (ch & <- & Hin).
  cbn [rename_chunk ch_state ch_version ch_fp fp_lo fp_hi fp_region] in St, Nm, Ich |- *.
  pose proof (chunk_unmentioned R M s ch Ms Hin) as Mc. unfold chunk_mentions in Mc.
  apply orb_false_iff in Mc as [Ml Mh].
  rewrite (value_rename I [(t, s)] rho _ (fp_lo (ch_fp ch)) (agree_rebind t s rho _ _ Ne Ml)) in Ich.
  rewrite (value_rename I [(t, s)] rho _ (fp_hi (ch_fp ch)) (agree_rebind t s rho _ _ Ne Mh)) in Ich.
  destruct (Cn ch c Hin St Nm i Ich) as (a & Ha & Val). exists a. split; [exact Ha|].
  rewrite nth_rebind_other; [exact Val| |].
  - intros ->. exact (Held ch Hin Nm).
  - intros ->. exact (Saved _ Nm).
Qed.

(* ------------------------------------------------------------------------ *)
(* What changes no named variable, no leaf and no chunk.                     *)

Theorem frame_contents : forall tbl R R' iota rho M M',
  rs_chunks R' = rs_chunks R -> open_chunks M' (rs_guarded R') = open_chunks M (rs_guarded R) ->
  mc_mem M' = mc_mem M -> contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M' R'.
Proof.
  intros tbl R R' iota rho M M' Ec Eo Em Cn ch c Hin St Nm i Ich.
  rewrite Ec, Eo in Hin. rewrite Em. exact (Cn ch c Hin St Nm i Ich).
Qed.

Lemma open_chunks_app : forall M gs hs, open_chunks M (gs ++ hs) = open_chunks M gs ++ open_chunks M hs.
Proof. intros. unfold open_chunks. apply flat_map_app. Qed.

(* A trusted boundary that grants no named version. *)
Theorem assume_contents : forall tbl R granted iota rho M,
  (forall ch, In ch (rs_chunks granted ++ open_chunks M (rs_guarded granted)) -> contents_of tbl (ch_version ch) = None) ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M (rs_union R granted).
Proof.
  intros tbl R granted iota rho M Gr Cn ch c Hin St Nm i Ich.
  cbn [rs_union rs_chunks rs_guarded] in Hin. rewrite open_chunks_app in Hin.
  apply in_app_or in Hin as [Hin|Hin]; apply in_app_or in Hin as [Hin|Hin].
  - exact (Cn ch c (in_or_app _ _ _ (or_introl Hin)) St Nm i Ich).
  - rewrite (Gr ch (in_or_app _ _ _ (or_introl Hin))) in Nm. discriminate.
  - exact (Cn ch c (in_or_app _ _ _ (or_intror Hin)) St Nm i Ich).
  - rewrite (Gr ch (in_or_app _ _ _ (or_intror Hin))) in Nm. discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* Transfer: every initialized named chunk after an operation was held       *)
(* before, over a region interpreted as before, and every leaf value kept.   *)

Lemma contents_sub : forall tbl iota iota' rho M M' R R',
  contents_ok I tbl iota rho M R ->
  (forall ch, In ch (rs_chunks R' ++ open_chunks M' (rs_guarded R')) -> ch_state ch = Initialized ->
     contents_of tbl (ch_version ch) <> None ->
     In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) /\ iota' (fp_region (ch_fp ch)) = iota (fp_region (ch_fp ch))) ->
  values_kept (mc_mem M) (mc_mem M') ->
  contents_ok I tbl iota' rho M' R'.
Proof.
  intros tbl iota iota' rho M M' R R' Cn Sub K ch c Hin St Nm i Ich.
  assert (Nn : contents_of tbl (ch_version ch) <> None) by congruence.
  destruct (Sub ch Hin St Nn) as [Hin0 Ei].
  destruct (Cn ch c Hin0 St Nm i Ich) as (a & Ha & Va).
  destruct (K _ a Ha) as (a' & Ha' & Va').
  exists a'. rewrite Ei. split; [exact Ha'|]. rewrite Va'. exact Va.
Qed.

Lemma contents_ext : forall tbl iota iota' rho M R, (forall r, iota' r = iota r) ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota' rho M R.
Proof.
  intros tbl iota iota' rho M R E Cn. apply (contents_sub tbl iota iota' rho M M R R Cn); [|apply values_kept_refl].
  intros ch Hin _ _. split; [exact Hin|apply E].
Qed.

(* The workhorse of the ghost steps: the machine, valuation and regions
   unchanged, each leaf of an initialized named chunk after is a leaf of an
   initialized chunk before whose variable has the same value. *)
Lemma contents_same : forall tbl iota rho M R R',
  contents_ok I tbl iota rho M R ->
  (forall ch x, In ch (rs_chunks R' ++ open_chunks M (rs_guarded R')) -> ch_state ch = Initialized ->
     contents_of tbl (ch_version ch) = Some x ->
     forall i, value Abs I rho (fp_lo (ch_fp ch)) <= i < value Abs I rho (fp_hi (ch_fp ch)) ->
     exists ch0 x0, In ch0 (rs_chunks R ++ open_chunks M (rs_guarded R)) /\ ch_state ch0 = Initialized /\
       contents_of tbl (ch_version ch0) = Some x0 /\ nth x0 rho dflt = nth x rho dflt /\
       fp_region (ch_fp ch0) = fp_region (ch_fp ch) /\
       value Abs I rho (fp_lo (ch_fp ch0)) <= i < value Abs I rho (fp_hi (ch_fp ch0))) ->
  contents_ok I tbl iota rho M R'.
Proof.
  intros tbl iota rho M R R' Cn Tr ch c Hin St Nm i Ich.
  destruct (Tr ch c Hin St Nm i Ich) as (ch0 & x0 & Hin0 & St0 & Nm0 & Ex & Rg & I0).
  destruct (Cn ch0 x0 Hin0 St0 Nm0 i I0) as (a & Ha & Va). rewrite Rg in Ha.
  exists a. split; [exact Ha|]. rewrite Va. exact Ex.
Qed.

Lemma open_in_held : forall M R ch, In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> In ch (held_chunks R).
Proof.
  intros M R ch H. unfold held_chunks. apply in_app_or in H as [H|H]; apply in_or_app; [left; exact H|right].
  apply in_open_chunks in H as (g & Hg & _ & Hc). apply in_flat_map. exists g. split; assumption.
Qed.

Lemma open_chunks_filter : forall M (h : guarded -> bool) gs ch, In ch (open_chunks M (filter h gs)) -> In ch (open_chunks M gs).
Proof.
  intros M h gs ch H. apply in_open_chunks in H as (g & Hg & Op & Hc). apply filter_In in Hg as [Hg _].
  unfold open_chunks. apply in_flat_map. exists g. split; [exact Hg|]. rewrite Op. exact Hc.
Qed.

Lemma unguarded_set_ptr : forall R M p v, unguarded R p ->
  Forall (fun g => mc_ptr (set_ptr M p v) (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded R).
Proof.
  intros R M p v U. apply Forall_forall. intros g Hg. cbn [set_ptr mc_ptr].
  rewrite (proj2 (Nat.eqb_neq (gd_ptr g) p) (U g Hg)). reflexivity.
Qed.

(* An operation that changes pointers no guarded resource is of, and no
   chunk, leaf or logical variable. *)
Lemma contents_ptr : forall tbl iota rho M M' R R', contents_ok I tbl iota rho M R ->
  rs_chunks R' = rs_chunks R -> rs_guarded R' = rs_guarded R ->
  Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded R) -> mc_mem M' = mc_mem M ->
  contents_ok I tbl iota rho M' R'.
Proof.
  intros tbl iota rho M M' R R' Cn Ec Eg P Em. apply (frame_contents tbl R R' iota rho M M' Ec); [|exact Em|exact Cn].
  rewrite Eg. apply open_chunks_ptrs. exact P.
Qed.

Lemma write_leaves_out : forall a lo hi st vals i, ~ (lo <= i < hi) ->
  lf_value (al_leaf (write_leaves a lo hi st vals) i) = lf_value (al_leaf a i).
Proof.
  intros a lo hi st vals i H. unfold write_leaves, set_leaves. cbn [al_leaf].
  destruct (in_range lo hi i) eqn:E; [apply in_range_true in E; contradiction|reflexivity].
Qed.

Lemma values_kept_end : forall mem b a lo hi, mem b = Some a -> values_kept mem (set_block mem b (end_leaves a lo hi)).
Proof.
  intros mem b a lo hi Hb b' a' H. destruct (Nat.eq_dec b' b) as [->|E].
  - rewrite Hb in H. injection H as <-. exists (end_leaves a lo hi). rewrite set_block_same. split; [reflexivity|].
    intros i. unfold end_leaves, set_leaves. cbn [al_leaf]. destruct (in_range lo hi i); reflexivity.
  - exists a'. rewrite set_block_other by exact E. split; [exact H|intros; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* The frame's leaf values: a store inside a chunk held whole touches no     *)
(* chunk of the frame.                                                       *)

Lemma whole_frame : forall iota rho M R F k c b a lo hi a',
  valid_in I iota rho M R F -> nth_error (rs_chunks R) k = Some c -> ch_perm c = whole ->
  fst (iota (fp_region (ch_fp c))) = b -> mc_mem M b = Some a ->
  value Abs I rho (fp_lo (ch_fp c)) <= lo -> hi <= value Abs I rho (fp_hi (ch_fp c)) ->
  (forall i, ~ (lo <= i < hi) -> lf_value (al_leaf a' i) = lf_value (al_leaf a i)) ->
  frame_keeps F (mc_mem M) (set_block (mc_mem M) b a').
Proof.
  intros iota rho M R F k c b a lo hi a' V Hk W Eb Ha Lo Hi Out cc Hcc St i Ii a0 H0.
  destruct (Nat.eq_dec (cc_block cc) b) as [Ecc|Nb].
  - rewrite Ecc in H0 |- *. rewrite Ha in H0. injection H0 as <-. rewrite set_block_same. exists a'.
    split; [reflexivity|]. apply Out. intros Ir.
    destruct (valid_take I iota rho M R F k c Hk V) as (C & L & _).
    assert (Out' : coversb cc b i = false).
    { apply (whole_exclusive (ichunk I iota rho c) (eff_chunks I iota rho M (drop_chunk R k) ++ fr_chunks F));
        [exact (chunks_perms_ok _ _ (Forall_inv_tail C))|apply L|exact W| |].
      - apply coversb_true. unfold ichunk. cbn [cc_block cc_lo cc_hi]. split; [exact Eb|lia].
      - apply in_or_app. right. exact Hcc. }
    assert (In' : coversb cc b i = true) by (apply coversb_true; split; [exact Ecc|exact Ii]).
    congruence.
  - rewrite (set_block_other _ _ _ _ Nb). exists a0. split; [exact H0|reflexivity].
Qed.

Theorem write_frame : forall R p n v k f c iota rho M F rho' M',
  valid_in I iota rho M R F -> prov_for R p f -> through R k f true c -> ch_perm c = whole ->
  owed_all I rho (owe_access c f n) ->
  step I call_step rho M (OWrite p n v) ENormal rho' M' -> frame_keeps F (mc_mem M) (mc_mem M').
Proof.
  intros R p n v k f c iota rho M F rho' M' V Hf Ht W OW S.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 _]]. apply owe_at_most_value in O1, O2.
  rewrite value_span in O2.
  apply step_write_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
  destruct (access_view I iota rho M R F p f k c true V Hf Ht) as (Ptr & _ & a & Ha & _).
  rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
  rewrite Ha in A0. injection A0 as <-.
  pose proof Ht as (Hk & Reg & _).
  cbn [mc_mem update_mem with_mem].
  apply (whole_frame iota rho M R F k c _ a (value Abs I rho (pv_off f)) (value Abs I rho (pv_off f) + Z.of_nat n)
           _ V Hk W); [rewrite Reg; reflexivity|exact Ha|exact O1|exact O2|].
  intros i Hi. apply write_leaves_out. exact Hi.
Qed.

Theorem begin_frame : forall R res p n s est v k f c iota rho M F rho' M',
  valid_in I iota rho M R F -> prov_for R p f -> through R k f false c -> ch_perm c = whole ->
  owed_all I rho [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)] ->
  step I call_step rho M (OBegin res p n s est v) ENormal rho' M' -> frame_keeps F (mc_mem M) (mc_mem M').
Proof.
  intros R res p n s est v k f c iota rho M F rho' M' V Hf Ht W OW S.
  destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_equal_value in O1, O2. rewrite value_span in O2.
  apply step_begin_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & vals & P0 & A0 & ->).
  destruct (access_view I iota rho M R F p f k c false V Hf Ht) as (Ptr & _ & a & Ha & _).
  rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
  rewrite Ha in A0. injection A0 as <-.
  pose proof Ht as (Hk & Reg & _).
  cbn [mc_mem set_ptr update_mem with_mem].
  apply (whole_frame iota rho M R F k c _ a (value Abs I rho (pv_off f)) (value Abs I rho (pv_off f) + Z.of_nat n)
           _ V Hk W); [rewrite Reg; reflexivity|exact Ha|lia|lia|].
  intros i Hi. apply write_leaves_out. exact Hi.
Qed.

(* ------------------------------------------------------------------------ *)
(* Read: the result and the saved value name nothing.                         *)

Theorem read_contents_at : forall tbl R t sv p n v k f c x0 T iota rho M F rho' M',
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R k f true c -> ch_state c = Initialized ->
  n = 1%nat -> contents_of tbl (ch_version c) = Some x0 -> x0 <> t -> x0 <> sv ->
  owed_all I rho (owe_access c f n) ->
  step I call_step rho M (ORead t sv p n v) ENormal rho' M' ->
  holds Abs I rho' (PEq T (Var t) (Var x0)).
Proof.
  intros tbl R t sv p n v k f c x0 T iota rho M F rho' M' V Cn Hf Ht St N Nm Xt Xs OW S.
  exact (read_contents tbl R t sv p n (ch_version c) k f c x0 T iota rho M F rho' M' V Cn Hf Ht St eq_refl N Nm
           Xt Xs OW ltac:(inversion S; subst; apply StepRead; assumption)).
Qed.

Theorem assign_contents_any : forall tbl R t s x iota rho M,
  t <> s -> state_mentions R s = false ->
  (forall ch, In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> contents_of tbl (ch_version ch) <> Some t) ->
  (forall w, contents_of tbl w <> Some s) ->
  contents_ok I tbl iota rho M R ->
  contents_ok I tbl iota (rebind rho t s x) M (rename_state [(t, s)] R).
Proof.
  intros tbl R t s x iota rho M Ne Ms Held Saved Cn ch' c Hin St Nm i Ich.
  cbn [rename_state rs_chunks rs_guarded] in Hin. rewrite open_chunks_rename, <- map_app in Hin.
  apply in_map_iff in Hin as (ch & <- & Hin).
  cbn [rename_chunk ch_state ch_version ch_fp fp_lo fp_hi fp_region] in St, Nm, Ich |- *.
  pose proof (chunk_unmentioned R M s ch Ms Hin) as Mc. unfold chunk_mentions in Mc.
  apply orb_false_iff in Mc as [Ml Mh].
  rewrite (value_rename I [(t, s)] rho _ (fp_lo (ch_fp ch)) (agree_rebind t s rho _ _ Ne Ml)) in Ich.
  rewrite (value_rename I [(t, s)] rho _ (fp_hi (ch_fp ch)) (agree_rebind t s rho _ _ Ne Mh)) in Ich.
  destruct (Cn ch c Hin St Nm i Ich) as (a & Ha & Val). exists a. split; [exact Ha|].
  rewrite nth_rebind_other; [exact Val| |].
  - intros ->. exact (Held ch Hin Nm).
  - intros ->. exact (Saved _ Nm).
Qed.

Theorem read_step_contents : forall tbl R t sv p n v k f c ot iota rho M F e rho' M',
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R k f true c -> ch_state c = Initialized ->
  t <> sv -> state_mentions R sv = false -> unnamed tbl t -> unnamed tbl sv ->
  owed_all I rho (owe_access c f n) ->
  step I call_step rho M (ORead t sv p n v) e rho' M' ->
  sat I rho' (read_fact tbl ot t (ch_version c) n) /\ contents_ok I tbl iota rho' M' (rename_state [(t, sv)] R).
Proof.
  intros tbl R t sv p n v k f c ot iota rho M F e rho' M' V Cn Hf Ht St Ne Ms Ut Us OW S.
  pose proof (step_read_value_inv rho M t sv p n v e rho' M' S) as (Ee & EM & x & _ & Er). subst e.
  split.
  - unfold read_fact. destruct (contents_of tbl (ch_version c)) as [x0|] eqn:Nm; [|constructor].
    destruct ot as [T|]; [|constructor]. destruct (Nat.eqb_spec n 1) as [N|_]; [|constructor].
    constructor; [|constructor].
    apply (read_contents_at tbl R t sv p n v k f c x0 T iota rho M F rho' M' V Cn Hf Ht St N Nm); [| |exact OW|exact S].
    + intros E. subst x0. exact (Ut _ Nm).
    + intros E. subst x0. exact (Us _ Nm).
  - subst M' rho'. apply (assign_contents_any tbl R t sv x iota rho M Ne Ms); [|exact Us|exact Cn].
    intros ch _ E. exact (Ut _ E).
Qed.

(* ------------------------------------------------------------------------ *)
(* The other operations.                                                     *)

Theorem testnull_contents : forall tbl R p iota rho M e rho' M' G s,
  step I call_step rho M (OTestNull p) e rho' M' -> contents_ok I tbl iota rho M R ->
  out_for [(ENotNull, nstate G (open_guarded R p)); (ENull, nstate G (close_guarded R p))] e = Some s ->
  contents_ok I tbl iota rho' M' (ns_resources s).
Proof.
  intros tbl R p iota rho M e rho' M' G s S Cn Hs.
  inversion S; subst; cbn [out_for edge_kind_eqb] in Hs; injection Hs as <-; cbn [ns_resources nstate].
  - apply (contents_sub tbl iota iota _ _ _ R _ Cn); [|apply values_kept_refl].
    intros ch Hin _ _. split; [|reflexivity]. unfold open_guarded in Hin. cbn [rs_chunks rs_guarded] in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [apply in_app_or in Hin as [Hin|Hin]|].
    + apply in_or_app. left. exact Hin.
    + apply in_or_app. right. apply in_flat_map in Hin as (g & Hg & Hc). apply filter_In in Hg as [Hg Og].
      unfold open_chunks. apply in_flat_map. exists g. split; [exact Hg|].
      unfold of_ptr in Og. apply Nat.eqb_eq in Og. unfold is_open. rewrite Og.
      match goal with Hn : is_null _ = false |- _ => rewrite Hn end. exact Hc.
    + apply in_or_app. right. exact (open_chunks_filter _ _ _ _ Hin).
  - apply (contents_sub tbl iota iota _ _ _ R _ Cn); [|apply values_kept_refl].
    intros ch Hin _ _. split; [|reflexivity]. unfold close_guarded in Hin. cbn [rs_chunks rs_guarded] in Hin.
    apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin|right].
    exact (open_chunks_filter _ _ _ _ Hin).
Qed.

Theorem acquire_contents : forall tbl R res r st f d n s mn iota iota' rho M e rho' M' G sn,
  machine_ok M -> region_free R r -> unguarded R res -> (forall r', r' <> r -> iota' r' = iota r') ->
  step I call_step rho M (OAcquire res r st f d n s mn) e rho' M' -> contents_ok I tbl iota rho M R ->
  out_for [(ENormal, nstate G (acquired R res r st f d n s mn)); (EExceptional, nstate G R)] e = Some sn ->
  values_kept (mc_mem M) (mc_mem M') /\ contents_ok I tbl iota' rho' M' (ns_resources sn).
Proof.
  intros tbl R res r st f d n s mn iota iota' rho M e rho' M' G sn Ok Rf U Ki S Cn Hs.
  destruct Rf as (Rc & _ & Rg & _).
  assert (Reg : forall ch, In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> fp_region (ch_fp ch) <> r).
  { intros ch Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Rc ch Hin)|].
    apply in_open_chunks in Hin as (g & Hg & _ & Hc). exact (proj1 (proj2 (Rg g Hg)) ch Hc). }
  assert (Gen : forall M1, values_kept (mc_mem M) (mc_mem M1) ->
            (forall ch, In ch (rs_chunks (acquired R res r st f d n s mn) ++
                               open_chunks M1 (rs_guarded (acquired R res r st f d n s mn))) ->
                        ch_state ch = Initialized -> In ch (rs_chunks R ++ open_chunks M (rs_guarded R))) ->
            values_kept (mc_mem M) (mc_mem M1) /\ contents_ok I tbl iota' rho M1 (acquired R res r st f d n s mn)).
  { intros M1 K Sub. split; [exact K|]. apply (contents_sub tbl iota iota' rho M M1 R _ Cn); [|exact K].
    intros ch Hin St _. pose proof (Sub ch Hin St) as H0. split; [exact H0|]. apply Ki. exact (Reg ch H0). }
  assert (Ga : forall M1, Forall (fun g => mc_ptr M1 (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded R) ->
            forall ch, In ch (rs_chunks (acquired R res r st f d n s mn) ++
                              open_chunks M1 (rs_guarded (acquired R res r st f d n s mn))) ->
                       ch_state ch = Initialized -> In ch (rs_chunks R ++ open_chunks M (rs_guarded R))).
  { intros M1 P ch Hin St. unfold acquired, overwrite in Hin. destruct mn; cbn [rs_chunks rs_guarded] in Hin.
    - rewrite open_chunks_app, (open_chunks_ptrs M M1 _ P) in Hin.
      apply in_app_or in Hin as [Hin|Hin]; [apply in_or_app; left; exact Hin|].
      apply in_app_or in Hin as [Hin|Hin]; [apply in_or_app; right; exact Hin|].
      apply in_open_chunks in Hin as (g & [<-|[]] & _ & [<-|[]]). cbn [acq_chunk ch_state] in St. discriminate St.
    - rewrite (open_chunks_ptrs M M1 _ P) in Hin.
      apply in_app_or in Hin as [Hin|Hin]; [apply in_app_or in Hin as [Hin|[<-|[]]]|].
      + apply in_or_app. left. exact Hin.
      + cbn [acq_chunk ch_state] in St. discriminate St.
      + apply in_or_app. right. exact Hin. }
  inversion S; subst; cbn [out_for edge_kind_eqb] in Hs; injection Hs as <-; cbn [ns_resources nstate].
  - apply Gen; [cbn [set_ptr with_mem mc_mem]; apply values_kept_fresh; apply Ok; lia|].
    apply Ga. apply Forall_forall. intros g Hg. cbn [set_ptr with_mem mc_ptr].
    rewrite (proj2 (Nat.eqb_neq (gd_ptr g) res) (U g Hg)). reflexivity.
  - apply Gen; [apply values_kept_refl|]. apply Ga. exact (unguarded_set_ptr R _ res PNull U).
  - split; [apply values_kept_refl|]. apply (contents_sub tbl iota iota' _ _ _ R R Cn); [|apply values_kept_refl].
    intros ch Hin _ _. split; [exact Hin|]. apply Ki. exact (Reg ch Hin).
Qed.

Theorem end_contents : forall tbl R p n v k f c iota rho M F e rho' M',
  valid_in I iota rho M R F -> prov_for R p f -> through R k f true c ->
  step I call_step rho M (OEnd p n v) e rho' M' -> contents_ok I tbl iota rho M R ->
  rho' = rho /\ values_kept (mc_mem M) (mc_mem M') /\ contents_ok I tbl iota rho' M' (replace_taken R k (ended c v)).
Proof.
  intros tbl R p n v k f c iota rho M F e rho' M' V Hf Ht S Cn.
  apply step_end_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
  assert (K : values_kept (mc_mem M) (mc_mem (update_mem M b0 (end_leaves a0 off0 (off0 + Z.of_nat n)))))
    by (cbn [mc_mem update_mem with_mem]; apply values_kept_end; exact A0).
  split; [reflexivity|]. split; [exact K|].
  apply (contents_sub tbl iota iota rho M _ R _ Cn); [|exact K].
  intros ch Hin St _. split; [|reflexivity].
  unfold replace_taken, with_chunks in Hin. cbn [rs_chunks rs_guarded] in Hin.
  change (open_chunks (update_mem M _ _) (rs_guarded R)) with (open_chunks M (rs_guarded R)) in Hin.
  rewrite <- app_assoc in Hin. apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
  - apply in_or_app. left. exact (in_remove_at _ _ _ _ Hin).
  - cbn [ended ch_state] in St. discriminate St.
  - apply in_or_app. right. exact Hin.
Qed.

Theorem release_contents : forall tbl R p fm d k j iota rho M e rho' M',
  step I call_step rho M (ORelease p fm d) e rho' M' -> contents_ok I tbl iota rho M R ->
  rho' = rho /\ values_kept (mc_mem M) (mc_mem M') /\ contents_ok I tbl iota rho' M' (released R k j).
Proof.
  intros tbl R p fm d k j iota rho M e rho' M' S Cn.
  apply step_release_inv in S as (_ & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
  assert (K : values_kept (mc_mem M) (mc_mem (update_mem M b0 (kill a0))))
    by (cbn [mc_mem update_mem with_mem]; apply values_kept_kill; exact A0).
  split; [reflexivity|]. split; [exact K|].
  apply (contents_sub tbl iota iota rho M _ R _ Cn); [|exact K].
  intros ch Hin _ _. split; [|reflexivity]. unfold released in Hin. cbn [rs_chunks rs_guarded] in Hin.
  change (open_chunks (update_mem M _ _) (rs_guarded R)) with (open_chunks M (rs_guarded R)) in Hin.
  apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact (in_remove_at _ _ _ _ Hin)|right; exact Hin].
Qed.

(* A trusted boundary's grant, its regions anew and every held region
   interpreted as before. *)
Theorem assume_contents_in : forall tbl R granted iota iota' rho M,
  (forall ch, In ch (held_chunks granted) -> contents_of tbl (ch_version ch) = None) ->
  (forall ch, In ch (held_chunks R) -> iota' (fp_region (ch_fp ch)) = iota (fp_region (ch_fp ch))) ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota' rho M (rs_union R granted).
Proof.
  intros tbl R granted iota iota' rho M Gr Ki Cn.
  apply (assume_contents tbl R granted iota' rho M); [intros ch Hin; exact (Gr ch (open_in_held M granted ch Hin))|].
  apply (contents_sub tbl iota iota' rho M M R R Cn); [|apply values_kept_refl].
  intros ch Hin _ _. split; [exact Hin|]. exact (Ki ch (open_in_held M R ch Hin)).
Qed.

(* ------------------------------------------------------------------------ *)
(* Ghost steps and arrival.                                                  *)

Lemma in_erase_two : forall (A : Type) i j (xs : list A) x, In x (erase_two i j xs) -> In x xs.
Proof. intros A i j xs x H. unfold erase_two in H. exact (in_remove_at _ _ _ _ (in_remove_at _ _ _ _ H)). Qed.

Lemma in_held_chunks : forall M R ch, In ch (rs_chunks R) -> In ch (rs_chunks R ++ open_chunks M (rs_guarded R)).
Proof. intros M R ch H. apply in_or_app. left. exact H. Qed.

Theorem ghost_contents : forall tbl R s ow R', ghost_rule tbl R s ow R' ->
  forall iota rho M, contents_ok I tbl iota rho M R -> owed_all I rho ow -> contents_ok I tbl iota rho M R'.
Proof.
  intros tbl R s ow R' H iota rho M Cn OW.
  destruct H as [k m c Hk|i0 j0 v c1 c2 v' Ne Hi Hj Hr Hg Hm Hp Hs Hv|k c h Hk Hh|i0 j0 c1 c2 t Ne Hi Hj Hf Hs Ht
                |k c Hk Hst|k c Hk|j t Hj|j g Hj|k c v ow0 Hk Rv|k c Hk Hst].
  - (* SplitRange *)
    destruct (owed_2 I rho _ _ OW) as [O1 O2]. apply owe_at_most_value in O1, O2.
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[<-|[]]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists c, x. cbn [with_bounds ch_state ch_version ch_fp fp_lo fp_hi fp_region] in St, Nm, Ii |- *.
      split; [exact (in_held_chunks M R c (nth_error_In _ _ Hk))|]. repeat split; auto; lia.
    + exists c, x. cbn [with_bounds ch_state ch_version ch_fp fp_lo fp_hi fp_region] in St, Nm, Ii |- *.
      split; [exact (in_held_chunks M R c (nth_error_In _ _ Hk))|]. repeat split; auto; lia.
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* JoinRange *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_erase_two _ _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + cbn [with_bounds ch_state ch_version ch_fp fp_lo fp_hi fp_region] in St, Nm, Ii |- *.
      destruct Hv as [Hv|[E1 E2]]; [rewrite Hv in Nm; discriminate|].
      destruct (Z.lt_ge_cases i (value Abs I rho (fp_hi (ch_fp c1)))) as [Lt|Ge].
      * exists c1, x. split; [exact (in_held_chunks M R c1 (nth_error_In _ _ Hi))|].
        rewrite E1. repeat split; auto; lia.
      * exists c2, x. split; [exact (in_held_chunks M R c2 (nth_error_In _ _ Hj))|].
        rewrite E2, <- Hs, <- Hr, <- Hm. repeat split; auto; lia.
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* SplitPerm *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[<-|[]]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists c, x. split; [exact (in_held_chunks M R c (nth_error_In _ _ Hk))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists c, x. split; [exact (in_held_chunks M R c (nth_error_In _ _ Hk))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* JoinPerm *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_erase_two _ _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists c1, x. split; [exact (in_held_chunks M R c1 (nth_error_In _ _ Hi))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* Forget *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + cbn [with_state ch_state] in St. discriminate St.
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* DropChunk *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* DropRelease *)
    exact (frame_contents tbl R _ iota rho M M eq_refl eq_refl eq_refl Cn).
  - (* DropGuarded *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_guarded rs_chunks rs_guarded] in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    + exists ch, x. split; [apply in_or_app; left; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exists ch, x. split; [|exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii))))]. apply in_or_app. right.
      apply in_open_chunks in Hin as (g' & Hg' & Op & Hc). unfold open_chunks. apply in_flat_map.
      exists g'. split; [exact (in_remove_at _ _ _ _ Hg')|]. rewrite Op. exact Hc.
  - (* Revise *)
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + cbn [with_version ch_state ch_version ch_fp] in St, Nm, Ii |- *.
      destruct Rv as [[Nv _]|(xj & xa & T & Ej & Ea & ->)]; [rewrite Nv in Nm; discriminate|].
      rewrite Ej in Nm. injection Nm as <-.
      exists c, xa. split; [exact (in_held_chunks M R c (nth_error_In _ _ Hk))|].
      split; [exact St|]. split; [exact Ea|]. split; [|split; [reflexivity|exact Ii]].
      unfold owed_all in OW. inversion OW as [|? ? Hq _]. cbn [owed_holds holds eval] in Hq. symmetry. exact Hq.
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
  - (* Forget, of an indeterminate chunk owed empty: it covers no leaf *)
    pose proof (owed_1 I rho _ OW) as O1. apply owe_at_most_value in O1.
    apply (contents_same tbl iota rho M R _ Cn). intros ch x Hin St Nm i Ii.
    cbn [with_chunks rs_chunks rs_guarded] in Hin. rewrite <- app_assoc in Hin.
    apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [[<-|[]]|Hin]].
    + exists ch, x. split; [exact (in_held_chunks M R ch (in_remove_at _ _ _ _ Hin))|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
    + exfalso. cbn [with_state ch_fp] in Ii. lia.
    + exists ch, x. split; [apply in_or_app; right; exact Hin|]. exact (conj St (conj Nm (conj eq_refl (conj eq_refl Ii)))).
Qed.

Theorem ghosts_contents : forall tbl R ss ow R', ghost_rules tbl R ss ow R' ->
  forall iota rho M, contents_ok I tbl iota rho M R -> owed_all I rho ow -> contents_ok I tbl iota rho M R'.
Proof.
  intros tbl. induction 1 as [R|R s ss o os R1 R2 G Gs IH]; intros iota rho M Cn OW; [exact Cn|].
  unfold owed_all in OW. apply Forall_app in OW as [O Os].
  exact (IH iota rho M (ghost_contents tbl R s o R1 G iota rho M Cn O) Os).
Qed.

(* Arrival at a target state with the same linear resources. *)
Theorem arrive_contents : forall tbl iota rho M R S, same_linear R S ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M S.
Proof.
  intros tbl iota rho M R S (Pc & _ & Pg) Cn. apply (contents_sub tbl iota iota rho M M R S Cn); [|apply values_kept_refl].
  intros ch Hin _ _. split; [|reflexivity]. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app.
  - left. exact (Permutation_in _ (Permutation_sym Pc) Hin).
  - right. apply in_open_chunks in Hin as (g & Hg & Op & Hc). unfold open_chunks. apply in_flat_map.
    exists g. split; [exact (Permutation_in _ (Permutation_sym Pg) Hg)|]. rewrite Op. exact Hc.
Qed.

End Contents.
