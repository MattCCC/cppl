(* The hand-over alternatives of a call (docs/SPEC.md MEM-012, MEM-014,
   MEM-019; resource/src/check_call.cpp `hand_over`, `consume_token`,
   `give_back`).

   The caller hands over what the summary's precondition requires
   (hands_over):
   - each authority the precondition requires exactly or, where the
     requirement's release form is unspecified, the caller's authority for
     the region whatever its form (token_meets); the authorities given for
     the unspecified top-level requirements are recorded (recorded);
   - each guarded requirement by the same guarded resource, by a null fact
     for its pointer, or by the pointer's provenance with its chunks,
     authorities (token_meets) and extents held unguarded (guarded_meets);
   and an outcome's unspecified authorities come back in the recorded forms
   (give_back; the checker refuses an unspecified one it has no record for,
   the model keeps it unspecified).

   call_sound_hand_c: the call rule with these alternatives (call_rule_hand)
   is sound with contents for every callee that meets its summary. The
   hand-over weakens the caller's state to the instantiated precondition
   beside the frame (hand_over_valid, hand_over_contents), where the rule is
   call_rule_with; the give-back is sound because a block keeps its form and
   deallocator (mem_keeps), a recorded authority's region is not fresh and so
   keeps its interpretation, and the callee's unspecified authority keeps the
   block live. call_rule_with is the case of exact hand-over
   (call_rule_with_hand). *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceCertificateCoverage ResourceLocalSound
  ResourceComposition ResourceCall ResourceContents ResourceCallContents.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Hand-over and give-back.                                                  *)

(* An authority given meets an authority required: the same region, and the
   same authority unless the requirement's form is unspecified. *)
Definition token_meets (given req : release) : Prop :=
  rl_region given = rl_region req /\ (rl_form req = Unspecified \/ given = req).

(* The guarded requirements gs met by the same guarded resource (handed in
   hs), by a null fact for the pointer, or by the provenance with the chunks
   (handed in cs), authorities (in ts) and extents held unguarded. *)
Inductive guarded_meets (R : rstate) : list guarded -> list chunk -> list release -> list guarded -> Prop :=
| GMNil : guarded_meets R [] [] [] []
| GMSame : forall g gs cs ts hs, guarded_meets R gs cs ts hs -> guarded_meets R (g :: gs) cs ts (g :: hs)
| GMNull : forall g gs cs ts hs, In (gd_ptr g) (rs_null R) -> guarded_meets R gs cs ts hs ->
    guarded_meets R (g :: gs) cs ts hs
| GMProv : forall g gs cs ts hs tks, In (gd_prov g) (rs_provs R) -> incl (gd_extents g) (rs_extents R) ->
    Forall2 token_meets tks (gd_releases g) -> guarded_meets R gs cs ts hs ->
    guarded_meets R (g :: gs) (gd_chunks g ++ cs) (tks ++ ts) hs.

(* The caller's state R hands over the required state S, giving the
   authorities `given` for S's own, and keeps the frame Rf; the facts of S
   and of the frame are the caller's. *)
Definition hands_over (R S : rstate) (given : list release) (Rf : rstate) : Prop :=
  exists cs ts hs, guarded_meets R (rs_guarded S) cs ts hs /\ Forall2 token_meets given (rs_releases S) /\
    Permutation (rs_chunks R) (rs_chunks S ++ cs ++ rs_chunks Rf) /\
    Permutation (rs_releases R) (given ++ ts ++ rs_releases Rf) /\
    Permutation (rs_guarded R) (hs ++ rs_guarded Rf) /\
    facts_within S R /\ facts_within Rf R.

(* The authorities given for the unspecified requirements (`forms`). *)
Fixpoint recorded (given reqs : list release) : list release :=
  match given, reqs with
  | e :: es, q :: qs => if rform_eqb (rl_form q) Unspecified then e :: recorded es qs else recorded es qs
  | _, _ => []
  end.

(* An unspecified authority given back in the form recorded for its region. *)
Definition give_token (forms : list release) (t : release) : release :=
  if rform_eqb (rl_form t) Unspecified then
    match find (fun e => Nat.eqb (rl_region e) (rl_region t)) forms with
    | Some e => {| rl_region := rl_region t; rl_form := rl_form e; rl_dealloc := rl_dealloc e;
                   rl_owned := rl_owned t |}
    | None => t
    end
  else t.

Definition give_guarded (forms : list release) (g : guarded) : guarded :=
  {| gd_ptr := gd_ptr g; gd_prov := gd_prov g; gd_chunks := gd_chunks g;
     gd_releases := map (give_token forms) (gd_releases g); gd_extents := gd_extents g |}.

Definition give_back (forms : list release) (S : rstate) : rstate :=
  {| rs_chunks := rs_chunks S; rs_releases := map (give_token forms) (rs_releases S);
     rs_guarded := map (give_guarded forms) (rs_guarded S); rs_provs := rs_provs S;
     rs_extents := rs_extents S; rs_null := rs_null S; rs_stored := rs_stored S |}.

(* The caller's state after the hand-over, before the frame is split off. *)
Definition handed (R S : rstate) (given : list release) (cs : list chunk) (ts : list release) (hs : list guarded)
    : rstate :=
  {| rs_chunks := rs_chunks S ++ cs; rs_releases := given ++ ts; rs_guarded := hs;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored S |}.

Lemma recorded_in : forall given reqs e, In e (recorded given reqs) -> In e given.
Proof.
  induction given as [|x xs IH]; intros reqs e H; [destruct H|].
  destruct reqs as [|q qs]; [destruct H|]. cbn [recorded] in H.
  destruct (rform_eqb (rl_form q) Unspecified).
  - destruct H as [<-|H]; [left; reflexivity|right; exact (IH qs e H)].
  - right. exact (IH qs e H).
Qed.

Lemma rform_eqb_unspecified : forall f, rform_eqb f Unspecified = true -> f = Unspecified.
Proof. intros f H. destruct f; cbn in H; congruence. Qed.

Lemma recorded_none : forall l, Forall (fun t => rl_form t <> Unspecified) l -> recorded l l = [].
Proof.
  induction l as [|t l IH]; intros H; [reflexivity|]. apply Forall_cons_iff in H as [Ht Hl].
  cbn [recorded]. destruct (rform_eqb (rl_form t) Unspecified) eqn:E.
  - exfalso. exact (Ht (rform_eqb_unspecified _ E)).
  - exact (IH Hl).
Qed.

Lemma give_token_region : forall forms t, rl_region (give_token forms t) = rl_region t.
Proof.
  intros forms t. unfold give_token. destruct (rform_eqb (rl_form t) Unspecified); [|reflexivity].
  destruct (find (fun e => Nat.eqb (rl_region e) (rl_region t)) forms); reflexivity.
Qed.

Lemma give_token_nil : forall t, give_token [] t = t.
Proof. intros t. unfold give_token. destruct (rform_eqb (rl_form t) Unspecified); reflexivity. Qed.

Lemma map_give_nil : forall l, map (give_token []) l = l.
Proof. induction l as [|t l IH]; [reflexivity|]. cbn [map]. rewrite give_token_nil, IH. reflexivity. Qed.

Lemma give_back_nil : forall S, give_back [] S = S.
Proof.
  intros [cs ts gs ps xs ns ss]. unfold give_back.
  cbn [rs_chunks rs_releases rs_guarded rs_provs rs_extents rs_null rs_stored].
  rewrite map_give_nil. f_equal. induction gs as [|[p v c t x] gs IH]; [reflexivity|].
  cbn [map]. rewrite IH. unfold give_guarded. cbn [gd_ptr gd_prov gd_chunks gd_releases gd_extents].
  rewrite map_give_nil. reflexivity.
Qed.

Lemma open_chunks_cons : forall M g gs,
  open_chunks M (g :: gs) = (if is_open M g then gd_chunks g else []) ++ open_chunks M gs.
Proof. reflexivity. Qed.

Lemma open_releases_cons : forall M g gs,
  open_releases M (g :: gs) = (if is_open M g then gd_releases g else []) ++ open_releases M gs.
Proof. reflexivity. Qed.

Lemma open_chunks_give : forall M forms gs, open_chunks M (map (give_guarded forms) gs) = open_chunks M gs.
Proof.
  intros M forms gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map]. rewrite !open_chunks_cons, IH. reflexivity.
Qed.

Lemma open_releases_give : forall M forms gs,
  open_releases M (map (give_guarded forms) gs) = map (give_token forms) (open_releases M gs).
Proof.
  intros M forms gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map]. rewrite !open_releases_cons, IH, map_app. f_equal.
  unfold is_open. cbn [give_guarded gd_ptr gd_releases]. destruct (is_null (mc_ptr M (gd_ptr g))); reflexivity.
Qed.

Lemma token_meets_refl : forall t, token_meets t t.
Proof. intros t. split; [reflexivity|right; reflexivity]. Qed.

Lemma Forall2_meets_refl : forall l, Forall2 token_meets l l.
Proof. induction l as [|t l IH]; constructor; [apply token_meets_refl|exact IH]. Qed.

Lemma guarded_meets_same : forall R gs, guarded_meets R gs [] [] gs.
Proof. intros R gs. induction gs as [|g gs IH]; [constructor|]. apply GMSame. exact IH. Qed.

Lemma null_closed : forall M (R : rstate) g, Forall (null_holds M) (rs_null R) -> In (gd_ptr g) (rs_null R) ->
  is_open M g = false.
Proof.
  intros M R g N H. rewrite Forall_forall in N. pose proof (N _ H) as E. unfold null_holds in E.
  unfold is_open. rewrite E. reflexivity.
Qed.

(* What a guarded requirement opens is among what was handed for it. *)
Lemma guarded_meets_chunks : forall M R gs cs ts hs, guarded_meets R gs cs ts hs ->
  Forall (null_holds M) (rs_null R) ->
  exists rest, Permutation (cs ++ open_chunks M hs) (open_chunks M gs ++ rest).
Proof.
  intros M R gs cs ts hs H N.
  induction H as [|g gs cs ts hs H IH|g gs cs ts hs Hn H IH|g gs cs ts hs tks Hp Hx Ht H IH].
  - exists []. reflexivity.
  - destruct IH as (rest & P). exists rest. rewrite !open_chunks_cons.
    eapply perm_trans; [apply Permutation_app_swap_app|]. rewrite <- app_assoc. apply Permutation_app_head. exact P.
  - destruct IH as (rest & P). exists rest. rewrite open_chunks_cons, (null_closed M R g N Hn). exact P.
  - destruct IH as (rest & P). rewrite open_chunks_cons. destruct (is_open M g).
    + exists rest. rewrite <- !app_assoc. apply Permutation_app_head. exact P.
    + exists (gd_chunks g ++ rest). cbn [app]. rewrite <- app_assoc.
      eapply perm_trans; [apply Permutation_app_head; exact P|]. apply Permutation_app_swap_app.
Qed.

Lemma guarded_meets_tokens : forall M R gs cs ts hs, guarded_meets R gs cs ts hs ->
  Forall (null_holds M) (rs_null R) ->
  exists tsub rest, Permutation (ts ++ open_releases M hs) (tsub ++ rest) /\
    Forall2 token_meets tsub (open_releases M gs).
Proof.
  intros M R gs cs ts hs H N.
  induction H as [|g gs cs ts hs H IH|g gs cs ts hs Hn H IH|g gs cs ts hs tks Hp Hx Ht H IH].
  - exists [], []. split; [reflexivity|constructor].
  - destruct IH as (tsub & rest & P & F2).
    exists ((if is_open M g then gd_releases g else []) ++ tsub), rest. rewrite !open_releases_cons. split.
    + eapply perm_trans; [apply Permutation_app_swap_app|]. rewrite <- app_assoc. apply Permutation_app_head. exact P.
    + apply Forall2_app; [apply Forall2_meets_refl|exact F2].
  - destruct IH as (tsub & rest & P & F2). exists tsub, rest.
    rewrite open_releases_cons, (null_closed M R g N Hn). split; [exact P|exact F2].
  - destruct IH as (tsub & rest & P & F2). rewrite open_releases_cons. destruct (is_open M g).
    + exists (tks ++ tsub), rest. split.
      * rewrite <- !app_assoc. apply Permutation_app_head. exact P.
      * apply Forall2_app; [exact Ht|exact F2].
    + exists tsub, (tks ++ rest). split; [|exact F2].
      rewrite <- app_assoc. eapply perm_trans; [apply Permutation_app_head; exact P|]. apply Permutation_app_swap_app.
Qed.

(* ------------------------------------------------------------------------ *)
(* Validity.                                                                 *)

(* An authority read as weaker than another: the same block, valid where the
   other is. *)
Definition token_weaker (mem : nat -> option allocation) (t t' : ctoken) : Prop :=
  ct_block t' = ct_block t /\ (token_ok mem t -> token_ok mem t').

Lemma map_block_weaker : forall mem ts ts', Forall2 (token_weaker mem) ts ts' -> map ct_block ts' = map ct_block ts.
Proof.
  intros mem ts ts' H. induction H as [|t t' ts ts' [E _] _ IH]; [reflexivity|].
  cbn [map]. rewrite E, IH. reflexivity.
Qed.

Lemma ok_weaker : forall mem ts ts', Forall2 (token_weaker mem) ts ts' -> Forall (token_ok mem) ts ->
  Forall (token_ok mem) ts'.
Proof.
  intros mem ts ts' H. induction H as [|t t' ts ts' [_ W] _ IH]; intros F; [constructor|].
  apply Forall_cons_iff in F as [F1 F2]. constructor; [exact (W F1)|exact (IH F2)].
Qed.

Lemma cvalid_weaker : forall mem cs ts ts', cvalid mem cs ts -> Forall2 (token_weaker mem) ts ts' ->
  cvalid mem cs ts'.
Proof.
  intros mem cs ts ts' (C & L & T & N) W. split; [exact C|]. split; [exact L|].
  split; [exact (ok_weaker _ _ _ W T)|]. rewrite (map_block_weaker _ _ _ W). exact N.
Qed.

Lemma Forall2_weaker_refl : forall mem ts, Forall2 (token_weaker mem) ts ts.
Proof.
  intros mem ts. induction ts as [|t ts IH]; constructor; [|exact IH].
  split; [reflexivity|exact (fun h => h)].
Qed.

Lemma meets_weaker : forall iota mem l1 l2, Forall2 token_meets l1 l2 ->
  Forall2 (token_weaker mem) (map (itoken iota) l1) (map (itoken iota) l2).
Proof.
  intros iota mem l1 l2 H. induction H as [|x y l1 l2 [E D] _ IH]; [constructor|].
  cbn [map]. constructor; [|exact IH].
  unfold token_weaker, token_ok, itoken. cbn [ct_block ct_form ct_dealloc].
  split; [rewrite E; reflexivity|].
  intros (a & Ha & Live & Fm). exists a. rewrite <- E. split; [exact Ha|]. split; [exact Live|].
  destruct D as [U| ->]; [left; exact U|exact Fm].
Qed.

Lemma weaker_map : forall iota mem f l, (forall t, rl_region (f t) = rl_region t) ->
  (forall t, token_ok mem (itoken iota t) -> token_ok mem (itoken iota (f t))) ->
  Forall2 (token_weaker mem) (map (itoken iota) l) (map (itoken iota) (map f l)).
Proof.
  intros iota mem f l Er Ok. induction l as [|t l IH]; [constructor|].
  cbn [map]. constructor; [|exact IH]. split; [|exact (Ok t)].
  unfold itoken. cbn [ct_block]. rewrite Er. reflexivity.
Qed.

(* A recorded authority valid before the call, at a region that keeps its
   interpretation, gives back a valid authority: its block keeps its form
   and deallocator, and the callee's unspecified authority keeps it live. *)
Lemma give_token_ok : forall (iota iota' : rinterp) (mem mem' : nat -> option allocation) forms,
  Forall (fun e => token_ok mem (itoken iota e) /\ iota' (rl_region e) = iota (rl_region e)) forms ->
  mem_keeps mem mem' ->
  forall t, token_ok mem' (itoken iota' t) -> token_ok mem' (itoken iota' (give_token forms t)).
Proof.
  intros iota iota' mem mem' forms Fs K t Ht. unfold give_token.
  destruct (rform_eqb (rl_form t) Unspecified); [|exact Ht].
  destruct (find (fun e => Nat.eqb (rl_region e) (rl_region t)) forms) as [e|] eqn:Fd; [|exact Ht].
  apply find_some in Fd as [Ie Eq]. apply Nat.eqb_eq in Eq.
  rewrite Forall_forall in Fs. destruct (Fs e Ie) as [(a & Ha & La & Fa) Ei].
  destruct Ht as (a' & Ha' & La' & _).
  unfold token_ok, itoken in *. cbn [ct_block ct_form ct_dealloc rl_region rl_form rl_dealloc] in *.
  exists a'. split; [exact Ha'|]. split; [exact La'|].
  destruct Fa as [U|(Fa & Da)]; [left; exact U|right].
  rewrite <- Eq, Ei in Ha'. destruct (K _ _ Ha) as (a2 & H2 & _ & _ & F2 & D2).
  rewrite Ha' in H2. injection H2 as <-. split; congruence.
Qed.

Lemma guarded_wf_vmap_inst : forall vm ml rm pm S, guarded_wf S -> guarded_wf (vmap_state vm (inst_state ml rm pm S)).
Proof.
  intros vm ml rm pm S W. unfold guarded_wf in *. cbn [vmap_state inst_state rs_guarded]. rewrite !Forall_map.
  eapply Forall_impl; [|exact W]. intros g E. cbn [vmap_guarded inst_guarded gd_prov gd_ptr inst_prov pv_ptr].
  rewrite E. reflexivity.
Qed.

Section HandOver.
Context {Abs : Type} (I : interp Abs).

Lemma guarded_meets_guards : forall iota (rho : list (val Abs)) M R gs cs ts hs, guarded_meets R gs cs ts hs ->
  Forall (fun g => pv_ptr (gd_prov g) = gd_ptr g) gs ->
  Forall (prov_holds I iota rho M) (rs_provs R) -> Forall (extent_holds I iota rho M) (rs_extents R) ->
  Forall (null_holds M) (rs_null R) -> Forall (guard_holds I iota rho M) hs ->
  Forall (guard_holds I iota rho M) gs.
Proof.
  intros iota rho M R gs cs ts hs H W FP FX FN FG. revert W FG.
  induction H as [|g gs cs ts hs H IH|g gs cs ts hs Hn H IH|g gs cs ts hs tks Hp Hx Ht H IH]; intros W FG.
  - constructor.
  - apply Forall_cons_iff in W as [_ Ws]. apply Forall_cons_iff in FG as [Gg Gs].
    constructor; [exact Gg|exact (IH Ws Gs)].
  - apply Forall_cons_iff in W as [Wg Ws]. constructor; [|exact (IH Ws FG)].
    split; [exact Wg|]. intros O. rewrite (null_closed M R g FN Hn) in O. discriminate O.
  - apply Forall_cons_iff in W as [Wg Ws]. constructor; [|exact (IH Ws FG)].
    split; [exact Wg|]. intros _. rewrite Forall_forall in FP, FX. split.
    + exact (FP _ Hp).
    + apply Forall_forall. intros x Hx'. exact (FX x (Hx x Hx')).
Qed.

(* Validity is kept where the chunks are a sub-multiset and each authority
   is weaker than one of the others. *)
Lemma valid_in_weaker : forall iota (rho : list (val Abs)) M A B F dc ts dt,
  valid_in I iota rho M A F ->
  Permutation (eff_chunks I iota rho M A) (eff_chunks I iota rho M B ++ dc) ->
  Permutation (eff_tokens iota M A) (ts ++ dt) ->
  Forall2 (token_weaker (mc_mem M)) ts (eff_tokens iota M B) ->
  facts_hold I iota rho M B -> valid_in I iota rho M B F.
Proof.
  intros iota rho M A B F dc ts dt [V _] Pc Pt W Fh. split; [|exact Fh].
  apply (cvalid_weaker _ _ (ts ++ fr_tokens F)).
  - refine (cvalid_drop_perm _ _ _ dc _ _ dt _ _ V).
    + eapply perm_trans; [apply Permutation_app_tail; exact Pc|]. apply perm_swap_tail.
    + eapply perm_trans; [apply Permutation_app_tail; exact Pt|]. apply perm_swap_tail.
  - apply Forall2_app; [exact W|apply Forall2_weaker_refl].
Qed.

Lemma hand_core : forall iota (rho : list (val Abs)) M R S given cs ts hs F,
  guarded_meets R (rs_guarded S) cs ts hs -> Forall2 token_meets given (rs_releases S) -> guarded_wf S ->
  facts_within S R -> valid_in I iota rho M (handed R S given cs ts hs) F -> valid_in I iota rho M S F.
Proof.
  intros iota rho M R S given cs ts hs F Gm Tm Wf (Ip & Ix & Inl) V.
  pose proof V as [_ (FP & FX & FN & FG)]. cbn [handed rs_provs rs_extents rs_null rs_guarded] in FP, FX, FN, FG.
  destruct (guarded_meets_chunks M R _ _ _ _ Gm FN) as (rest & Pc).
  destruct (guarded_meets_tokens M R _ _ _ _ Gm FN) as (tsub & rt & Pt & Ft).
  apply (valid_in_weaker iota rho M _ S F (map (ichunk I iota rho) rest) (map (itoken iota) (given ++ tsub))
           (map (itoken iota) rt) V).
  - unfold eff_chunks. cbn [handed rs_chunks rs_guarded]. rewrite <- map_app. apply Permutation_map.
    rewrite <- !app_assoc. apply Permutation_app_head. exact Pc.
  - unfold eff_tokens. cbn [handed rs_releases rs_guarded]. rewrite <- map_app. apply Permutation_map.
    rewrite <- !app_assoc. apply Permutation_app_head. exact Pt.
  - unfold eff_tokens. apply meets_weaker. apply Forall2_app; [exact Tm|exact Ft].
  - split; [exact (forall_sub _ _ _ _ Ip FP)|]. split; [exact (forall_sub _ _ _ _ Ix FX)|].
    split; [exact (forall_sub _ _ _ _ Inl FN)|].
    exact (guarded_meets_guards iota rho M R _ _ _ _ Gm Wf FP FX FN FG).
Qed.

(* MEM-012, MEM-014: the caller's valid state gives the instantiated
   precondition, beside the frame, valid. *)
Theorem hand_over_valid : forall iota (rho : list (val Abs)) M R S given Rf F,
  hands_over R S given Rf -> guarded_wf S ->
  valid_in I iota rho M R F -> valid_in I iota rho M (rs_union S Rf) F.
Proof.
  intros iota rho M R S given Rf F (cs & ts & hs & Gm & Tm & Pc & Pr & Pg & Fs & (Fp & Fx & Fn)) Wf V.
  assert (V1 : valid_in I iota rho M (rs_union (handed R S given cs ts hs) Rf) F).
  { apply (valid_in_arrive I iota rho M R _ F); [| |exact V].
    - split; [|split]; cbn [rs_union handed rs_chunks rs_releases rs_guarded]; rewrite <- ?app_assoc; assumption.
    - cbn [rs_union handed rs_provs rs_extents rs_null].
      split; [|split]; intros x Hx; apply in_app_or in Hx as [Hx|Hx]; auto. }
  apply (valid_in_union I) in V1 as [VH FRf].
  apply (valid_in_union I). split; [|exact FRf].
  exact (hand_core iota rho M R S given cs ts hs _ Gm Tm Wf Fs VH).
Qed.

(* Every chunk the instantiated precondition and the frame hold is one the
   caller held, so the contents the caller's chunks have, theirs have. *)
Theorem hand_over_contents : forall tbl iota (rho : list (val Abs)) M R S given Rf,
  hands_over R S given Rf -> Forall (null_holds M) (rs_null R) ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M (rs_union S Rf).
Proof.
  intros tbl iota rho M R S given Rf (cs & ts & hs & Gm & _ & Pc & _ & Pg & _) N Cn ch c Hin. apply Cn.
  destruct (guarded_meets_chunks M R _ _ _ _ Gm N) as (rest & P).
  cbn [rs_union rs_chunks rs_guarded] in Hin. rewrite open_chunks_app in Hin.
  assert (Og : forall x, In x (open_chunks M (rs_guarded R)) <-> In x (open_chunks M hs ++ open_chunks M (rs_guarded Rf))).
  { intros x. rewrite <- open_chunks_app.
    split; apply Permutation_in; [|apply Permutation_sym]; unfold open_chunks; apply perm_flat_map; exact Pg. }
  apply in_app_or in Hin as [Hin|Hin]; apply in_app_or in Hin as [Hin|Hin]; apply in_or_app.
  - left. apply (Permutation_in _ (Permutation_sym Pc)). apply in_or_app. left. exact Hin.
  - left. apply (Permutation_in _ (Permutation_sym Pc)). apply in_or_app. right. apply in_or_app. right. exact Hin.
  - assert (Hx : In ch (cs ++ open_chunks M hs))
      by (apply (Permutation_in _ (Permutation_sym P)); apply in_or_app; left; exact Hin).
    apply in_app_or in Hx as [Hx|Hx].
    + left. apply (Permutation_in _ (Permutation_sym Pc)). apply in_or_app. right. apply in_or_app. left. exact Hx.
    + right. apply Og. apply in_or_app. left. exact Hx.
  - right. apply Og. apply in_or_app. right. exact Hin.
Qed.

Lemma give_back_core : forall iota (rho : list (val Abs)) M forms A F,
  (forall t, token_ok (mc_mem M) (itoken iota t) -> token_ok (mc_mem M) (itoken iota (give_token forms t))) ->
  valid_in I iota rho M A F -> valid_in I iota rho M (give_back forms A) F.
Proof.
  intros iota rho M forms A F Ok V. pose proof V as [_ (FP & FX & FN & FG)].
  apply (valid_in_weaker iota rho M A _ F [] (eff_tokens iota M A) [] V).
  - rewrite app_nil_r. unfold eff_chunks. cbn [give_back rs_chunks rs_guarded]. rewrite open_chunks_give.
    apply Permutation_refl.
  - rewrite app_nil_r. apply Permutation_refl.
  - unfold eff_tokens. cbn [give_back rs_releases rs_guarded]. rewrite open_releases_give, <- map_app.
    apply weaker_map; [exact (give_token_region forms)|exact Ok].
  - split; [exact FP|]. split; [exact FX|]. split; [exact FN|].
    cbn [give_back rs_guarded]. rewrite Forall_map. eapply Forall_impl; [|exact FG]. intros g Hg. exact Hg.
Qed.

(* MEM-012: an outcome valid with its unspecified authorities is valid with
   them given back. *)
Theorem give_back_valid : forall iota (rho : list (val Abs)) M forms A B F,
  (forall t, token_ok (mc_mem M) (itoken iota t) -> token_ok (mc_mem M) (itoken iota (give_token forms t))) ->
  valid_in I iota rho M (rs_union A B) F -> valid_in I iota rho M (rs_union (give_back forms A) B) F.
Proof.
  intros iota rho M forms A B F Ok V. apply (valid_in_union I) in V as [VA FB].
  apply (valid_in_union I). split; [exact (give_back_core iota rho M forms A _ Ok VA)|exact FB].
Qed.

Lemma contents_give_back : forall tbl iota (rho : list (val Abs)) M forms A B,
  contents_ok I tbl iota rho M (rs_union A B) -> contents_ok I tbl iota rho M (rs_union (give_back forms A) B).
Proof.
  intros tbl iota rho M forms A B Cn ch c Hin. apply Cn.
  cbn [rs_union give_back rs_chunks rs_guarded] in Hin |- *. rewrite open_chunks_app in Hin |- *.
  rewrite open_chunks_give in Hin. exact Hin.
Qed.

End HandOver.

(* ------------------------------------------------------------------------ *)
(* The rule.                                                                 *)

Definition call_normal_h (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    (forms : list release) : node_state :=
  nstate (rename_context (combine rs svs) G ++
            map (subst_prop (map (rename_term (combine rs svs)) ml ++ map Var rs) 0) (oc_facts (sm_normal sm)))
         (rs_union (give_back forms
                      (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml ++ map Var rs)
                                                 (after_regions rm fresh) (ptrs ++ prs) (oc_state (sm_normal sm)))))
                   (call_frame Rf rs svs prs)).

Definition call_thrown_h (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    (forms : list release) : node_state :=
  match sm_exceptional sm with
  | Some oc =>
      nstate (rename_context (combine rs svs) G ++ map (subst_prop (map (rename_term (combine rs svs)) ml) 0) (oc_facts oc))
             (rs_union (give_back forms
                          (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml) (after_regions rm fresh)
                                                     ptrs (oc_state oc))))
                       (call_frame Rf rs svs prs))
  | None => nstate (rename_context (combine rs svs) G ++ [PFalse]) (call_frame Rf rs svs prs)
  end.

(* The call rule with the hand-over alternatives (check_call.cpp CallRule):
   as call_rule_with, the exact hand-over replaced by hands_over, the
   outcomes' unspecified authorities given back in the recorded forms; the
   caller's authorities name no fresh region (check_call.cpp `places`: a
   fresh region the input state mentions is refused). *)
Inductive call_rule_hand (tbl : list (version * lvar)) (fresh : list region) (k : nat) (sm : summary) :
    list prop -> rstate -> operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
| RCallHand : forall G R args ptrs rs svs prs gh rm vm Rf given,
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
    Forall (fun t => ~ In (rl_region t) fresh) (rs_releases R) ->
    hands_over R (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) given Rf ->
    call_contents_ok tbl sm rs svs vm ->
    call_rule_hand tbl fresh k sm G R (OCall k args ptrs rs svs prs)
      (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm))
      [(ENormal, call_normal_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf
                   (recorded given (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))));
       (EExceptional, call_thrown_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf
                   (recorded given (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))))].

Lemma call_rule_hand_op : forall tbl fresh k sm G R op ow outs, call_rule_hand tbl fresh k sm G R op ow outs ->
  exists args ptrs rs svs prs, op = OCall k args ptrs rs svs prs.
Proof. intros tbl fresh k sm G R op ow outs H. destruct H. do 5 eexists. reflexivity. Qed.

Lemma hands_over_exact : forall R S Rf, same_linear R (rs_union S Rf) -> facts_within (rs_union S Rf) R ->
  hands_over R S (rs_releases S) Rf.
Proof.
  intros R S Rf (Pc & Pr & Pg) (Ip & Ix & In0). cbn [rs_union rs_provs rs_extents rs_null] in Ip, Ix, In0.
  destruct (incl_app_inv _ _ Ip) as [Ip1 Ip2]. destruct (incl_app_inv _ _ Ix) as [Ix1 Ix2].
  destruct (incl_app_inv _ _ In0) as [In1 In2].
  exists [], [], (rs_guarded S). split; [apply guarded_meets_same|]. split; [apply Forall2_meets_refl|].
  split; [exact Pc|]. split; [exact Pr|]. split; [exact Pg|].
  split; [split; [exact Ip1|split; [exact Ix1|exact In1]]|split; [exact Ip2|split; [exact Ix2|exact In2]]].
Qed.

(* The exact hand-over of call_rule_with is a case of call_rule_hand, where
   the precondition requires no unspecified authority. *)
Theorem call_rule_with_hand : forall tbl fresh k sm G R op ow outs,
  call_rule_with tbl fresh k sm G R op ow outs ->
  Forall (fun t => ~ In (rl_region t) fresh) (rs_releases R) ->
  Forall (fun t => rl_form t <> Unspecified) (rs_releases (sm_pre sm)) ->
  call_rule_hand tbl fresh k sm G R op ow outs.
Proof.
  intros tbl fresh k sm G R op ow outs H Fr Nu.
  destruct H as [G R args ptrs rs svs prs gh rm vm Rf La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                 Sv Pr Df Rff Lin Fw Cc].
  assert (E : recorded (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))
                       (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm)))) = []).
  { apply recorded_none. cbn [vmap_state inst_state rs_releases]. rewrite Forall_map.
    eapply Forall_impl; [|exact Nu]. intros t Ht. exact Ht. }
  assert (En : call_normal sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf =
               call_normal_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf []).
  { unfold call_normal, call_normal_h. rewrite give_back_nil. reflexivity. }
  assert (Et : call_thrown sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf =
               call_thrown_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf []).
  { unfold call_thrown, call_thrown_h. destruct (sm_exceptional sm); [rewrite give_back_nil|]; reflexivity. }
  rewrite En, Et, <- E.
  apply (RCallHand tbl fresh k sm G R args ptrs rs svs prs gh rm vm Rf); try assumption.
  exact (hands_over_exact _ _ _ Lin Fw).
Qed.

(* ------------------------------------------------------------------------ *)
(* Soundness.                                                                *)

Section CallHand.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Lemma hand_with : forall tbl fresh k sm G R op ow outs, call_rule_hand tbl fresh k sm G R op ow outs ->
  exists S Rf given outs0, hands_over R S given Rf /\ guarded_wf S /\
    call_rule_with tbl fresh k sm G (rs_union S Rf) op ow outs0.
Proof.
  intros tbl fresh k sm G R op ow outs H.
  destruct H as [G R args ptrs rs svs prs gh rm vm Rf given La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                 Sv Pr Df Rff Rfr Ho Cc].
  do 4 eexists. split; [exact Ho|]. split; [exact (guarded_wf_vmap_inst _ _ _ _ _ Wf)|].
  econstructor; try eassumption.
  - split; [apply Permutation_refl|split; apply Permutation_refl].
  - split; [apply incl_refl|split; apply incl_refl].
Qed.

(* MEM-012, MEM-014, MEM-019 with MEM-016 and MEM-062: the call rule with the
   hand-over alternatives is sound with contents for every callee that meets
   its summary; the regions but the fresh ones keep their interpretation. *)
Theorem call_sound_hand_c : forall tbl fresh k sm G R op ow outs, meets I call_defined call_step k sm ->
  call_rule_hand tbl fresh k sm G R op ow outs ->
  rule_sound_c I call_defined call_step tbl (fun r => ~ In r fresh) G R op ow outs.
Proof.
  intros tbl fresh k sm G R op ow outs Mt Rule.
  destruct Rule as [G R args ptrs rs svs prs gh rm vm Rf given La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Rfr Ho Cc].
  set (S := vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) in *.
  set (forms := recorded given (rs_releases S)).
  assert (CW : call_rule_with tbl fresh k sm G (rs_union S Rf) (OCall k args ptrs rs svs prs)
                 (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm))
                 [(ENormal, call_normal sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf);
                  (EExceptional, call_thrown sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf)]).
  { econstructor; try eassumption.
    - split; [apply Permutation_refl|split; apply Permutation_refl].
    - split; [apply incl_refl|split; apply incl_refl]. }
  pose proof (call_sound_c I call_defined call_step tbl fresh k sm G _ _ _ _ Mt CW) as RS.
  intros iota rho M F Ok V Cn SG OW.
  pose proof V as [(_ & _ & Tk & _) (_ & _ & FN & _)].
  pose proof (hand_over_valid I iota rho M R S given Rf F Ho (guarded_wf_vmap_inst _ _ _ _ _ Wf) V) as V'.
  pose proof (hand_over_contents I tbl iota rho M R S given Rf Ho FN Cn) as Cn'.
  destruct (RS iota rho M F Ok V' Cn' SG OW) as [D Nx]. split; [exact D|].
  intros e rho' M' St Sn0.
  destruct (Nx e rho' M' St Sn0) as (K & Fk & s & Hs & S1 & O1 & iota' & Kp & V1 & C1).
  split; [exact K|]. split; [exact Fk|].
  assert (Ok' : forall t, token_ok (mc_mem M') (itoken iota' t) -> token_ok (mc_mem M') (itoken iota' (give_token forms t))).
  { apply (give_token_ok iota iota' (mc_mem M) (mc_mem M') forms); [|exact K].
    apply Forall_forall. intros e0 He0. apply recorded_in in He0.
    destruct Ho as (cs & ts & hs & _ & _ & _ & Pr' & _).
    assert (HR : In e0 (rs_releases R))
      by (apply (Permutation_in _ (Permutation_sym Pr')); apply in_or_app; left; exact He0).
    split.
    - rewrite Forall_forall in Tk. apply Tk. apply in_or_app. left. unfold eff_tokens. apply in_map.
      apply in_or_app. left. exact HR.
    - apply Kp. rewrite Forall_forall in Rfr. exact (Rfr e0 HR). }
  destruct e; cbn [out_for edge_kind_eqb] in Hs; try discriminate Hs; injection Hs as <-.
  - exists (call_normal_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf forms). split; [reflexivity|].
    split; [exact S1|]. split; [exact O1|]. exists iota'. split; [exact Kp|].
    unfold call_normal in V1, C1. unfold call_normal_h. cbn [ns_resources nstate] in V1, C1 |- *. split.
    + exact (give_back_valid I iota' rho' M' forms _ _ F Ok' V1).
    + exact (contents_give_back I tbl iota' rho' M' forms _ _ C1).
  - exists (call_thrown_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf forms). split; [reflexivity|].
    unfold call_thrown in S1, V1, C1. unfold call_thrown_h.
    destruct (sm_exceptional sm) as [oc|]; cbn [ns_context ns_resources nstate] in S1, V1, C1 |- *.
    + split; [exact S1|]. split; [exact O1|]. exists iota'. split; [exact Kp|]. split.
      * exact (give_back_valid I iota' rho' M' forms _ _ F Ok' V1).
      * exact (contents_give_back I tbl iota' rho' M' forms _ _ C1).
    + split; [exact S1|]. split; [exact O1|]. exists iota'. split; [exact Kp|]. split; [exact V1|exact C1].
Qed.

(* The edge kinds a call with the hand-over alternatives may leave by. *)
Theorem call_kind_hand : forall tbl fresh k sm G R op ow outs, meets I call_defined call_step k sm ->
  call_rule_hand tbl fresh k sm G R op ow outs ->
  forall iota rho M F, machine_ok M -> valid_in I iota rho M R F -> sat I rho G -> owed_all I rho ow ->
  forall e rho' M', step I call_step rho M op e rho' M' ->
  e = ENormal \/ (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc).
Proof.
  intros tbl fresh k sm G R op ow outs Mt Rule iota rho M F Ok V SG OW e rho' M' St.
  destruct (hand_with tbl fresh k sm G R op ow outs Rule) as (S & Rf & given & outs0 & Ho & Wf & CW).
  exact (call_kind I call_defined call_step tbl fresh k sm G _ op ow outs0 Mt CW iota rho M F Ok
           (hand_over_valid I iota rho M R S given Rf F Ho Wf V) SG OW e rho' M' St).
Qed.

End CallHand.
