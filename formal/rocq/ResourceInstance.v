(* Instantiating a summary at a call (docs/SPEC.md MEM-019; the instantiate
   of the summary checker): the summary's logical variables are replaced by
   the caller's terms all at once, its regions by the caller's regions at a
   generation offset, and its pointer variables by the caller's.

   An instantiated state is valid in the caller's runtime state exactly where
   the summary's state is valid in the callee's view of that runtime state
   (inst_valid_to, inst_valid_from). Validity reads a state's regions and
   pointers only where the state mentions them (valid_in_ext). Nothing here
   names a C++ construct. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Simultaneous substitution.                                                *)

(* Under d binders, free variable i becomes the (i - d)-th term, stated under
   the d binders; past the end of the list it becomes 0. *)
Fixpoint subst_term (ml : list term) (d : nat) (t : term) : term :=
  match t with
  | Var i => if Nat.ltb i d then Var i else shift d 0 (nth (i - d) ml (integer 0))
  | Lit w s v => Lit w s v
  | Call f ts => Call f (map (subst_term ml d) ts)
  | Prim o w s ts => Prim o w s (map (subst_term ml d) ts)
  | Proj D i u => Proj D i (subst_term ml d u)
  | Elem D u x => Elem D (subst_term ml d u) (subst_term ml d x)
  | FLit F b => FLit F b
  | FPrim o T ts => FPrim o T (map (subst_term ml d) ts)
  end.

Fixpoint subst_prop (ml : list term) (d : nat) (P : prop) : prop :=
  match P with
  | PEq T x y => PEq T (subst_term ml d x) (subst_term ml d y)
  | PAll T Q => PAll T (subst_prop ml (S d) Q)
  | PEx T Q => PEx T (subst_prop ml (S d) Q)
  | PImp A B => PImp (subst_prop ml d A) (subst_prop ml d B)
  | PAnd A B => PAnd (subst_prop ml d A) (subst_prop ml d B)
  | POr A B => POr (subst_prop ml d A) (subst_prop ml d B)
  | PFalse => PFalse
  end.

Lemma skipn_length_app : forall (A : Type) (pre rho : list A), skipn (List.length pre) (pre ++ rho) = rho.
Proof. intros A pre rho. induction pre as [|x pre IH]; [reflexivity|exact IH]. Qed.

Section Substitution.
Context {Abs : Type} (I : interp Abs).

Lemma nth_map_eval : forall (rho : list (val Abs)) ml n,
  nth n (map (eval Abs I rho) ml) dflt = eval Abs I rho (nth n ml (integer 0)).
Proof.
  intros rho ml n. change (@dflt Abs) with (eval Abs I rho (integer 0)). apply map_nth.
Qed.

(* Substituting is evaluating at the substituted terms' values. *)
Lemma eval_subst : forall t ml (pre rho : list (val Abs)),
  eval Abs I (pre ++ rho) (subst_term ml (List.length pre) t) =
  eval Abs I (pre ++ map (eval Abs I rho) ml) t.
Proof.
  induction t using term_ind'; intros ml pre rho; cbn [subst_term eval].
  - destruct (Nat.ltb i (List.length pre)) eqn:E.
    + apply Nat.ltb_lt in E. cbn [eval]. rewrite !app_nth1 by exact E. reflexivity.
    + apply Nat.ltb_ge in E. rewrite eval_shift by (cbn; lia).
      cbn [firstn app]. rewrite Nat.add_0_l, skipn_length_app.
      rewrite app_nth2 by exact E. rewrite nth_map_eval. reflexivity.
  - reflexivity.
  - f_equal. apply eval_map. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha.
  - f_equal. apply eval_map. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha.
  - f_equal. auto.
  - f_equal; auto.
  - reflexivity.
  - f_equal. apply eval_map. eapply Forall_impl; [|exact H]. intros a Ha. apply Ha.
Qed.

Lemma holds_subst : forall P ml (pre rho : list (val Abs)),
  holds Abs I (pre ++ rho) (subst_prop ml (List.length pre) P) <->
  holds Abs I (pre ++ map (eval Abs I rho) ml) P.
Proof.
  induction P; intros ml pre rho; cbn [subst_prop holds].
  - rewrite !eval_subst. tauto.
  - split; intros H v Hv.
    + apply (IHP ml (v :: pre) rho). exact (H v Hv).
    + apply (IHP ml (v :: pre) rho). exact (H v Hv).
  - split; intros [v [Hv H]]; exists v; split; try exact Hv; apply (IHP ml (v :: pre) rho); exact H.
  - rewrite IHP1, IHP2. tauto.
  - rewrite IHP1, IHP2. tauto.
  - rewrite IHP1, IHP2. tauto.
  - tauto.
Qed.

Lemma value_subst : forall (rho : list (val Abs)) ml t,
  value Abs I rho (subst_term ml 0 t) = value Abs I (map (eval Abs I rho) ml) t.
Proof. intros rho ml t. unfold value. exact (f_equal _ (eval_subst t ml [] rho)). Qed.

Lemma holds_subst0 : forall (rho : list (val Abs)) ml P,
  holds Abs I rho (subst_prop ml 0 P) <-> holds Abs I (map (eval Abs I rho) ml) P.
Proof. intros rho ml P. exact (holds_subst P ml [] rho). Qed.

Lemma sat_subst : forall (rho : list (val Abs)) ml G,
  sat I rho (map (subst_prop ml 0) G) <-> sat I (map (eval Abs I rho) ml) G.
Proof.
  intros rho ml G. unfold sat. rewrite Forall_map.
  split; apply Forall_impl; intros P; apply holds_subst0.
Qed.

End Substitution.

(* ------------------------------------------------------------------------ *)
(* Instantiated states.                                                      *)

(* Summary region j is the caller's region fst (rbase rm j) at the generation
   offset snd (rbase rm j); summary pointer variable i is the caller's
   nth i pm. *)
Definition rbase (rm : list (region * generation)) (j : region) : region * generation := nth j rm (0%nat, 0%nat).

Definition inst_fp (ml : list term) (rm : list (region * generation)) (f : footprint) : footprint :=
  {| fp_region := fst (rbase rm (fp_region f)); fp_gen := (snd (rbase rm (fp_region f)) + fp_gen f)%nat;
     fp_lo := subst_term ml 0 (fp_lo f); fp_hi := subst_term ml 0 (fp_hi f) |}.

Definition inst_chunk ml rm (c : chunk) : chunk :=
  {| ch_fp := inst_fp ml rm (ch_fp c); ch_perm := ch_perm c; ch_state := ch_state c; ch_version := ch_version c |}.

Definition inst_release (rm : list (region * generation)) (t : release) : release :=
  {| rl_region := fst (rbase rm (rl_region t)); rl_form := rl_form t; rl_dealloc := rl_dealloc t;
     rl_owned := rl_owned t |}.

Definition inst_prov ml rm (pm : list pvar) (p : provenance) : provenance :=
  {| pv_ptr := nth (pv_ptr p) pm 0%nat; pv_region := fst (rbase rm (pv_region p));
     pv_gen := (snd (rbase rm (pv_region p)) + pv_gen p)%nat;
     pv_off := subst_term ml 0 (pv_off p); pv_lo := subst_term ml 0 (pv_lo p);
     pv_hi := subst_term ml 0 (pv_hi p); pv_stride := pv_stride p |}.

Definition inst_extent ml rm (x : extent) : extent :=
  {| ex_region := fst (rbase rm (ex_region x)); ex_leaves := subst_term ml 0 (ex_leaves x);
     ex_storage := ex_storage x |}.

Definition inst_guarded ml rm pm (g : guarded) : guarded :=
  {| gd_ptr := nth (gd_ptr g) pm 0%nat; gd_prov := inst_prov ml rm pm (gd_prov g);
     gd_chunks := map (inst_chunk ml rm) (gd_chunks g); gd_releases := map (inst_release rm) (gd_releases g);
     gd_extents := map (inst_extent ml rm) (gd_extents g) |}.

(* A stored leaf of a summary, its holder in the caller's region and its
   opener the caller's pointer (check_call.cpp instantiate; a summary's
   stored leaves are closed, check_summary.cpp stored_closed). *)
Definition inst_stored ml rm (pm : list pvar) (s : stored) : stored :=
  {| sd_holder := inst_chunk ml rm (sd_holder s);
     sd_opened := option_map (fun i => nth i pm 0%nat) (sd_opened s);
     sd_nullness := sd_nullness s; sd_owns := sd_owns s |}.

Definition inst_state ml rm pm (S : rstate) : rstate :=
  {| rs_chunks := map (inst_chunk ml rm) (rs_chunks S); rs_releases := map (inst_release rm) (rs_releases S);
     rs_guarded := map (inst_guarded ml rm pm) (rs_guarded S);
     rs_provs := map (inst_prov ml rm pm) (rs_provs S);
     rs_extents := map (inst_extent ml rm) (rs_extents S);
     rs_null := map (fun i => nth i pm 0%nat) (rs_null S);
     rs_stored := map (inst_stored ml rm pm) (rs_stored S) |}.

(* The callee's view of the caller's region interpretation and machine. *)
Definition rcompose (iota : rinterp) (rm : list (region * generation)) : rinterp :=
  fun j => (fst (iota (fst (rbase rm j))), (snd (iota (fst (rbase rm j))) + snd (rbase rm j))%nat).

Definition cview (M : machine) (pm : list pvar) : machine :=
  {| mc_ptr := fun i => mc_ptr M (nth i pm 0%nat); mc_mem := mc_mem M; mc_next := mc_next M |}.

(* Every region, and every pointer variable, a state names satisfies P. *)
Definition regions_in (P : region -> Prop) (S : rstate) : Prop :=
  Forall (fun c => P (fp_region (ch_fp c))) (rs_chunks S) /\
  Forall (fun t => P (rl_region t)) (rs_releases S) /\
  Forall (fun g => P (pv_region (gd_prov g)) /\ Forall (fun c => P (fp_region (ch_fp c))) (gd_chunks g) /\
                   Forall (fun t => P (rl_region t)) (gd_releases g) /\
                   Forall (fun x => P (ex_region x)) (gd_extents g)) (rs_guarded S) /\
  Forall (fun p => P (pv_region p)) (rs_provs S) /\ Forall (fun x => P (ex_region x)) (rs_extents S).

Definition ptrs_in (P : pvar -> Prop) (S : rstate) : Prop :=
  Forall (fun p => P (pv_ptr p)) (rs_provs S) /\ Forall P (rs_null S) /\
  Forall (fun g => P (gd_ptr g)) (rs_guarded S).

(* A guarded resource's provenance is of its own pointer (well-formed). *)
Definition guarded_wf (S : rstate) : Prop := Forall (fun g => pv_ptr (gd_prov g) = gd_ptr g) (rs_guarded S).

Lemma regions_in_impl : forall (P Q : region -> Prop) S, (forall r, P r -> Q r) -> regions_in P S -> regions_in Q S.
Proof.
  intros P Q S H (Rc & Rr & Rg & Rp & Rx). split; [|split; [|split; [|split]]].
  - eapply Forall_impl; [|exact Rc]. intros c. apply H.
  - eapply Forall_impl; [|exact Rr]. intros t. apply H.
  - eapply Forall_impl; [|exact Rg]. intros g (A & B & C & D). split; [apply H, A|]. split; [|split].
    + eapply Forall_impl; [|exact B]. intros c. apply H.
    + eapply Forall_impl; [|exact C]. intros t. apply H.
    + eapply Forall_impl; [|exact D]. intros x. apply H.
  - eapply Forall_impl; [|exact Rp]. intros p. apply H.
  - eapply Forall_impl; [|exact Rx]. intros x. apply H.
Qed.

Lemma ptrs_in_impl : forall (P Q : pvar -> Prop) S, (forall p, P p -> Q p) -> ptrs_in P S -> ptrs_in Q S.
Proof.
  intros P Q S H (Pp & Pn & Pg). split; [|split].
  - eapply Forall_impl; [|exact Pp]. intros p. apply H.
  - eapply Forall_impl; [|exact Pn]. exact H.
  - eapply Forall_impl; [|exact Pg]. intros g. apply H.
Qed.

Lemma machine_ok_cview : forall M pm, machine_ok (cview M pm) <-> machine_ok M.
Proof. intros M pm. unfold machine_ok, cview. cbn [mc_mem mc_next]. tauto. Qed.

(* ------------------------------------------------------------------------ *)
(* Validity reads only what a state mentions.                                *)

Lemma open_chunks_ext : forall M M' gs, Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) gs ->
  open_chunks M' gs = open_chunks M gs.
Proof.
  intros M M' gs H. induction H as [|g gs Hg _ IH]; cbn [open_chunks flat_map]; [reflexivity|].
  unfold open_chunks in IH. rewrite IH. unfold is_open. rewrite Hg. reflexivity.
Qed.

Lemma open_releases_ext : forall M M' gs, Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) gs ->
  open_releases M' gs = open_releases M gs.
Proof.
  intros M M' gs H. induction H as [|g gs Hg _ IH]; cbn [open_releases flat_map]; [reflexivity|].
  unfold open_releases in IH. rewrite IH. unfold is_open. rewrite Hg. reflexivity.
Qed.

Section Extension.
Context {Abs : Type} (I : interp Abs).

Lemma eff_chunks_ext : forall iota iota' (rho : list (val Abs)) M M' S,
  regions_in (fun r => iota' r = iota r) S ->
  Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded S) ->
  eff_chunks I iota' rho M' S = eff_chunks I iota rho M S.
Proof.
  intros iota iota' rho M M' S (Rc & _ & Rg & _) Pg. unfold eff_chunks. rewrite (open_chunks_ext M M' _ Pg).
  apply map_ext_in. intros c Hc.
  assert (E : iota' (fp_region (ch_fp c)) = iota (fp_region (ch_fp c))).
  { apply in_app_iff in Hc as [Hc|Hc].
    - rewrite Forall_forall in Rc. exact (Rc c Hc).
    - destruct (in_open_chunks _ _ _ Hc) as (g & Hg & _ & Hcg). rewrite Forall_forall in Rg.
      destruct (Rg g Hg) as (_ & Gc & _). rewrite Forall_forall in Gc. exact (Gc c Hcg). }
  unfold ichunk. rewrite E. reflexivity.
Qed.

Lemma eff_tokens_ext : forall iota iota' M M' S,
  regions_in (fun r => iota' r = iota r) S ->
  Forall (fun g => mc_ptr M' (gd_ptr g) = mc_ptr M (gd_ptr g)) (rs_guarded S) ->
  eff_tokens iota' M' S = eff_tokens iota M S.
Proof.
  intros iota iota' M M' S (_ & Rr & Rg & _) Pg. unfold eff_tokens. rewrite (open_releases_ext M M' _ Pg).
  apply map_ext_in. intros t Ht.
  assert (E : iota' (rl_region t) = iota (rl_region t)).
  { apply in_app_iff in Ht as [Ht|Ht].
    - rewrite Forall_forall in Rr. exact (Rr t Ht).
    - destruct (in_open_releases _ _ _ Ht) as (g & Hg & _ & Htg). rewrite Forall_forall in Rg.
      destruct (Rg g Hg) as (_ & _ & Gr & _). rewrite Forall_forall in Gr. exact (Gr t Htg). }
  unfold itoken. rewrite E. reflexivity.
Qed.

Lemma prov_holds_ext : forall iota iota' (rho : list (val Abs)) M M' p,
  iota' (pv_region p) = iota (pv_region p) -> mc_ptr M' (pv_ptr p) = mc_ptr M (pv_ptr p) ->
  prov_holds I iota rho M p -> prov_holds I iota' rho M' p.
Proof. intros iota iota' rho M M' p Er Ep H. unfold prov_holds in *. rewrite Er, Ep. exact H. Qed.

Lemma extent_holds_ext : forall iota iota' (rho : list (val Abs)) M M' x,
  iota' (ex_region x) = iota (ex_region x) -> mem_keeps (mc_mem M) (mc_mem M') ->
  extent_holds I iota rho M x -> extent_holds I iota' rho M' x.
Proof.
  intros iota iota' rho M M' x Er K (a & Ha & Sz & St). unfold extent_holds. rewrite Er.
  destruct (K _ _ Ha) as (a' & Ha' & S' & T' & _). exists a'. split; [exact Ha'|]. split; congruence.
Qed.

Lemma facts_hold_ext : forall iota iota' (rho : list (val Abs)) M M' S,
  regions_in (fun r => iota' r = iota r) S -> ptrs_in (fun p => mc_ptr M' p = mc_ptr M p) S ->
  mem_keeps (mc_mem M) (mc_mem M') ->
  facts_hold I iota rho M S -> facts_hold I iota' rho M' S.
Proof.
  intros iota iota' rho M M' S (_ & _ & Rg & Rp & Rx) (Pp & Pn & Pg) K (FP & FX & FN & FG).
  split; [|split; [|split]].
  - apply Forall_forall. intros p Hp. rewrite Forall_forall in FP, Rp, Pp.
    exact (prov_holds_ext iota iota' rho M M' p (Rp p Hp) (Pp p Hp) (FP p Hp)).
  - apply Forall_forall. intros x Hx. rewrite Forall_forall in FX, Rx.
    exact (extent_holds_ext iota iota' rho M M' x (Rx x Hx) K (FX x Hx)).
  - apply Forall_forall. intros q Hq. rewrite Forall_forall in FN, Pn. unfold null_holds.
    rewrite (Pn q Hq). exact (FN q Hq).
  - apply Forall_forall. intros g Hg. rewrite Forall_forall in FG, Rg, Pg.
    destruct (FG g Hg) as [Eq Open]. destruct (Rg g Hg) as (Rv & _ & _ & Rx').
    assert (O : is_open M' g = is_open M g) by (unfold is_open; rewrite (Pg g Hg); reflexivity).
    split; [exact Eq|]. intros Op. rewrite O in Op. destruct (Open Op) as [Pv Xs]. split.
    + apply (prov_holds_ext iota iota' rho M M' _ Rv); [rewrite Eq; exact (Pg g Hg)|exact Pv].
    + rewrite Forall_forall in Xs, Rx' |- *. intros x Hx.
      exact (extent_holds_ext iota iota' rho M M' x (Rx' x Hx) K (Xs x Hx)).
Qed.

(* A state is valid under another interpretation and machine that agree with
   the first on what the state mentions, over the same memory. *)
Theorem valid_in_ext : forall iota iota' (rho : list (val Abs)) M M' S F,
  regions_in (fun r => iota' r = iota r) S -> ptrs_in (fun p => mc_ptr M' p = mc_ptr M p) S ->
  mc_mem M' = mc_mem M -> valid_in I iota rho M S F -> valid_in I iota' rho M' S F.
Proof.
  intros iota iota' rho M M' S F Rs Ps Em [V Fh]. split.
  - rewrite (eff_chunks_ext iota iota' rho M M' S Rs (proj2 (proj2 Ps))).
    rewrite (eff_tokens_ext iota iota' M M' S Rs (proj2 (proj2 Ps))), Em. exact V.
  - apply (facts_hold_ext iota iota' rho M M' S Rs Ps); [rewrite Em; apply mem_keeps_refl|exact Fh].
Qed.

(* ------------------------------------------------------------------------ *)
(* An instantiated state read in the caller is the summary's state read in  *)
(* the callee's view.                                                        *)

Lemma ichunk_inst : forall iota (rho : list (val Abs)) ml rm c,
  ichunk I iota rho (inst_chunk ml rm c) = ichunk I (rcompose iota rm) (map (eval Abs I rho) ml) c.
Proof.
  intros iota rho ml rm c. unfold ichunk, inst_chunk, inst_fp, rcompose.
  cbn [ch_fp fp_region fp_gen fp_lo fp_hi ch_perm ch_state fst snd].
  rewrite !value_subst. f_equal. lia.
Qed.

Lemma open_chunks_inst : forall M ml rm pm gs,
  open_chunks M (map (inst_guarded ml rm pm) gs) = map (inst_chunk ml rm) (open_chunks (cview M pm) gs).
Proof.
  intros M ml rm pm gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_chunks flat_map] in *. unfold open_chunks in IH. rewrite IH, map_app.
  change (is_open M (inst_guarded ml rm pm g)) with (is_open (cview M pm) g).
  destruct (is_open (cview M pm) g); reflexivity.
Qed.

Lemma open_releases_inst : forall M ml rm pm gs,
  open_releases M (map (inst_guarded ml rm pm) gs) = map (inst_release rm) (open_releases (cview M pm) gs).
Proof.
  intros M ml rm pm gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_releases flat_map] in *. unfold open_releases in IH. rewrite IH, map_app.
  change (is_open M (inst_guarded ml rm pm g)) with (is_open (cview M pm) g).
  destruct (is_open (cview M pm) g); reflexivity.
Qed.

Lemma eff_chunks_inst : forall iota (rho : list (val Abs)) M ml rm pm S,
  eff_chunks I iota rho M (inst_state ml rm pm S) =
  eff_chunks I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) S.
Proof.
  intros. unfold eff_chunks. cbn [inst_state rs_chunks rs_guarded].
  rewrite open_chunks_inst, <- map_app, map_map. apply map_ext. intros c. apply ichunk_inst.
Qed.

Lemma eff_tokens_inst : forall iota M ml rm pm S,
  eff_tokens iota M (inst_state ml rm pm S) = eff_tokens (rcompose iota rm) (cview M pm) S.
Proof.
  intros. unfold eff_tokens. cbn [inst_state rs_releases rs_guarded].
  rewrite open_releases_inst, <- map_app, map_map. apply map_ext. intros t. reflexivity.
Qed.

Lemma prov_holds_inst : forall iota (rho : list (val Abs)) M ml rm pm p,
  prov_holds I iota rho M (inst_prov ml rm pm p) <->
  prov_holds I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) p.
Proof.
  intros. unfold prov_holds, inst_prov, rcompose, cview.
  cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride mc_ptr fst snd].
  rewrite !value_subst, Nat.add_assoc. tauto.
Qed.

Lemma extent_holds_inst : forall iota (rho : list (val Abs)) M ml rm pm x,
  extent_holds I iota rho M (inst_extent ml rm x) <->
  extent_holds I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) x.
Proof.
  intros. unfold extent_holds, inst_extent, rcompose, cview.
  cbn [ex_region ex_leaves ex_storage mc_mem fst snd]. rewrite value_subst. tauto.
Qed.

Lemma extents_inst : forall iota (rho : list (val Abs)) M ml rm pm xs,
  Forall (extent_holds I iota rho M) (map (inst_extent ml rm) xs) <->
  Forall (extent_holds I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm)) xs.
Proof.
  intros. rewrite Forall_map. split; apply Forall_impl; intros x; apply (extent_holds_inst iota rho M ml rm pm x).
Qed.

Lemma facts_hold_inst_to : forall iota (rho : list (val Abs)) M ml rm pm S,
  facts_hold I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) S ->
  facts_hold I iota rho M (inst_state ml rm pm S).
Proof.
  intros iota rho M ml rm pm S (FP & FX & FN & FG). unfold facts_hold. cbn [inst_state rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [|split]].
  - rewrite Forall_map. eapply Forall_impl; [|exact FP]. intros p. apply prov_holds_inst.
  - apply (proj2 (extents_inst iota rho M ml rm pm _)). exact FX.
  - rewrite Forall_map. eapply Forall_impl; [|exact FN]. intros q H. exact H.
  - rewrite Forall_map. eapply Forall_impl; [|exact FG]. intros g [Eq Open].
    unfold guard_holds, inst_guarded. cbn [gd_prov gd_ptr gd_extents inst_prov pv_ptr]. split; [rewrite Eq; reflexivity|].
    intros O. destruct (Open O) as [Pv Xs]. split; [apply prov_holds_inst, Pv|apply (proj2 (extents_inst iota rho M ml rm pm _)), Xs].
Qed.

Lemma facts_hold_inst_from : forall iota (rho : list (val Abs)) M ml rm pm S, guarded_wf S ->
  facts_hold I iota rho M (inst_state ml rm pm S) ->
  facts_hold I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) S.
Proof.
  intros iota rho M ml rm pm S W (FP & FX & FN & FG). unfold facts_hold in *.
  cbn [inst_state rs_provs rs_extents rs_null rs_guarded] in FP, FX, FN, FG.
  split; [|split; [|split]].
  - rewrite Forall_map in FP. eapply Forall_impl; [|exact FP]. intros p. apply prov_holds_inst.
  - apply (proj1 (extents_inst iota rho M ml rm pm _)). exact FX.
  - rewrite Forall_map in FN. eapply Forall_impl; [|exact FN]. intros q H. exact H.
  - rewrite Forall_map in FG. apply Forall_forall. intros g Hg. unfold guarded_wf in W. rewrite Forall_forall in FG, W.
    destruct (FG g Hg) as [_ Open]. split; [exact (W g Hg)|]. intros O.
    destruct (Open O) as [Pv Xs]. split; [apply (proj1 (prov_holds_inst iota rho M ml rm pm _)), Pv|apply (proj1 (extents_inst iota rho M ml rm pm _)), Xs].
Qed.

(* The summary's state valid in the callee's view gives the instantiated
   state valid in the caller (an outcome handed back). *)
Theorem inst_valid_to : forall iota (rho : list (val Abs)) M ml rm pm S F,
  valid_in I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) S F ->
  valid_in I iota rho M (inst_state ml rm pm S) F.
Proof.
  intros iota rho M ml rm pm S F [V Fh]. split.
  - rewrite eff_chunks_inst, eff_tokens_inst. exact V.
  - apply facts_hold_inst_to. exact Fh.
Qed.

(* The instantiated state valid in the caller gives the summary's state
   valid in the callee's view (a precondition handed over). *)
Theorem inst_valid_from : forall iota (rho : list (val Abs)) M ml rm pm S F, guarded_wf S ->
  valid_in I iota rho M (inst_state ml rm pm S) F ->
  valid_in I (rcompose iota rm) (map (eval Abs I rho) ml) (cview M pm) S F.
Proof.
  intros iota rho M ml rm pm S F W [V Fh]. split.
  - rewrite <- (eff_chunks_inst iota rho M ml rm pm S), <- (eff_tokens_inst iota M ml rm pm S). exact V.
  - apply facts_hold_inst_from; assumption.
Qed.

End Extension.
