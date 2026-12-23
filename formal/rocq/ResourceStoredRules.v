(* Every rule, ghost step and edge of the resource calculus over states that
   hold stored leaves (docs/SPEC.md MEM-016, MEM-018, MEM-070, MEM-071).

   ResourceStored gives the stored leaves their meaning (valid_s): their
   holders and the storage they own are held next to the caller's frame. Here
   the rules of the base calculus (ResourceJudgment.rule and ghost_rule), whose
   soundness is over ResourceValid.valid_in, are lifted to it, so that a
   function may mix them with Store, ReadStored, Close, Weaken and Unhold:

   - rule_sound_s, soundness of a rule with contents (rule_sound_c) with
     valid_s in place of valid_in;
   - base_rule_sound_s: a base rule is sound where the operation leaves the
     stored leaves alone (stored_apart): it renames no variable a holder's
     bounds mention, writes no pointer a stored leaf is open with, and binds
     no region of a holder. These are the parts of the checker's tests that
     look at the stored leaves (check_state.cpp state_mentions,
     overwrite_pointer);
   - stored_rules_sound_s and owned_rules_sound_s: the stored-pointer rules;
   - ghost_rule_s, the ghost steps of both kinds, with their soundness and
     what they do to the contents of versions (ghosts_s_sound,
     ghosts_s_contents);
   - edge_proof_sound_s: ghost steps and arrival, which compares the stored
     leaves too, as a list up to order (check_state.cpp same_linear). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceAccessSound ResourceGhostSound
  ResourceLocalSound ResourceCertificateCoverage ResourceComposition ResourceContents ResourceContentsSound
  ResourceCall ResourceExit ResourceErasure ResourceStored ResourceStoredOwned.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* What a base operation leaves alone.                                       *)

(* state_mentions, for the stored leaves. *)
Definition holders_mention (R : rstate) (x : nat) : bool :=
  existsb (fun s => chunk_mentions x (sd_holder s)) (rs_stored R).

(* A region of a stored leaf's holder. *)
Definition stored_region (R : rstate) (r : region) : Prop :=
  exists s, In s (rs_stored R) /\ fp_region (ch_fp (sd_holder s)) = r.

Lemma stored_free_region : forall R r, stored_free R r -> ~ stored_region R r.
Proof. intros R r Fr (s & Hs & E). exact (Fr s Hs E). Qed.

Definition stored_apart (R : rstate) (op : operation) : Prop :=
  match op with
  | OAssign _ _ s | ORead _ s _ _ _ => holders_mention R s = false
  | OAcquire res r _ _ _ _ _ _ => stored_free R r /\ unopened R res
  | OCopy res src => res = src \/ unopened R res
  | OBegin res _ _ _ _ _ | OReadPointer res _ _ | OLaunder res _ _ _ | OOffset res _ _ | OMember res _ _ _ _
  | ONull res => unopened R res
  | OAssume granted _ => rs_stored granted = []
  | _ => True
  end.

(* The stored leaves a base rule leaves: the same, their holders renamed with
   the state where the operation renames one. *)
Definition stored_after (R : rstate) (op : operation) : list stored :=
  match op with
  | OAssign t _ s | ORead t s _ _ _ => map (rename_stored [(t, s)]) (rs_stored R)
  | OAssume granted _ => rs_stored R ++ rs_stored granted
  | _ => rs_stored R
  end.

Lemma rule_stored_after : forall tbl G R op ow outs e s,
  rule tbl G R op ow outs -> out_for outs e = Some s -> rs_stored (ns_resources s) = stored_after R op.
Proof.
  intros tbl G R op ow outs e s H Hs.
  destruct H; cbn [out_for] in Hs; destruct e; cbn [edge_kind_eqb] in Hs; try discriminate Hs;
    injection Hs as <-; cbn [ns_resources nstate stored_after]; try reflexivity.
  unfold acquired. destruct mn; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
Section Rules.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* The stored leaves read by f in one state and by g in another hold the same
   chunks and authorities, where f and g give each holder the same concrete
   chunk and each leaf the same pointer. *)
Lemma stored_ok_maps : forall (f g : stored -> stored) iota rho M iota' rho' M' ss cs ts,
  stored_ok I iota rho M (map f ss) cs ts ->
  (forall s, In s ss -> ichunk I iota' rho' (sd_holder (g s)) = ichunk I iota rho (sd_holder (f s))) ->
  (forall s v hc ht, In s ss -> holds_ptr M (f s) v hc ht -> holds_ptr M' (g s) v hc ht) ->
  (forall c, In c cs -> cc_state c = Initialized -> forall i, cc_lo c <= i < cc_hi c ->
     forall a, mc_mem M (cc_block c) = Some a ->
     exists a', mc_mem M' (cc_block c) = Some a' /\ lf_value (al_leaf a' i) = lf_value (al_leaf a i)) ->
  stored_ok I iota' rho' M' (map g ss) cs ts.
Proof.
  intros f g iota rho M iota' rho' M' ss. induction ss as [|s ss IH]; intros cs ts H Hh Hp Hk.
  - exact H.
  - cbn [map stored_ok] in H |- *. destruct H as (v & hc & ht & cs' & ts' & Ha & Hq & Hs & -> & ->).
    exists v, hc, ht, cs', ts'. rewrite (Hh s (or_introl eq_refl)). split.
    + destruct Ha as (W & St & Ne & a & Hb & Hv).
      destruct (Hk (ichunk I iota rho (sd_holder (f s))) (or_introl eq_refl) St
                  (cc_lo (ichunk I iota rho (sd_holder (f s)))) ltac:(lia) a Hb) as (a' & Hb' & Hv').
      split; [exact W|]. split; [exact St|]. split; [exact Ne|]. exists a'. split; [exact Hb'|].
      rewrite Hv'. exact Hv.
    + split; [exact (Hp s v hc ht (or_introl eq_refl) Hq)|]. split; [|split; reflexivity].
      apply (IH cs' ts' Hs).
      * intros s' Hs'. exact (Hh s' (or_intror Hs')).
      * intros s' v' hc' ht' Hs'. exact (Hp s' v' hc' ht' (or_intror Hs')).
      * intros c Hc. apply Hk. right. apply in_or_app. right. exact Hc.
Qed.

(* The same with values_kept given for every frame that contains them. *)
Lemma sframe_keeps_stored : forall cs ts F mem mem', frame_keeps (sframe cs ts F) mem mem' ->
  forall c, In c cs -> cc_state c = Initialized -> forall i, cc_lo c <= i < cc_hi c ->
    forall a, mem (cc_block c) = Some a ->
    exists a', mem' (cc_block c) = Some a' /\ lf_value (al_leaf a' i) = lf_value (al_leaf a i).
Proof.
  intros cs ts F mem mem' H c Hc. apply H. cbn [sframe fr_chunks]. apply in_or_app. left. exact Hc.
Qed.

Lemma sframe_keeps_frame : forall cs ts F mem mem', frame_keeps (sframe cs ts F) mem mem' -> frame_keeps F mem mem'.
Proof.
  intros cs ts F mem mem'. apply frame_keeps_sub. intros c Hc. cbn [sframe fr_chunks]. apply in_or_app. right. exact Hc.
Qed.

(* A state that holds no stored leaf means what it meant without them. *)
Lemma sframe_nil : forall F, sframe [] [] F = F.
Proof. intros [cs ts]. reflexivity. Qed.

Theorem valid_s_none : forall iota rho M R F, rs_stored R = [] ->
  (valid_s I iota rho M R F <-> valid_in I iota rho M R F).
Proof.
  intros iota rho M R F E. unfold valid_s. rewrite E. split.
  - intros (cs & ts & H & V). cbn [stored_ok] in H. destruct H as [-> ->]. rewrite sframe_nil in V. exact V.
  - intros V. exists [], []. split; [cbn [stored_ok]; split; reflexivity|]. rewrite sframe_nil. exact V.
Qed.

(* ------------------------------------------------------------------------ *)
(* Soundness of a rule over states with stored leaves, with contents.        *)

Definition rule_sound_s (tbl : list (version * lvar)) (keep : region -> Prop) (G : list prop) (R : rstate)
    (op : operation) (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_s I iota rho M R F -> contents_ok I tbl iota rho M R -> sat I rho G ->
    owed_all I rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' -> stores_named tbl rho M op M' ->
      mem_keeps (mc_mem M) (mc_mem M') /\ frame_keeps F (mc_mem M) (mc_mem M') /\
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_s I iota' rho' M' (ns_resources s) F /\
          contents_ok I tbl iota' rho' M' (ns_resources s).

(* rule_sound_s at one valuation. What a call's callee gives at the arguments
   of one step, and what evidence gives at one valuation, make this and not the
   statement at every valuation (ResourceCheckTyped). *)
Definition sound_at (tbl : list (version * lvar)) (keep : region -> Prop) (G : list prop) (R : rstate)
    (op : operation) (ow : list (option prop)) (outs : list (edge_kind * node_state)) (rho : list (val Abs)) : Prop :=
  forall iota M F,
    machine_ok M -> valid_s I iota rho M R F -> contents_ok I tbl iota rho M R -> sat I rho G ->
    owed_all I rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' -> stores_named tbl rho M op M' ->
      mem_keeps (mc_mem M) (mc_mem M') /\ frame_keeps F (mc_mem M) (mc_mem M') /\
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_s I iota' rho' M' (ns_resources s) F /\
          contents_ok I tbl iota' rho' M' (ns_resources s).

Lemma rule_sound_s_iff_at : forall tbl keep G R op ow outs,
  rule_sound_s tbl keep G R op ow outs <-> forall rho, sound_at tbl keep G R op ow outs rho.
Proof.
  intros tbl keep G R op ow outs. split; intros H.
  - intros rho iota M F. exact (H iota rho M F).
  - intros iota rho M F. exact (H rho iota M F).
Qed.

Lemma sound_at_mono : forall tbl (keep keep' : region -> Prop) G R op ow outs rho, (forall r, keep' r -> keep r) ->
  sound_at tbl keep G R op ow outs rho -> sound_at tbl keep' G R op ow outs rho.
Proof.
  intros tbl keep keep' G R op ow outs rho Sub H iota M F Ok V Cn SG OW. destruct (H iota M F Ok V Cn SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St Sn. destruct (N e rho' M' St Sn) as (K & Fk & s & Hs & S1 & O1 & iota' & Kp & V1 & C1).
  split; [exact K|]. split; [exact Fk|]. exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (Sub r Hr))|split; [exact V1|exact C1]].
Qed.

Lemma rule_sound_s_mono : forall tbl (keep keep' : region -> Prop) G R op ow outs, (forall r, keep' r -> keep r) ->
  rule_sound_s tbl keep G R op ow outs -> rule_sound_s tbl keep' G R op ow outs.
Proof.
  intros tbl keep keep' G R op ow outs Sub H. apply rule_sound_s_iff_at. intros rho.
  exact (sound_at_mono tbl keep keep' G R op ow outs rho Sub (proj1 (rule_sound_s_iff_at _ _ _ _ _ _ _) H rho)).
Qed.

(* Two states of the same linear atoms and stored leaves, in any order, the
   facts of the second among those of the first: what holds of the first holds
   of the second. *)
Definition same_state (A B : rstate) : Prop :=
  same_linear A B /\ facts_within B A /\ Permutation (rs_stored A) (rs_stored B).

Lemma rs_union_swap : forall A B, same_state (rs_union A B) (rs_union B A).
Proof.
  intros A B.
  assert (Inc : forall (T : Type) (xs ys : list T), incl (ys ++ xs) (xs ++ ys)).
  { intros T xs ys x Hx. apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx|Hx]; [right|left]; exact Hx. }
  split; [|split; [|apply Permutation_app_comm]].
  - split; [apply Permutation_app_comm|split; apply Permutation_app_comm].
  - split; [apply Inc|split; apply Inc].
Qed.

(* A rule that leaves the same states in another order is as sound. *)
Lemma sound_at_reorder : forall tbl keep G R op ow outs outs' rho,
  (forall e s, out_for outs e = Some s -> exists s', out_for outs' e = Some s' /\
     ns_context s' = ns_context s /\ same_state (ns_resources s) (ns_resources s')) ->
  sound_at tbl keep G R op ow outs rho -> sound_at tbl keep G R op ow outs' rho.
Proof.
  intros tbl keep G R op ow outs outs' rho Re H iota M F Ok V Cn SG OW.
  destruct (H iota M F Ok V Cn SG OW) as [D N]. split; [exact D|].
  intros e rho' M' St Sn. destruct (N e rho' M' St Sn) as (K & Fk & s & Hs & S1 & O1 & iota' & Kp & V1 & C1).
  split; [exact K|]. split; [exact Fk|].
  destruct (Re e s Hs) as (s' & Hs' & Ec & Same & Within & Ps). exists s'. split; [exact Hs'|].
  split; [rewrite Ec; exact S1|]. split; [exact O1|]. exists iota'. split; [exact Kp|]. split.
  - exact (stored_arrive I iota' rho' M' _ _ F Same Within Ps V1).
  - exact (arrive_contents I tbl iota' rho' M' _ _ Same C1).
Qed.

(* Soundness without the hypothesis on named stores is the stronger one. *)
Lemma stored_sound_s : forall tbl keep G R op ow outs,
  stored_sound I call_defined call_step tbl keep G R op ow outs -> rule_sound_s tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow outs H iota rho M F Ok V Cn SG OW. destruct (H iota rho M F Ok V Cn SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St _. exact (N e rho' M' St).
Qed.

Lemma step_rho_same : forall rho M op e rho' M', step I call_step rho M op e rho' M' -> op_writes op = [] -> rho' = rho.
Proof.
  intros rho M op e rho' M' St H. destruct St; cbn [op_writes] in H; try reflexivity; try discriminate H;
    apply app_eq_nil in H as [-> ->]; cbn [save_all assign_all]; try reflexivity; destruct vs; reflexivity.
Qed.

(* The bounds of a holder read after the step what they read before. *)
Lemma holder_after : forall R iota rho M op e rho' M' s, step I call_step rho M op e rho' M' ->
  stored_apart R op -> In s (rs_stored R) -> ~ is_call op ->
  match op with
  | OAssign t _ x | ORead t x _ _ _ =>
      t <> x -> ichunk I iota rho' (sd_holder (rename_stored [(t, x)] s)) = ichunk I iota rho (sd_holder s)
  | _ => ichunk I iota rho' (sd_holder s) = ichunk I iota rho (sd_holder s)
  end.
Proof.
  intros R iota rho M op e rho' M' s St Ap Hs Nc.
  assert (Q : forall x, holders_mention R x = false -> chunk_mentions x (sd_holder s) = false).
  { intros x Hx. destruct (chunk_mentions x (sd_holder s)) eqn:E; [|reflexivity]. unfold holders_mention in Hx.
    rewrite (existsb_in _ (fun s0 => chunk_mentions x (sd_holder s0)) _ _ Hs E) in Hx. discriminate Hx. }
  destruct op; try (exfalso; exact (Nc Logic.I));
    try (rewrite (step_rho_same rho M _ e rho' M' St eq_refl); reflexivity); cbn [stored_apart] in Ap;
    intros Ne; inversion St; subst; cbn [rename_stored sd_holder]; apply ichunk_rename;
    apply agree_rebind; [exact Ne|exact (Q _ Ap)|exact Ne|exact (Q _ Ap)].
Qed.

(* The pointers stored leaves are open with keep their values. *)
Lemma opener_after : forall R rho M op e rho' M' s q, step I call_step rho M op e rho' M' ->
  stored_apart R op -> In s (rs_stored R) -> sd_opened s = Some q -> ~ is_call op ->
  (forall t p lf r v, op <> OReadStored t p lf r v) -> mc_ptr M' q = mc_ptr M q.
Proof.
  intros R rho M op e rho' M' s q St Ap Hs Eq Nc Nr.
  assert (O : forall res, unopened R res -> op_pwrites op = [res] -> mc_ptr M' q = mc_ptr M q).
  { intros res U E. apply (step_ptr_frame I call_step rho M op e rho' M' St). rewrite E.
    intros [<-|[]]. exact (U s Hs Eq). }
  destruct op; try (exfalso; exact (Nc Logic.I)); cbn [stored_apart] in Ap;
    try (apply (step_ptr_frame I call_step rho M _ e rho' M' St); intros []; fail);
    try (exact (O _ Ap eq_refl)); try (exact (O _ (proj2 Ap) eq_refl)).
  - destruct Ap as [->|U]; [|exact (O _ U eq_refl)].
    inversion St; subst. cbn [set_ptr mc_ptr].
    match goal with |- context [Nat.eqb q ?x] => destruct (Nat.eqb_spec q x) as [->|_] end; reflexivity.
  - exfalso. eapply Nr. reflexivity.
Qed.

Lemma rule_not_stored_read : forall tbl G R op ow outs, rule tbl G R op ow outs ->
  ~ is_call op /\ forall t p lf r v, op <> OReadStored t p lf r v.
Proof. intros tbl G R op ow outs H. destruct H; (split; [intros C; exact C|discriminate]). Qed.

Lemma rule_targets_apart : forall tbl G R op ow outs, rule tbl G R op ow outs ->
  match op with OAssign t _ x | ORead t x _ _ _ => t <> x | _ => True end.
Proof. intros tbl G R op ow outs H. destruct H; try exact Logic.I; assumption. Qed.

(* Every rule of the base calculus (MEM-016 with MEM-062) from a state that
   holds stored leaves the operation leaves alone. *)
Theorem base_rule_sound_s : forall tbl (keep : region -> Prop) G R op ow outs,
  rule tbl G R op ow outs -> stored_apart R op ->
  (forall granted boundary, op = OAssume granted boundary ->
     boundary_keeps I (fun r => (keep r \/ stored_region R r) \/ region_held R r) R granted) ->
  (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> ~ keep r) ->
  rule_sound_s tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow outs H Ap B A iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  assert (A' : forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> ~ (keep r \/ stored_region R r)).
  { intros res r st f d n s mn E [K|K]; [exact (A res r st f d n s mn E K)|].
    rewrite E in Ap. cbn [stored_apart] in Ap. exact (stored_free_region R r (proj1 Ap) K). }
  destruct (rules_sound_c I call_defined call_step tbl (fun r => keep r \/ stored_region R r) G R op ow outs H B A'
              iota rho M (sframe cs ts F) Ok V Cn SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St Sn.
  destruct (N e rho' M' St Sn) as (K & Fk & s & Hs & S1 & O1 & iota' & Kp & V1 & C1).
  split; [exact K|]. split; [exact (sframe_keeps_frame cs ts F _ _ Fk)|].
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (or_introl Hr))|]. split; [|exact C1].
  exists cs, ts. split; [|exact V1].
  rewrite (rule_stored_after tbl G R op ow outs e s H Hs).
  destruct (rule_not_stored_read tbl G R op ow outs H) as [Nc Nr].
  pose proof (rule_targets_apart tbl G R op ow outs H) as Ne.
  assert (Ho : forall s0 c, In s0 (rs_stored R) -> fp_region (ch_fp c) = fp_region (ch_fp (sd_holder s0)) ->
                 forall rho0, ichunk I iota' rho0 c = ichunk I iota rho0 c).
  { intros s0 c Hs0 Ec rho0. unfold ichunk. rewrite (Kp (fp_region (ch_fp c))); [reflexivity|].
    right. exists s0. split; [exact Hs0|symmetry; exact Ec]. }
  assert (Pt : forall s0 v0 hc ht, In s0 (rs_stored R) -> holds_ptr M s0 v0 hc ht -> holds_ptr M' s0 v0 hc ht).
  { intros s0 v0 hc ht Hs0 Hp. apply (holds_ptr_keep M M' s0 v0 hc ht Hp); [|exact K].
    intros q Eq. exact (opener_after R rho M op e rho' M' s0 q St Ap Hs0 Eq Nc Nr). }
  assert (Base : (forall s0, In s0 (rs_stored R) ->
                    ichunk I iota rho' (sd_holder s0) = ichunk I iota rho (sd_holder s0)) ->
                 stored_ok I iota' rho' M' (rs_stored R) cs ts).
  { intros Hh. apply (stored_ok_keep I iota rho M iota' rho' M' (rs_stored R) cs ts So).
    - intros s0 Hs0. rewrite (Ho s0 (sd_holder s0) Hs0 eq_refl). exact (Hh s0 Hs0).
    - intros s0 q Hs0 Eq. exact (opener_after R rho M op e rho' M' s0 q St Ap Hs0 Eq Nc Nr).
    - exact K.
    - exact (sframe_keeps_stored cs ts F _ _ Fk). }
  assert (Ren : forall t x, (forall s0, In s0 (rs_stored R) ->
                    ichunk I iota rho' (sd_holder (rename_stored [(t, x)] s0)) = ichunk I iota rho (sd_holder s0)) ->
                 stored_ok I iota' rho' M' (map (rename_stored [(t, x)]) (rs_stored R)) cs ts).
  { intros t x Hh. apply (stored_ok_maps (fun s0 => s0) (rename_stored [(t, x)]) iota rho M iota' rho' M').
    - rewrite map_id. exact So.
    - intros s0 Hs0. rewrite (Ho s0 (sd_holder (rename_stored [(t, x)] s0)) Hs0 eq_refl). exact (Hh s0 Hs0).
    - intros s0 v0 hc ht Hs0 Hp. exact (Pt s0 v0 hc ht Hs0 Hp).
    - exact (sframe_keeps_stored cs ts F _ _ Fk). }
  assert (Hh := fun s0 Hs0 => holder_after R iota rho M op e rho' M' s0 St Ap Hs0 Nc).
  destruct op; cbn [stored_after];
    try (apply Base; exact Hh);
    try (apply Ren; intros s0 Hs0; exact (Hh s0 Hs0 Ne)).
  cbn [stored_apart] in Ap. rewrite Ap, app_nil_r. apply Base. exact Hh.
Qed.

(* The rules of Store and of ReadStored, over the same states. *)
Theorem stored_rules_sound_s : forall tbl (keep : region -> Prop) G R op ow outs, stored_rule tbl G R op ow outs ->
  rule_sound_s tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow outs H. apply (rule_sound_s_mono tbl (fun _ => True)); [intros r _; exact Logic.I|].
  apply stored_sound_s. exact (stored_rule_sound I call_defined call_step tbl G R op ow outs H).
Qed.

Theorem owned_rules_sound_s : forall tbl (keep : region -> Prop) G R op ow outs, owned_rule tbl G R op ow outs ->
  (forall t p lf r v, op = OReadStored t p lf r v -> ~ keep r) -> rule_sound_s tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow outs H K. apply (rule_sound_s_mono tbl (fun r => ~ read_region op r)).
  - intros r Kr Rr. destruct op; cbn [read_region] in Rr; try exact Rr. subst. exact (K _ _ _ _ _ eq_refl Kr).
  - apply stored_sound_s. exact (owned_rule_sound I call_defined call_step tbl G R op ow outs H).
Qed.

(* ------------------------------------------------------------------------ *)
(* Ghost steps.                                                              *)

Inductive ghost_rule_s (tbl : list (version * lvar)) (R : rstate) : ghost -> list (option prop) -> rstate -> Prop :=
| GSBase : forall g ow R', ghost_rule tbl R g ow R' -> ghost_rule_s tbl R g ow R'
| GSStored : forall g ow R', stored_ghost_rule tbl R g ow R' -> ghost_rule_s tbl R g ow R'
| GSOwned : forall g ow R', owned_ghost_rule R g ow R' -> ghost_rule_s tbl R g ow R'.

Inductive ghost_rules_s (tbl : list (version * lvar)) : rstate -> list ghost -> list (option prop) -> rstate -> Prop :=
| GSNil : forall R, ghost_rules_s tbl R [] [] R
| GSCons : forall R s ss o os R1 R2,
    ghost_rule_s tbl R s o R1 -> ghost_rules_s tbl R1 ss os R2 -> ghost_rules_s tbl R (s :: ss) (o ++ os) R2.

Lemma ghost_rules_base : forall tbl R ss ow R', ghost_rules tbl R ss ow R' -> ghost_rules_s tbl R ss ow R'.
Proof.
  intros tbl. induction 1 as [R|R s ss o os R1 R2 G Gs IH]; [apply GSNil|].
  exact (GSCons tbl R s ss o os R1 R2 (GSBase tbl R s o R1 G) IH).
Qed.

(* A base ghost step leaves the stored leaves as they are. *)
Lemma ghost_rule_stored : forall tbl R g ow R', ghost_rule tbl R g ow R' -> rs_stored R' = rs_stored R.
Proof. intros tbl R g ow R' H. destruct H; reflexivity. Qed.

Theorem ghost_s_sound : forall tbl R g ow R', ghost_rule_s tbl R g ow R' ->
  forall iota rho M F, valid_s I iota rho M R F -> owed_all I rho ow -> valid_s I iota rho M R' F.
Proof.
  intros tbl R g ow R' H iota rho M F V OW. destruct H as [g ow R' H|g ow R' H|g ow R' H].
  - destruct V as (cs & ts & So & V). exists cs, ts. rewrite (ghost_rule_stored tbl R g ow R' H).
    split; [exact So|]. exact (ghost_sound I tbl R g ow R' H iota rho M _ V OW).
  - exact (stored_ghost_sound I tbl R g ow R' H iota rho M F V OW).
  - exact (owned_ghost_sound I R g ow R' H iota rho M F V OW).
Qed.

Theorem ghosts_s_sound : forall tbl R ss ow R', ghost_rules_s tbl R ss ow R' ->
  forall iota rho M F, valid_s I iota rho M R F -> owed_all I rho ow -> valid_s I iota rho M R' F.
Proof.
  intros tbl. induction 1 as [R|R s ss o os R1 R2 G Gs IH]; intros iota rho M F V OW; [exact V|].
  unfold owed_all in OW. apply Forall_app in OW as [O Os].
  exact (IH iota rho M F (ghost_s_sound tbl R s o R1 G iota rho M F V O) Os).
Qed.

(* MEM-062 across a sequence of ghost steps of either kind. *)
Theorem ghosts_s_contents : forall tbl R ss ow R', ghost_rules_s tbl R ss ow R' ->
  forall iota rho M, contents_ok I tbl iota rho M R -> owed_all I rho ow -> contents_ok I tbl iota rho M R'.
Proof.
  intros tbl. induction 1 as [R|R s ss o os R1 R2 G Gs IH]; intros iota rho M Cn OW; [exact Cn|].
  unfold owed_all in OW. apply Forall_app in OW as [O Os]. apply (IH iota rho M); [|exact Os].
  destruct G as [g ow R' H|g ow R' H|g ow R' H].
  - exact (ghost_contents I tbl R g ow R' H iota rho M Cn O).
  - exact (stored_ghost_contents I tbl R g ow R' H iota rho M Cn).
  - exact (owned_ghost_contents I tbl R g ow R' H iota rho M Cn).
Qed.

(* ------------------------------------------------------------------------ *)
(* Edges: ghost steps, then arrival with the stored leaves compared.         *)

Definition edge_proof_sound_s (fc : function_certificate) (ep : edge_proof) (s : node_state) (t : nat) : Prop :=
  if ep_infeasible ep then entails I (ns_context s) (fun _ => False)
  else exists ow R' np, ghost_rules_s (fn_contents (fc_program fc)) (ns_resources s) (ep_steps ep) ow R' /\
         nth_error (fc_nodes fc) t = Some np /\
         entails I (ns_context s) (fun rho => owed_all I rho ow /\ sat I rho (ns_context (np_input np))) /\
         same_linear R' (ns_resources (np_input np)) /\ facts_within (ns_resources (np_input np)) R' /\
         Permutation (rs_stored R') (rs_stored (ns_resources (np_input np))).

(* edge_proof_sound_s at one valuation: what the outcome's context is asked to
   entail is asked there alone. *)
Definition edge_sound_at (fc : function_certificate) (ep : edge_proof) (s : node_state) (t : nat)
    (rho : list (val Abs)) : Prop :=
  if ep_infeasible ep then ~ sat I rho (ns_context s)
  else exists ow R' np, ghost_rules_s (fn_contents (fc_program fc)) (ns_resources s) (ep_steps ep) ow R' /\
         nth_error (fc_nodes fc) t = Some np /\
         (sat I rho (ns_context s) -> owed_all I rho ow /\ sat I rho (ns_context (np_input np))) /\
         same_linear R' (ns_resources (np_input np)) /\ facts_within (ns_resources (np_input np)) R' /\
         Permutation (rs_stored R') (rs_stored (ns_resources (np_input np))).

Lemma edge_sound_here : forall fc ep s t rho, edge_proof_sound_s fc ep s t -> edge_sound_at fc ep s t rho.
Proof.
  intros fc ep s t rho H. unfold edge_proof_sound_s in H. unfold edge_sound_at.
  destruct (ep_infeasible ep); [exact (H rho)|]. destruct H as (ow & R' & np & Gs & Ht & Ent & Rest).
  exists ow, R', np. split; [exact Gs|]. split; [exact Ht|]. split; [exact (Ent rho)|exact Rest].
Qed.

(* An edge the program takes: its outcome reaches the target's input. *)
Theorem edge_arrives_at : forall fc ep s t iota rho M F, edge_sound_at fc ep s t rho -> sat I rho (ns_context s) ->
  valid_s I iota rho M (ns_resources s) F -> contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources s) ->
  exists np, nth_error (fc_nodes fc) t = Some np /\ valid_s I iota rho M (ns_resources (np_input np)) F /\
    contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np)) /\
    sat I rho (ns_context (np_input np)).
Proof.
  intros fc ep s t iota rho M F E SG V Cn. unfold edge_sound_at in E.
  destruct (ep_infeasible ep); [exfalso; exact (E SG)|].
  destruct E as (ow & R' & np & Gs & Ht & Ent & Same & Within & Ps). destruct (Ent SG) as [OW SGt].
  exists np. split; [exact Ht|]. split; [|split; [|exact SGt]].
  - apply (stored_arrive I iota rho M R' _ F Same Within Ps).
    exact (ghosts_s_sound _ _ _ _ _ Gs iota rho M F V OW).
  - apply (arrive_contents I _ iota rho M R'); [exact Same|].
    exact (ghosts_s_contents _ _ _ _ _ Gs iota rho M Cn OW).
Qed.

Theorem edge_arrives_s : forall fc ep s t iota rho M F, edge_proof_sound_s fc ep s t -> sat I rho (ns_context s) ->
  valid_s I iota rho M (ns_resources s) F -> contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources s) ->
  exists np, nth_error (fc_nodes fc) t = Some np /\ valid_s I iota rho M (ns_resources (np_input np)) F /\
    contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np)) /\
    sat I rho (ns_context (np_input np)).
Proof.
  intros fc ep s t iota rho M F E. exact (edge_arrives_at fc ep s t iota rho M F (edge_sound_here fc ep s t rho E)).
Qed.

End Rules.
