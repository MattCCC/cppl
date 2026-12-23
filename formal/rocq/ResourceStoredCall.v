(* The call rule and the exit rule over states that hold stored leaves
   (docs/SPEC.md MEM-019, MEM-070, MEM-071; resource/src/check_call.cpp
   `hand_over`, `give_back`, `derive_exit`).

   A stored leaf goes with its holder: a summary's precondition may require
   closed stored leaves, which the caller hands over exactly, and an outcome
   may give closed ones back. The rest of the caller's stored leaves stay with
   its frame: the callee neither reaches their holders nor the storage they
   own.

   - meets_s: ResourceCall.meets with ResourceStored.valid_s in place of
     valid_in. For a summary without stored leaves the two are the same
     (meets_s_none), so that the trust assumption on an import is the one it
     was;
   - call_rule_s: ResourceHandOver.call_rule_hand with the hand-over of the
     stored leaves and with what the call may not touch of those it keeps;
   - call_sound_s: the call rule is sound with contents for every callee that
     meets its summary. The frame the callee gets is the caller's frame, the
     rest of the caller's state and the stored leaves it keeps, with what
     they own; the callee is given the storage the required leaves own and
     gives back the storage of its outcome's leaves, so the lists of concrete
     chunks and authorities change hands and nothing is held twice;
   - exit_rule_s and exit_post_s: a checked function's own exits, where the
     stored leaves held are those of the contract's outcome.

   A summary's stored leaves are closed (closed_leaves; check_summary.cpp):
   no pointer variable of the summary is what an open leaf's opener names. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceLocalSound ResourceCall ResourceExit
  ResourceContents ResourceCallContents ResourceHandOver ResourceStored ResourceStoredRules.

Open Scope Z_scope.

(* Every stored leaf of a state is closed. *)
Definition closed_leaves (S : rstate) : Prop := forall s, In s (rs_stored S) -> sd_opened s = None.

(* regions_in, for the holders of the stored leaves. *)
Definition stored_in (P : region -> Prop) (S : rstate) : Prop :=
  forall s, In s (rs_stored S) -> P (fp_region (ch_fp (sd_holder s))).

Lemma stored_overwrite_all : forall ps R, rs_stored (overwrite_all R ps) = rs_stored R.
Proof. induction ps as [|p ps IH]; intros R; cbn [overwrite_all]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma stored_call_frame : forall Rf rs svs prs,
  rs_stored (call_frame Rf rs svs prs) = map (rename_stored (combine rs svs)) (rs_stored Rf).
Proof. intros. unfold call_frame. rewrite stored_overwrite_all. reflexivity. Qed.

(* A closed leaf's pointer is read in memory only. *)
Lemma holds_ptr_closed : forall M M' s s' v hc ht, sd_opened s = None -> sd_opened s' = None ->
  sd_nullness s' = sd_nullness s -> sd_owns s' = sd_owns s -> mc_mem M' = mc_mem M ->
  holds_ptr M s v hc ht -> holds_ptr M' s' v hc ht.
Proof.
  intros M M' s s' v hc ht E E' En Eo Em H. unfold holds_ptr in *. rewrite E in H. rewrite E', En, Eo, Em. exact H.
Qed.

Lemma sframe_app : forall cs1 ts1 cs2 ts2 F, sframe (cs1 ++ cs2) (ts1 ++ ts2) F = sframe cs1 ts1 (sframe cs2 ts2 F).
Proof. intros. unfold sframe. cbn [fr_chunks fr_tokens]. rewrite <- !app_assoc. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* What a call leaves (check_call.cpp `outcome`).                            *)

(* ResourceHandOver.call_normal_h and call_thrown_h with the frame's atoms
   before the outcome's, as the checker appends the outcome to the frame: a
   ghost step on the call's edge names a chunk, an authority or a stored leaf
   by its position. *)
Definition call_normal_s (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    (forms : list release) : node_state :=
  nstate (rename_context (combine rs svs) G ++
            map (subst_prop (map (rename_term (combine rs svs)) ml ++ map Var rs) 0) (oc_facts (sm_normal sm)))
         (rs_union (call_frame Rf rs svs prs)
                   (give_back forms
                      (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml ++ map Var rs)
                                                 (after_regions rm fresh) (ptrs ++ prs) (oc_state (sm_normal sm)))))).

Definition call_thrown_s (sm : summary) (G : list prop) (ml : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (rm : list (region * generation)) (fresh : list region) (vm : list version) (Rf : rstate)
    (forms : list release) : node_state :=
  match sm_exceptional sm with
  | Some oc =>
      nstate (rename_context (combine rs svs) G ++ map (subst_prop (map (rename_term (combine rs svs)) ml) 0) (oc_facts oc))
             (rs_union (call_frame Rf rs svs prs)
                       (give_back forms
                          (vmap_state vm (inst_state (map (rename_term (combine rs svs)) ml) (after_regions rm fresh)
                                                     ptrs (oc_state oc)))))
  | None => nstate (rename_context (combine rs svs) G ++ [PFalse]) (call_frame Rf rs svs prs)
  end.

Lemma same_state_refl : forall R, same_state R R.
Proof.
  intros R. split; [split; [reflexivity|split; reflexivity]|]. split; [|reflexivity].
  split; [apply incl_refl|split; apply incl_refl].
Qed.

(* The two orders hold the same. *)
Lemma call_outs_reorder : forall sm G ml ptrs rs svs prs rm fresh vm Rf forms e s,
  out_for [(ENormal, call_normal_h sm G ml ptrs rs svs prs rm fresh vm Rf forms);
           (EExceptional, call_thrown_h sm G ml ptrs rs svs prs rm fresh vm Rf forms)] e = Some s ->
  exists s', out_for [(ENormal, call_normal_s sm G ml ptrs rs svs prs rm fresh vm Rf forms);
                      (EExceptional, call_thrown_s sm G ml ptrs rs svs prs rm fresh vm Rf forms)] e = Some s' /\
    ns_context s' = ns_context s /\ same_state (ns_resources s) (ns_resources s').
Proof.
  intros sm G ml ptrs rs svs prs rm fresh vm Rf forms e s H.
  destruct e; cbn [out_for edge_kind_eqb] in H |- *; try discriminate H; injection H as <-;
    eexists; (split; [reflexivity|]).
  - split; [reflexivity|]. apply rs_union_swap.
  - unfold call_thrown_h, call_thrown_s. destruct (sm_exceptional sm) as [oc|].
    + split; [reflexivity|]. apply rs_union_swap.
    + split; [reflexivity|]. apply same_state_refl.
Qed.

(* ------------------------------------------------------------------------ *)
(* The rule.                                                                 *)

(* call_rule_hand (ResourceHandOver.v), whose premises come first, for a state
   that holds stored leaves: those the precondition requires are handed over
   exactly and the others stay in the frame Rf. The summary's stored leaves
   are closed, and those of its outcomes are of its own or of fresh regions.
   What the call saves is mentioned by no holder of the frame, what it writes
   opens none of its stored leaves, and what it binds afresh is the region of
   none (check_call.cpp `places`, `results`). call_rule_g is the rule at the
   ghost arguments gh, which the operation does not state. *)
Inductive call_rule_g (tbl : list (version * lvar)) (fresh : list region) (k : nat) (sm : summary) (gh : list term) :
    list prop -> rstate -> operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
| RCallStored : forall G R args ptrs rs svs prs rm vm Rf given,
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
    (* the stored leaves *)
    Permutation (rs_stored R)
      (rs_stored (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))) ++ rs_stored Rf) ->
    closed_leaves (sm_pre sm) -> closed_leaves (oc_state (sm_normal sm)) ->
    stored_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state (sm_normal sm)) ->
    (forall oc, sm_exceptional sm = Some oc ->
       closed_leaves (oc_state oc) /\ stored_in (fun j => j < sm_regions sm + sm_fresh sm)%nat (oc_state oc)) ->
    (forall s, In s svs -> holders_mention Rf s = false) ->
    (forall p, In p prs -> unopened Rf p) ->
    stored_in (fun r => ~ In r fresh) Rf ->
    call_rule_g tbl fresh k sm gh G R (OCall k args ptrs rs svs prs)
      (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm))
      [(ENormal, call_normal_s sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf
                   (recorded given (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))));
       (EExceptional, call_thrown_s sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf
                   (recorded given (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))))].

(* The rule at some ghost arguments. *)
Definition call_rule_s (tbl : list (version * lvar)) (fresh : list region) (k : nat) (sm : summary) (G : list prop)
    (R : rstate) (op : operation) (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  exists gh, call_rule_g tbl fresh k sm gh G R op ow outs.

Lemma call_rule_s_op : forall tbl fresh k sm G R op ow outs, call_rule_s tbl fresh k sm G R op ow outs ->
  exists args ptrs rs svs prs, op = OCall k args ptrs rs svs prs.
Proof. intros tbl fresh k sm G R op ow outs [gh H]. destruct H. do 5 eexists. reflexivity. Qed.

(* Without its stored leaves it is the rule of ResourceHandOver, which leaves
   the same states with the outcome's atoms first. *)
Lemma call_rule_s_hand : forall tbl fresh k sm G R op ow outs, call_rule_s tbl fresh k sm G R op ow outs ->
  exists outs', call_rule_hand tbl fresh k sm G R op ow outs' /\
    forall e s, out_for outs' e = Some s -> exists s', out_for outs e = Some s' /\
      ns_context s' = ns_context s /\ same_state (ns_resources s) (ns_resources s').
Proof.
  intros tbl fresh k sm G R op ow outs [gh H]. destruct H. eexists. split.
  - apply (RCallHand tbl fresh k sm G R args ptrs rs svs prs gh rm vm Rf given); assumption.
  - apply call_outs_reorder.
Qed.

(* The exit rule of ResourceExit, with the stored leaves held compared with
   the outcome's (check_call.cpp derive_exit, same_linear). *)
Definition exit_rule_s (sm : summary) (R : rstate) (op : operation) (ow : list (option prop)) : Prop :=
  match op with
  | OReturn ts qs =>
      exists fresh,
        List.length ts = List.length (sm_logical_results sm) /\ List.length qs = sm_pointer_results sm /\
        List.length fresh = sm_fresh sm /\
        same_linear R (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs)
                                  (oc_state (sm_normal sm))) /\
        facts_within (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs)
                                 (oc_state (sm_normal sm))) R /\
        Permutation (rs_stored R)
          (rs_stored (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs)
                                 (oc_state (sm_normal sm)))) /\
        ow = map (fun P => Some (subst_prop (params_ml (sm_params sm) ++ ts) 0 P)) (oc_facts (sm_normal sm))
  | OUnwind =>
      (exists oc fresh, sm_exceptional sm = Some oc /\ List.length fresh = sm_fresh sm /\
         same_linear R (exit_state sm (params_ml (sm_params sm)) fresh (seq 0 (sm_pointers sm)) (oc_state oc)) /\
         facts_within (exit_state sm (params_ml (sm_params sm)) fresh (seq 0 (sm_pointers sm)) (oc_state oc)) R /\
         Permutation (rs_stored R)
           (rs_stored (exit_state sm (params_ml (sm_params sm)) fresh (seq 0 (sm_pointers sm)) (oc_state oc))) /\
         ow = map (fun P => Some (subst_prop (params_ml (sm_params sm)) 0 P)) (oc_facts oc)) \/
      (sm_exceptional sm = None /\ ow = [Some PFalse])
  | _ => False
  end.

Lemma exit_rule_s_op : forall sm R op ow, exit_rule_s sm R op ow -> (exists ts qs, op = OReturn ts qs) \/ op = OUnwind.
Proof.
  intros sm R op ow H. destruct op; cbn [exit_rule_s] in H; try contradiction;
    [left; do 2 eexists; reflexivity|right; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
Section Call.
Context {Abs : Type} (I : interp Abs).

Lemma valid_in_frame_swap : forall iota (rho : list (val Abs)) M R A cs ts F,
  valid_in I iota rho M R (frame_union A (sframe cs ts F)) <-> valid_in I iota rho M R (sframe cs ts (frame_union A F)).
Proof.
  intros iota rho M R A cs ts F.
  split; apply valid_in_frame; cbn [frame_union sframe fr_chunks fr_tokens]; apply Permutation_app_swap_app.
Qed.

(* The callee's view of the call: the precondition valid with the stored
   leaves handed over, the frame made of the caller's frame, the rest of the
   caller's state and the stored leaves it keeps. *)
Lemma callee_view_s : forall iota (rho : list (val Abs)) M R F ml rm (ptrs : list pvar) vm sm given Rf,
  guarded_wf (sm_pre sm) -> ptrs_in (fun i => i < sm_pointers sm)%nat (sm_pre sm) ->
  List.length ptrs = sm_pointers sm -> closed_leaves (sm_pre sm) ->
  hands_over R (vmap_state vm (inst_state ml rm ptrs (sm_pre sm))) given Rf ->
  Permutation (rs_stored R) (rs_stored (vmap_state vm (inst_state ml rm ptrs (sm_pre sm))) ++ rs_stored Rf) ->
  valid_s I iota rho M R F ->
  exists csf tsf, stored_ok I iota rho M (rs_stored Rf) csf tsf /\ facts_hold I iota rho M Rf /\
    valid_s I (rcompose iota rm) (map (eval Abs I rho) ml) (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M))
      (sm_pre sm) (frame_union (frame_of I iota rho M Rf) (sframe csf tsf F)).
Proof.
  intros iota rho M R F ml rm ptrs vm sm given Rf Wf Pn Lp Cl Ho Ps (cs & ts & So & V).
  destruct (stored_ok_perm I iota rho M _ _ Ps cs ts So) as (cs' & ts' & So' & Pc & Pt).
  destruct (stored_ok_split I iota rho M _ _ cs' ts' So') as (csS & tsS & csf & tsf & SS & Sf & -> & ->).
  assert (V1 : valid_in I iota rho M R (sframe csS tsS (sframe csf tsf F))).
  { rewrite <- sframe_app. refine (valid_in_frame I iota rho M R _ _ _ _ V); cbn [sframe fr_chunks fr_tokens];
      apply Permutation_app_tail; assumption. }
  pose proof (hand_over_valid I iota rho M R _ given Rf _ Ho (guarded_wf_vmap_inst _ _ _ _ _ Wf) V1) as V2.
  apply (valid_in_union_vmap I) in V2. apply (valid_in_union I) in V2 as [VP FRf].
  pose proof (inst_valid_from I iota rho M ml rm ptrs (sm_pre sm) _ Wf VP) as VC.
  exists csf, tsf. split; [exact Sf|]. split; [exact FRf|]. exists csS, tsS. split.
  - cbn [vmap_state inst_state rs_stored] in SS. rewrite map_map in SS. rewrite <- (map_id (rs_stored (sm_pre sm))).
    refine (stored_ok_maps I (fun s => vmap_stored vm (inst_stored ml rm ptrs s)) (fun s => s) iota rho M _ _ _
              (rs_stored (sm_pre sm)) csS tsS SS _ _ _).
    + intros s Hs. symmetry. exact (ichunk_inst I iota rho ml rm (sd_holder s)).
    + intros s v hc ht Hs. apply holds_ptr_closed; [|exact (Cl s Hs)|reflexivity|reflexivity|reflexivity].
      cbn [vmap_stored inst_stored sd_opened]. rewrite (Cl s Hs). reflexivity.
    + intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
  - apply valid_in_frame_swap.
    refine (valid_in_ext I _ (rcompose iota rm) _ (cview M ptrs) (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M))
      _ _ _ _ eq_refl VC).
    + apply regions_in_all. intros r. reflexivity.
    + refine (ptrs_in_impl _ _ _ _ Pn). intros i Hi. cbv beta in Hi |- *. cbn [cmach cview mc_ptr].
      apply nth_map_lt. rewrite Lp. exact Hi.
Qed.

(* An outcome of the callee, valid in the callee's view with the frame the
   call kept, gives the instantiated outcome beside the returned frame valid
   in the caller, its stored leaves and those the frame kept together. *)
Lemma outcome_valid_s : forall iota (rho rho' : list (val Abs)) M M' F Rf rm fresh iota_c' ml' pm' qs S rs svs prs
    mem' next' csf tsf vm forms,
  stored_ok I iota rho M (rs_stored Rf) csf tsf ->
  valid_s I iota_c' (map (eval Abs I rho') ml') (cmach qs mem' next') S
    (frame_union (frame_of I iota rho M Rf) (sframe csf tsf F)) ->
  regions_in (fun j => j < List.length rm + List.length fresh)%nat S ->
  stored_in (fun j => j < List.length rm + List.length fresh)%nat S -> closed_leaves S ->
  ptrs_in (fun i => i < List.length pm')%nat S ->
  map (mc_ptr M') pm' = qs -> mc_mem M' = mem' ->
  fresh_ok (List.length rm) (rcompose iota rm) iota_c' -> NoDup fresh ->
  (forall f, In f fresh -> ~ In f (map fst rm)) ->
  agree (combine rs svs) rho rho' (state_mentions Rf) -> agree (combine rs svs) rho rho' (holders_mention Rf) ->
  regions_in (fun r => ~ In r fresh) Rf -> stored_in (fun r => ~ In r fresh) Rf ->
  (forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p) -> (forall p, In p prs -> unguarded Rf p) ->
  (forall p, In p prs -> unopened Rf p) ->
  mem_keeps (mc_mem M) mem' -> frame_keeps (sframe csf tsf F) (mc_mem M) mem' -> facts_hold I iota rho M Rf ->
  (forall t, token_ok (mc_mem M') (itoken (fresh_interp iota fresh (List.length rm) iota_c') t) ->
     token_ok (mc_mem M') (itoken (fresh_interp iota fresh (List.length rm) iota_c') (give_token forms t))) ->
  valid_s I (fresh_interp iota fresh (List.length rm) iota_c') rho' M'
    (rs_union (give_back forms (vmap_state vm (inst_state ml' (after_regions rm fresh) pm' S)))
              (call_frame Rf rs svs prs)) F.
Proof.
  intros iota rho rho' M M' F Rf rm fresh iota_c' ml' pm' qs S rs svs prs mem' next' csf tsf vm forms
    Sf (csS & tsS & SS & VS) Rs Rss Cl Ps Eq Em Fo Nf Df A Ah Rff Rfs Pm U Un K Fk Fh Tk.
  exists (csS ++ csf), (tsS ++ tsf). split.
  - cbn [rs_union rs_stored give_back vmap_state inst_state]. rewrite stored_call_frame, map_map.
    apply stored_ok_app.
    + refine (stored_ok_maps I (fun s => s) (fun s => vmap_stored vm (inst_stored ml' (after_regions rm fresh) pm' s))
                iota_c' (map (eval Abs I rho') ml') (cmach qs mem' next') _ _ _ (rs_stored S) csS tsS _ _ _ _).
      * rewrite map_id. exact SS.
      * intros s Hs.
        transitivity (ichunk I (rcompose (fresh_interp iota fresh (List.length rm) iota_c') (after_regions rm fresh))
                        (map (eval Abs I rho') ml') (sd_holder s)).
        -- exact (ichunk_inst I _ rho' ml' (after_regions rm fresh) (sd_holder s)).
        -- unfold ichunk. rewrite (fresh_compose iota iota_c' rm fresh _ Nf Df Fo (Rss s Hs)). reflexivity.
      * intros s v hc ht Hs. apply holds_ptr_closed; [exact (Cl s Hs)| |reflexivity|reflexivity|exact Em].
        cbn [vmap_stored inst_stored sd_opened]. rewrite (Cl s Hs). reflexivity.
      * intros c _ _ i _ a Ha. exists a. rewrite Em. split; [exact Ha|reflexivity].
    + refine (stored_ok_maps I (fun s => s) (rename_stored (combine rs svs)) iota rho M _ _ _ (rs_stored Rf)
                csf tsf _ _ _ _).
      * rewrite map_id. exact Sf.
      * intros s Hs. transitivity (ichunk I iota rho' (sd_holder (rename_stored (combine rs svs) s))).
        -- unfold ichunk. cbn [rename_stored sd_holder rename_chunk ch_fp fp_region].
           unfold fresh_interp. rewrite (index_of_none _ fresh (Rfs s Hs)). reflexivity.
        -- cbn [rename_stored sd_holder]. apply ichunk_rename. refine (agree_weaken _ _ _ _ _ _ Ah). intros x Mx.
           exact (existsb_in _ (fun s0 => chunk_mentions x (sd_holder s0)) _ _ Hs Mx).
      * intros s v hc ht Hs Hp. apply (holds_ptr_keep M M' s v hc ht Hp).
        -- intros q Eq'. apply Pm. intros Hq. exact (Un q Hq s Hs Eq').
        -- rewrite Em. exact K.
      * rewrite Em. exact (sframe_keeps_stored csf tsf F _ _ Fk).
  - rewrite sframe_app. apply give_back_valid; [exact Tk|]. apply (valid_in_union_vmap I).
    refine (outcome_valid I iota rho rho' M M' (sframe csS tsS (sframe csf tsf F)) Rf rm fresh iota_c' ml' pm' qs S
              (combine rs svs) prs mem' next' _ Rs Ps Eq Em Fo Nf Df A Rff Pm U K Fh).
    apply valid_in_frame_swap. exact VS.
Qed.

Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* Callee k meets the summary sm, whose states may hold stored leaves: as
   ResourceCall.meets, over valid_s. The storage a leaf of the precondition
   owns is the callee's, the storage a leaf of an outcome owns the caller's. *)
Definition meets_s (k : nat) (sm : summary) : Prop :=
  forall vals gh ps mem next iota F,
    List.length vals = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
    List.length ps = sm_pointers sm -> machine_ok (cmach ps mem next) ->
    valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre sm) F ->
    sat I (vals ++ gh) (sm_preconditions sm) ->
    call_defined k vals ps mem next /\
    forall e vs ps' mem' next', call_step k vals ps mem next e vs ps' mem' next' ->
      mem_keeps mem mem' /\ frame_keeps F mem mem' /\ machine_ok (cmach ps mem' next') /\
      ((e = ENormal /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
          valid_s I iota' (vals ++ gh ++ vs) (cmach (ps ++ ps') mem' next') (oc_state (sm_normal sm)) F /\
          sat I (vals ++ gh ++ vs) (oc_facts (sm_normal sm))) \/
       (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
          valid_s I iota' (vals ++ gh) (cmach ps mem' next') (oc_state oc) F /\ sat I (vals ++ gh) (oc_facts oc))).

(* What meets_s asks of one end of the callee, entered with the arguments vals
   and ghosts gh, the pointers ps and the memory mem over the frame F. *)
Definition leaves_s (sm : summary) (vals gh : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (iota : rinterp) (F : frame) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval)
    (mem' : nat -> option allocation) (next' : nat) : Prop :=
  mem_keeps mem mem' /\ frame_keeps F mem mem' /\ machine_ok (cmach ps mem' next') /\
  ((e = ENormal /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
      valid_s I iota' (vals ++ gh ++ vs) (cmach (ps ++ ps') mem' next') (oc_state (sm_normal sm)) F /\
      sat I (vals ++ gh ++ vs) (oc_facts (sm_normal sm))) \/
   (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc /\ exists iota', fresh_ok (sm_regions sm) iota iota' /\
      valid_s I iota' (vals ++ gh) (cmach ps mem' next') (oc_state oc) F /\ sat I (vals ++ gh) (oc_facts oc))).

(* meets_s at the one call a step makes. *)
Definition meets_at (k : nat) (sm : summary) (vals gh : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (next : nat) : Prop :=
  forall iota F,
    List.length ps = sm_pointers sm -> machine_ok (cmach ps mem next) ->
    valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre sm) F ->
    sat I (vals ++ gh) (sm_preconditions sm) ->
    call_defined k vals ps mem next /\
    forall e vs ps' mem' next', call_step k vals ps mem next e vs ps' mem' next' ->
      leaves_s sm vals gh ps mem iota F e vs ps' mem' next'.

Lemma meets_s_iff_at : forall k sm, meets_s k sm <->
  forall vals gh ps mem next, List.length vals = List.length (sm_logical sm) ->
    List.length gh = List.length (sm_ghosts sm) -> meets_at k sm vals gh ps mem next.
Proof.
  intros k sm. split; intros H.
  - intros vals gh ps mem next Lv Lg iota F. exact (H vals gh ps mem next iota F Lv Lg).
  - intros vals gh ps mem next iota F Lv Lg. exact (H vals gh ps mem next Lv Lg iota F).
Qed.

(* A summary none of whose states holds a stored leaf. *)
Definition stores_nothing (sm : summary) : Prop :=
  rs_stored (sm_pre sm) = [] /\ rs_stored (oc_state (sm_normal sm)) = [] /\
  forall oc, sm_exceptional sm = Some oc -> rs_stored (oc_state oc) = [].

(* For such a summary nothing is asked of a callee that ResourceCall.meets
   does not ask, and the other way round. *)
Theorem meets_s_none : forall k sm, stores_nothing sm ->
  (meets_s k sm <-> meets I call_defined call_step k sm).
Proof.
  intros k sm (Ep & En & Ee). split; intros H vals gh ps mem next iota F Lv Lg Lp Ok V SG.
  - destruct (H vals gh ps mem next iota F Lv Lg Lp Ok (proj2 (valid_s_none I _ _ _ _ _ Ep) V) SG) as [D N].
    split; [exact D|]. intros e vs ps' mem' next' St. destruct (N e vs ps' mem' next' St) as (K & Fk & Ok' & Out).
    split; [exact K|]. split; [exact Fk|]. split; [exact Ok'|].
    destruct Out as [(E & iota' & Fo & V' & S')|(E & oc & Eoc & iota' & Fo & V' & S')]; [left|right].
    + split; [exact E|]. exists iota'. split; [exact Fo|]. split; [|exact S'].
      exact (proj1 (valid_s_none I _ _ _ _ _ En) V').
    + split; [exact E|]. exists oc. split; [exact Eoc|]. exists iota'. split; [exact Fo|]. split; [|exact S'].
      exact (proj1 (valid_s_none I _ _ _ _ _ (Ee oc Eoc)) V').
  - destruct (H vals gh ps mem next iota F Lv Lg Lp Ok (proj1 (valid_s_none I _ _ _ _ _ Ep) V) SG) as [D N].
    split; [exact D|]. intros e vs ps' mem' next' St. destruct (N e vs ps' mem' next' St) as (K & Fk & Ok' & Out).
    split; [exact K|]. split; [exact Fk|]. split; [exact Ok'|].
    destruct Out as [(E & iota' & Fo & V' & S')|(E & oc & Eoc & iota' & Fo & V' & S')]; [left|right].
    + split; [exact E|]. exists iota'. split; [exact Fo|]. split; [|exact S'].
      exact (proj2 (valid_s_none I _ _ _ _ _ En) V').
    + split; [exact E|]. exists oc. split; [exact Eoc|]. exists iota'. split; [exact Fo|]. split; [|exact S'].
      exact (proj2 (valid_s_none I _ _ _ _ _ (Ee oc Eoc)) V').
Qed.

(* The callee meets its summary at the arguments the operation gives it from
   the valuation rho, whatever the machine. *)
Definition callee_at (k : nat) (sm : summary) (gh : list term) (op : operation) (rho : list (val Abs)) : Prop :=
  forall M args ptrs rs svs prs, op = OCall k args ptrs rs svs prs ->
    meets_at k sm (map (eval Abs I rho) args) (map (eval Abs I rho) gh) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M).

Lemma call_rule_g_shape : forall tbl fresh k sm gh G R op ow outs, call_rule_g tbl fresh k sm gh G R op ow outs ->
  List.length gh = List.length (sm_ghosts sm) /\
  forall k' args ptrs rs svs prs, op = OCall k' args ptrs rs svs prs ->
    k' = k /\ List.length args = List.length (sm_logical sm) /\ List.length ptrs = sm_pointers sm.
Proof.
  intros tbl fresh k sm gh G R op ow outs H. destruct H. split; [assumption|].
  intros k' args' ptrs' rs' svs' prs' E. injection E as <- <- <- <- <- <-. split; [reflexivity|]. split; assumption.
Qed.

Lemma meets_s_callee_at : forall tbl fresh k sm gh G R op ow outs, meets_s k sm ->
  call_rule_g tbl fresh k sm gh G R op ow outs -> forall rho, callee_at k sm gh op rho.
Proof.
  intros tbl fresh k sm gh G R op ow outs Mt Rule rho M args ptrs rs svs prs E.
  destruct (call_rule_g_shape _ _ _ _ _ _ _ _ _ _ Rule) as [Lg Sh]. destruct (Sh _ _ _ _ _ _ E) as (_ & La & _).
  apply (proj1 (meets_s_iff_at k sm) Mt); rewrite length_map; assumption.
Qed.

(* At a valid state where what the call owes holds, the callee is entered with
   its precondition. *)
Lemma callee_entered : forall tbl fresh k sm gh G R op ow outs, call_rule_g tbl fresh k sm gh G R op ow outs ->
  forall iota rho M F, valid_s I iota rho M R F -> owed_all I rho ow ->
  forall args ptrs rs svs prs, op = OCall k args ptrs rs svs prs ->
  exists iota' F',
    valid_s I iota' (map (eval Abs I rho) args ++ map (eval Abs I rho) gh)
      (cmach (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)) (sm_pre sm) F' /\
    sat I (map (eval Abs I rho) args ++ map (eval Abs I rho) gh) (sm_preconditions sm).
Proof.
  intros tbl fresh k sm gh G R op ow outs Rule.
  destruct Rule as [G R args ptrs rs svs prs rm vm Rf given La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Rfr Ho _ Ps Clp _ _ _ _ _ _].
  intros iota rho M F V OW args' ptrs' rs' svs' prs' E. injection E as <- <- <- <- <-.
  destruct (callee_view_s iota rho M R F (args ++ gh) rm ptrs vm sm given Rf Wf Pn Lp Clp Ho Ps V)
    as (csf & tsf & _ & _ & VC).
  rewrite map_app in VC. do 2 eexists. split; [exact VC|].
  rewrite <- map_app. apply (proj1 (sat_subst I rho (args ++ gh) _)).
  unfold owed_all in OW. rewrite Forall_map in OW. unfold sat. rewrite Forall_map. exact OW.
Qed.

(* MEM-012, MEM-014, MEM-019, MEM-070, MEM-071 with MEM-016 and MEM-062: the
   call rule is sound with contents over states that hold stored leaves, for
   every callee that meets its summary: at one valuation, for a callee that
   meets it at the arguments that valuation gives. *)
Theorem call_sound_at : forall tbl fresh k sm gh G R op ow outs rho, callee_at k sm gh op rho ->
  call_rule_g tbl fresh k sm gh G R op ow outs ->
  sound_at I call_defined call_step tbl (fun r => ~ In r fresh) G R op ow outs rho.
Proof.
  intros tbl fresh k sm gh G R op ow outs rho Mt Rule.
  destruct Rule as [G R args ptrs rs svs prs rm vm Rf given La Lg Lp Lr Lf Ls Lpr Wf Pn Sn Spn Se Nr Ns Np Nf
                    Sv Pr Df Rff Rfr Ho (Urs & Usv & Cno & Cne) Ps Clp Cln Rn Cle Svs Pru Rfs].
  eapply sound_at_reorder; [apply call_outs_reorder|].
  intros iota M F Ok V Cn SG OW.
  pose proof V as (cs0 & ts0 & _ & [(_ & _ & Tk & _) _]).
  destruct (callee_view_s iota rho M R F (args ++ gh) rm ptrs vm sm given Rf Wf Pn Lp Clp Ho Ps V)
    as (csf & tsf & Sf & FRf & VC).
  rewrite map_app in VC.
  assert (Sp : sat I (map (eval Abs I rho) args ++ map (eval Abs I rho) gh) (sm_preconditions sm)).
  { rewrite <- map_app. apply (proj1 (sat_subst I rho (args ++ gh) _)).
    unfold owed_all in OW. rewrite Forall_map in OW. unfold sat. rewrite Forall_map. exact OW. }
  destruct (Mt M args ptrs rs svs prs eq_refl
              (rcompose iota rm) (frame_union (frame_of I iota rho M Rf) (sframe csf tsf F))) as [Def Post].
  { rewrite length_map. exact Lp. }
  { exact Ok. }
  { exact VC. }
  { exact Sp. }
  split; [exact Def|].
  intros e rho' M' St _.
  destruct (step_call_inv I call_step rho M k args ptrs rs svs prs e rho' M' St) as (vs & ps' & mem' & next' & Cs & Shape).
  destruct (Post e vs ps' mem' next' Cs) as (Keep & Fk & Okn & Out).
  (* What the step changes. *)
  assert (Mm : mc_mem M' = mem').
  { destruct Shape as [(_ & _ & _ & _ & ->)|(_ & _ & ->)]; [|reflexivity].
    rewrite (proj1 (set_ptrs_mem prs ps' (with_mem M mem' next'))). reflexivity. }
  assert (Mn : mc_next M' = next').
  { destruct Shape as [(_ & _ & _ & _ & ->)|(_ & _ & ->)]; [|reflexivity].
    rewrite (proj2 (set_ptrs_mem prs ps' (with_mem M mem' next'))). reflexivity. }
  assert (Pm : forall p, ~ In p prs -> mc_ptr M' p = mc_ptr M p).
  { intros p Hp. destruct Shape as [(_ & _ & _ & _ & ->)|(_ & _ & ->)]; [|reflexivity].
    rewrite set_ptrs_other by exact Hp. reflexivity. }
  assert (E1 : forall x, ~ In x rs -> nth x rho' dflt = nth x (save_all rho rs svs) dflt).
  { intros x Hx. destruct Shape as [(_ & _ & _ & -> & _)|(_ & -> & _)]; [|reflexivity].
    apply assign_all_other. exact Hx. }
  assert (Nth : forall c, ~ In c rs -> ~ In c svs -> nth c rho' dflt = nth c rho dflt).
  { intros c Hr Hv. rewrite (E1 c Hr). apply save_all_other. exact Hv. }
  assert (Ag : forall m : nat -> bool, (forall x, m x = true -> ~ In x svs) -> agree (combine rs svs) rho rho' m).
  { intros m Hm. apply agree_results; try assumption. intros s Hs. exact (proj1 (Sv s Hs)). }
  assert (Aml : map (eval Abs I rho') (map (rename_term (combine rs svs)) (args ++ gh)) =
                map (eval Abs I rho) args ++ map (eval Abs I rho) gh).
  { rewrite map_map, <- map_app. apply map_ext_in. intros t Ht. apply (eval_rename I).
    apply Ag. intros x Mx Hx. destruct (Sv x Hx) as (_ & _ & _ & Nm).
    rewrite (existsb_in _ _ _ _ Ht Mx) in Nm. discriminate. }
  assert (Actx : sat I rho' (rename_context (combine rs svs) G)).
  { apply (proj2 (sat_rename I (combine rs svs) rho rho' G
              (Ag _ (fun x Mx Hx => match Sv x Hx with conj _ (conj _ (conj Ng _)) =>
                       Bool.diff_true_false (eq_trans (eq_sym Mx) Ng) end)))). exact SG. }
  assert (Afr : agree (combine rs svs) rho rho' (state_mentions Rf)).
  { apply Ag. intros x Mx Hx. destruct (Sv x Hx) as (_ & Nr' & _). congruence. }
  assert (Ahr : agree (combine rs svs) rho rho' (holders_mention Rf)).
  { apply Ag. intros x Mx Hx. rewrite (Svs x Hx) in Mx. discriminate. }
  assert (Up : forall p, In p prs -> unguarded Rf p) by (intros p Hp; exact (proj2 (Pr p Hp))).
  assert (FkF : frame_keeps (sframe csf tsf F) (mc_mem M) mem') by exact (frame_keeps_union_r _ _ _ _ Fk).
  rewrite <- Lr in Sn, Rn. rewrite <- Lf in Sn, Rn.
  assert (Kp : forall iota_c' r, ~ In r fresh -> fresh_interp iota fresh (List.length rm) iota_c' r = iota r).
  { intros iota_c0 r Hr. unfold fresh_interp. rewrite index_of_none by exact Hr. reflexivity. }
  (* What the hand-over keeps in the frame. *)
  assert (Inc : incl (rs_chunks Rf) (rs_chunks R) /\ incl (rs_guarded Rf) (rs_guarded R) /\ incl given (rs_releases R)).
  { destruct Ho as (cs & ts & hs & _ & _ & Pc & Prr & Pg & _). split; [|split].
    - intros c Hc. apply (Permutation_in _ (Permutation_sym Pc)). apply in_or_app. right. apply in_or_app. right. exact Hc.
    - intros g Hg. apply (Permutation_in _ (Permutation_sym Pg)). apply in_or_app. right. exact Hg.
    - intros t Ht. apply (Permutation_in _ (Permutation_sym Prr)). apply in_or_app. left. exact Ht. }
  destruct Inc as (Ic & Ig & Ir).
  set (forms := recorded given (rs_releases (vmap_state vm (inst_state (args ++ gh) rm ptrs (sm_pre sm))))).
  assert (Tok : forall iota_c' t,
            token_ok (mc_mem M') (itoken (fresh_interp iota fresh (List.length rm) iota_c') t) ->
            token_ok (mc_mem M') (itoken (fresh_interp iota fresh (List.length rm) iota_c') (give_token forms t))).
  { intros iota_c'. apply (give_token_ok iota _ (mc_mem M) (mc_mem M') forms); [|rewrite Mm; exact Keep].
    apply Forall_forall. intros e0 He0. apply recorded_in in He0. pose proof (Ir e0 He0) as HR. split.
    - rewrite Forall_forall in Tk. apply Tk. apply in_or_app. left. unfold eff_tokens. apply in_map.
      apply in_or_app. left. exact HR.
    - apply Kp. rewrite Forall_forall in Rfr. exact (Rfr e0 HR). }
  assert (FkR : frame_keeps (frame_of I iota rho M Rf) (mc_mem M) (mc_mem M')).
  { rewrite Mm. intros c Hc. exact (Fk c (in_or_app _ _ _ (or_introl Hc))). }
  assert (Gen : forall iota_c' A, (forall ch, In ch (held_chunks A) -> contents_of tbl (ch_version ch) = None) ->
            contents_ok I tbl (fresh_interp iota fresh (List.length rm) iota_c') rho' M'
              (rs_union A (call_frame Rf rs svs prs))).
  { intros iota_c' A Na.
    refine (call_outcome_contents I tbl iota _ rho rho' M M' R Rf A rs svs prs Cn Ic Ig Na Urs Usv Nth Afr _ Pm Up FkR).
    refine (regions_in_impl _ _ _ _ Rff). intros r Hr. exact (Kp iota_c' r Hr). }
  split; [rewrite Mm; exact Keep|].
  split; [rewrite Mm; exact (sframe_keeps_frame csf tsf F _ _ FkF)|].
  assert (Ok' : machine_ok M').
  { intros b Hb. rewrite Mm. apply Okn. cbn [cmach mc_next]. rewrite <- Mn. exact Hb. }
  destruct Shape as [(-> & Lvs & Lps & Er & Em')|(-> & Er & Em')].
  - (* the normal edge *)
    destruct Out as [(_ & iota_c' & Fo & Vn & Sfn)|(Ex & _)]; [|discriminate].
    rewrite <- Lr in Fo.
    assert (Eml : map (eval Abs I rho') (map (rename_term (combine rs svs)) (args ++ gh) ++ map Var rs) =
                  map (eval Abs I rho) args ++ map (eval Abs I rho) gh ++ vs).
    { assert (Ev : map (eval Abs I rho') (map Var rs) = vs).
      { rewrite Er, map_map. cbn [eval]. apply assign_all_values; [exact Nr|]. exact (eq_sym Lvs). }
      rewrite map_app, Aml, Ev. symmetry. apply app_assoc. }
    exists (call_normal_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf forms). split; [reflexivity|].
    unfold call_normal_h. cbn [ns_context ns_resources nstate]. split; [|split; [exact Ok'|]].
    + apply sat_app. split; [exact Actx|].
      apply (proj2 (sat_subst I _ _ _)). rewrite <- Eml in Sfn. exact Sfn.
    + exists (fresh_interp iota fresh (List.length rm) iota_c'). split; [intros r Hr; exact (Kp iota_c' r Hr)|]. split.
      * rewrite <- Eml in Vn.
        refine (outcome_valid_s iota rho rho' M M' F Rf rm fresh iota_c' _ (ptrs ++ prs) (map (mc_ptr M) ptrs ++ ps')
                  (oc_state (sm_normal sm)) rs svs prs mem' next' csf tsf vm forms Sf Vn Sn Rn Cln _ _ Mm Fo Nf Df
                  Afr Ahr Rff Rfs Pm Up Pru Keep FkF FRf (Tok iota_c')).
        -- refine (ptrs_in_impl _ _ _ _ Spn). intros i Hi. rewrite length_app. lia.
        -- rewrite map_app, Em'. f_equal.
           ++ apply map_ext_in. intros p Hp. rewrite set_ptrs_other; [reflexivity|].
              intros Hq. exact (proj1 (Pr p Hq) Hp).
           ++ apply set_ptrs_values; [exact Np|lia].
      * apply (contents_give_back I). apply Gen.
        intros ch Hch. destruct (held_vmap _ _ _ _ _ ch Hch) as (ch0 & H0 & ->). exact (Cno ch0 H0).
  - (* the exceptional edge *)
    destruct Out as [(Ex & _)|(_ & oc & Eoc & iota_c' & Fo & Ve & Sfe)]; [discriminate|].
    rewrite <- Lr in Fo. destruct (Se oc Eoc) as [Seo Spe]. destruct (Cle oc Eoc) as [Clo Ro].
    rewrite <- Lr, <- Lf in Seo, Ro.
    exists (call_thrown_h sm G (args ++ gh) ptrs rs svs prs rm fresh vm Rf forms). split; [reflexivity|].
    unfold call_thrown_h. rewrite Eoc. cbn [ns_context ns_resources nstate]. split; [|split; [exact Ok'|]].
    + apply sat_app. split; [exact Actx|].
      apply (proj2 (sat_subst I _ _ _)). rewrite <- Aml in Sfe. exact Sfe.
    + exists (fresh_interp iota fresh (List.length rm) iota_c'). split; [intros r Hr; exact (Kp iota_c' r Hr)|]. split.
      * rewrite <- Aml in Ve.
        refine (outcome_valid_s iota rho rho' M M' F Rf rm fresh iota_c' _ ptrs (map (mc_ptr M) ptrs)
                  (oc_state oc) rs svs prs mem' next' csf tsf vm forms Sf Ve Seo Ro Clo _ _ Mm Fo Nf Df
                  Afr Ahr Rff Rfs Pm Up Pru Keep FkF FRf (Tok iota_c')).
        -- refine (ptrs_in_impl _ _ _ _ Spe). intros i Hi. lia.
        -- rewrite Em'. reflexivity.
      * apply (contents_give_back I). apply Gen.
        intros ch Hch. destruct (held_vmap _ _ _ _ _ ch Hch) as (ch0 & H0 & ->). exact (Cne oc Eoc ch0 H0).
Qed.

Theorem call_sound_s : forall tbl fresh k sm G R op ow outs, meets_s k sm ->
  call_rule_s tbl fresh k sm G R op ow outs ->
  rule_sound_s I call_defined call_step tbl (fun r => ~ In r fresh) G R op ow outs.
Proof.
  intros tbl fresh k sm G R op ow outs Mt [gh Rule]. apply rule_sound_s_iff_at. intros rho.
  exact (call_sound_at tbl fresh k sm gh G R op ow outs rho (meets_s_callee_at _ _ _ _ _ _ _ _ _ _ Mt Rule rho) Rule).
Qed.

(* The edge kinds such a call may leave by. *)
Theorem call_kind_at : forall tbl fresh k sm gh G R op ow outs rho, callee_at k sm gh op rho ->
  call_rule_g tbl fresh k sm gh G R op ow outs ->
  forall iota M F, machine_ok M -> valid_s I iota rho M R F -> owed_all I rho ow ->
  forall e rho' M', step I call_step rho M op e rho' M' ->
  e = ENormal \/ (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc).
Proof.
  intros tbl fresh k sm gh G R op ow outs rho Mt Rule iota M F Ok V OW e rho' M' St.
  destruct (call_rule_s_op _ _ _ _ _ _ _ _ _ (ex_intro _ gh Rule)) as (args & ptrs & rs & svs & prs & E).
  destruct (proj2 (call_rule_g_shape _ _ _ _ _ _ _ _ _ _ Rule) _ _ _ _ _ _ E) as (_ & _ & Lp).
  destruct (callee_entered _ _ _ _ _ _ _ _ _ _ Rule iota rho M F V OW _ _ _ _ _ E) as (iota' & F' & VC & Sp).
  destruct (Mt M args ptrs rs svs prs E iota' F' ltac:(rewrite length_map; exact Lp) Ok VC Sp) as [_ Post].
  rewrite E in St.
  destruct (step_call_inv I call_step rho M k args ptrs rs svs prs e rho' M' St) as (vs & ps' & mem' & next' & Cs & _).
  destruct (Post e vs ps' mem' next' Cs) as (_ & _ & _ & [(-> & _)|(-> & oc & Eoc & _)]).
  - left. reflexivity.
  - right. split; [reflexivity|]. exists oc. exact Eoc.
Qed.

Theorem call_kind_s : forall tbl fresh k sm G R op ow outs, meets_s k sm -> call_rule_s tbl fresh k sm G R op ow outs ->
  forall iota rho M F, machine_ok M -> valid_s I iota rho M R F -> sat I rho G -> owed_all I rho ow ->
  forall e rho' M', step I call_step rho M op e rho' M' ->
  e = ENormal \/ (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc).
Proof.
  intros tbl fresh k sm G R op ow outs Mt [gh Rule] iota rho M F Ok V _.
  exact (call_kind_at tbl fresh k sm gh G R op ow outs rho (meets_s_callee_at _ _ _ _ _ _ _ _ _ _ Mt Rule rho) Rule
           iota M F Ok V).
Qed.

(* ------------------------------------------------------------------------ *)
(* The exits of a checked function.                                          *)

(* ResourceExit.exit_valid with stored leaves: what the function holds at an
   exit, arriving at the instantiated outcome, gives the outcome valid in the
   callee's view. *)
Lemma exit_valid_s : forall sm (vals gh : list (val Abs)) ps iota iota' rho M F R S ts qs fresh,
  (List.length vals + List.length gh)%nat = sm_params sm -> List.length ps = sm_pointers sm ->
  guarded_wf S -> ptrs_in (fun i => i < sm_pointers sm + List.length qs)%nat S -> closed_leaves S ->
  (forall i, (i < sm_params sm)%nat -> nth i rho dflt = nth i (vals ++ gh) dflt) ->
  (forall i, (i < sm_pointers sm)%nat -> mc_ptr M i = nth i ps PNull) ->
  (forall j, (j < sm_regions sm)%nat -> iota' j = iota j) ->
  valid_s I iota' rho M R F ->
  same_linear R (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs) S) ->
  facts_within (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs) S) R ->
  Permutation (rs_stored R)
    (rs_stored (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs) S)) ->
  exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
    valid_s I iota'' (vals ++ gh ++ map (eval Abs I rho) ts) (cmach (ps ++ map (mc_ptr M) qs) (mc_mem M) (mc_next M)) S F.
Proof.
  intros sm vals gh ps iota iota' rho M F R S ts qs fresh Lvg Lp Wf Ps Cl Pa Pp Ki V Same Within Pst.
  pose proof (stored_arrive I iota' rho M R _ F Same Within Pst V) as (cs & ts0 & So & V1).
  unfold exit_state in So, V1.
  pose proof (inst_valid_from I iota' rho M _ _ _ S _ Wf V1) as V2.
  assert (Eml : map (eval Abs I rho) (params_ml (sm_params sm) ++ ts) = vals ++ gh ++ map (eval Abs I rho) ts).
  { rewrite map_app, (params_eval I rho (vals ++ gh) (sm_params sm)); [symmetry; apply app_assoc| |exact Pa].
    rewrite length_app. exact Lvg. }
  rewrite Eml in V2.
  exists (rcompose iota' (after_regions (own_regions (sm_regions sm)) fresh)). split.
  - intros j Hj. unfold rcompose.
    assert (Hl : (j < List.length (own_regions (sm_regions sm)))%nat)
      by (unfold own_regions; rewrite length_map, length_seq; exact Hj).
    rewrite (rbase_after_lt _ fresh j Hl). unfold rbase, own_regions.
    rewrite (nth_map_lt _ _ (fun j0 => (j0, 0%nat)) (seq 0 (sm_regions sm)) j 0%nat) by (rewrite length_seq; exact Hj).
    rewrite seq_nth by exact Hj. cbn [fst snd]. rewrite Nat.add_0_r, Nat.add_0_l, (Ki j Hj).
    destruct (iota j); reflexivity.
  - exists cs, ts0. split.
    + cbn [inst_state rs_stored] in So. rewrite <- (map_id (rs_stored S)).
      refine (stored_ok_maps I (inst_stored (params_ml (sm_params sm) ++ ts)
                  (after_regions (own_regions (sm_regions sm)) fresh) (seq 0 (sm_pointers sm) ++ qs)) (fun s => s)
                iota' rho M _ _ _ (rs_stored S) cs ts0 So _ _ _).
      * intros s Hs. rewrite <- Eml. symmetry. exact (ichunk_inst I iota' rho _ _ (sd_holder s)).
      * intros s v hc ht Hs. apply holds_ptr_closed; [|exact (Cl s Hs)|reflexivity|reflexivity|reflexivity].
        cbn [inst_stored sd_opened]. rewrite (Cl s Hs). reflexivity.
      * intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
    + refine (valid_in_ext I _ _ _ (cview M (seq 0 (sm_pointers sm) ++ qs)) _ S _ _ _ _ V2).
      * apply regions_in_all. intros r. reflexivity.
      * refine (ptrs_in_impl _ _ _ _ Ps). intros i Hi. cbv beta in Hi |- *. cbn [cview cmach mc_ptr].
        destruct (Nat.lt_ge_cases i (sm_pointers sm)) as [Lt|Ge].
        -- rewrite (app_nth1 ps) by lia. rewrite (app_nth1 (seq 0 (sm_pointers sm))) by (rewrite length_seq; exact Lt).
           rewrite seq_nth by exact Lt. rewrite Nat.add_0_l. symmetry. exact (Pp i Lt).
        -- rewrite (app_nth2 ps) by lia. rewrite (app_nth2 (seq 0 (sm_pointers sm))) by (rewrite length_seq; lia).
           rewrite length_seq, Lp. assert (T1 : (i - sm_pointers sm < List.length qs)%nat) by lia.
           rewrite (nth_map_lt _ _ (mc_ptr M) qs (i - sm_pointers sm) 0%nat _ T1). reflexivity.
      * reflexivity.
Qed.

(* MEM-019 for a checked function's own exits, over states with stored
   leaves: what `meets_s` asks of an end of the callee. *)
Theorem exit_post_s : forall sm (vals gh : list (val Abs)) ps iota iota' rho M F R op ow e vs ps' mem' next',
  List.length vals = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
  List.length ps = sm_pointers sm ->
  guarded_wf (oc_state (sm_normal sm)) ->
  ptrs_in (fun i => i < sm_pointers sm + sm_pointer_results sm)%nat (oc_state (sm_normal sm)) ->
  closed_leaves (oc_state (sm_normal sm)) ->
  (forall oc, sm_exceptional sm = Some oc ->
     guarded_wf (oc_state oc) /\ ptrs_in (fun i => i < sm_pointers sm)%nat (oc_state oc) /\ closed_leaves (oc_state oc)) ->
  (forall i, (i < sm_params sm)%nat -> nth i rho dflt = nth i (vals ++ gh) dflt) ->
  (forall i, (i < sm_pointers sm)%nat -> mc_ptr M i = nth i ps PNull) ->
  (forall j, (j < sm_regions sm)%nat -> iota' j = iota j) ->
  valid_s I iota' rho M R F -> owed_all I rho ow ->
  exit_rule_s sm R op ow -> exit_result I rho M op e vs ps' mem' next' ->
  mem' = mc_mem M /\ next' = mc_next M /\
  ((e = ENormal /\ exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
      valid_s I iota'' (vals ++ gh ++ vs) (cmach (ps ++ ps') mem' next') (oc_state (sm_normal sm)) F /\
      sat I (vals ++ gh ++ vs) (oc_facts (sm_normal sm))) \/
   (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc /\ exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
      valid_s I iota'' (vals ++ gh) (cmach ps mem' next') (oc_state oc) F /\ sat I (vals ++ gh) (oc_facts oc))).
Proof.
  intros sm vals gh ps iota iota' rho M F R op ow e vs ps' mem' next' Lv Lg Lp Gn Pn Cn Ex Pa Pp Ki V Ow X Res.
  assert (Lvg : (List.length vals + List.length gh)%nat = sm_params sm) by (unfold sm_params; lia).
  destruct op; cbn [exit_rule_s exit_result] in X, Res; try contradiction.
  - destruct Res as (-> & -> & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    left. split; [reflexivity|].
    destruct X as (fresh & Lt & Lq & Lf & Same & Within & Pst & ->).
    rewrite <- Lq in Pn.
    destruct (exit_valid_s sm vals gh ps iota iota' rho M F R _ _ _ fresh Lvg Lp Gn Pn Cn Pa Pp Ki V Same Within Pst)
      as (iota'' & Fo & Vx).
    exists iota''. split; [exact Fo|]. split; [exact Vx|].
    pose proof (exit_sat I rho _ _ Ow) as Sx.
    rewrite map_app, (params_eval I rho (vals ++ gh) (sm_params sm)) in Sx;
      [|rewrite length_app; exact Lvg|exact Pa].
    rewrite <- app_assoc in Sx. exact Sx.
  - destruct Res as (-> & -> & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    right. split; [reflexivity|].
    destruct X as [(oc & fresh & Eoc & Lf & Same & Within & Pst & ->)|(En & ->)].
    + exists oc. split; [exact Eoc|]. destruct (Ex oc Eoc) as (Go & Po & Co).
      rewrite <- (app_nil_r (params_ml (sm_params sm))), <- (app_nil_r (seq 0 (sm_pointers sm))) in Same, Within, Pst.
      assert (Po' : ptrs_in (fun i => i < sm_pointers sm + List.length (@nil pvar))%nat (oc_state oc))
        by (refine (ptrs_in_impl _ _ _ _ Po); intros i Hi; cbv beta in Hi |- *; cbn [List.length]; lia).
      destruct (exit_valid_s sm vals gh ps iota iota' rho M F R _ [] [] fresh Lvg Lp Go Po' Co Pa Pp Ki V Same Within Pst)
        as (iota'' & Fo & Vx).
      cbn [map] in Vx. rewrite !app_nil_r in Vx.
      exists iota''. split; [exact Fo|]. split; [exact Vx|].
      pose proof (exit_sat I rho _ _ Ow) as Sx.
      rewrite (params_eval I rho (vals ++ gh) (sm_params sm)) in Sx; [exact Sx|rewrite length_app; exact Lvg|exact Pa].
    + exfalso. unfold owed_all in Ow. inversion Ow as [|? ? H0 _]. exact H0.
Qed.

(* Return and Unwind have no transition. *)
Lemma exit_sound_s : forall tbl keep G R op ow, ((exists ts ps, op = OReturn ts ps) \/ op = OUnwind) ->
  rule_sound_s I call_defined call_step tbl keep G R op ow [].
Proof.
  intros tbl keep G R op ow H iota rho M F Ok V Cn SG _. split.
  - destruct H as [(ts & ps & ->)| ->]; exact Logic.I.
  - intros e rho' M' St. destruct H as [(ts & ps & ->)| ->]; inversion St.
Qed.

End Call.
