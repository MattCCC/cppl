(* The checking procedure of calls, returns and unwinds (docs/SPEC.md MEM-012,
   MEM-014, MEM-019, MEM-062, MEM-070, MEM-071; resource/src/check_call.cpp),
   and its soundness: a call it accepts is a derivation of
   ResourceStoredCall.call_rule_s (ResourceHandOver.call_rule_hand with the
   hand-over of stored leaves), a return or unwind one of exit_rule_s
   (ResourceExit.exit_rule with the stored leaves compared).

   The hand-over is computed as check_call.cpp `hand_over` computes it: the
   required chunks are consumed from the caller's (consume), then the
   required authorities, each exactly or, where its form is unspecified, by
   the first of the caller's for its region (consume_token, take_token), then
   each guarded requirement by the same guarded resource, else by a null fact
   of its pointer, else by its provenance with its chunks and authorities
   consumed and its extents known (hand_guarded); each stored leaf required is
   consumed exactly, and the facts required are the caller's. What is left is
   the frame, with all the caller's facts and the stored leaves not handed
   over. The instantiation is the certificate's (np_instantiation,
   Instantiation): the ghost terms, the regions with their generation offsets,
   the fresh regions and the version map.

   Checks of the C++ that are not needed for soundness are not made here: the
   types of arguments and results, the scope of variables, the `live`
   footprints, the versions an outcome leaves being fresh, an outcome's
   unspecified authority with no record of what it stood for (give_back
   refuses it; ResourceHandOver.give_back keeps it unspecified). They are in
   ResourceCheckScope, which ResourceCheckProgram.check_program asks too. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceCall ResourceExit ResourceHandOver ResourceStored
  ResourceStoredRules ResourceStoredCall ResourceCheck ResourceCheckState ResourceCheckStored.

Local Open Scope nat_scope.

Ltac split_if H B := lazymatch type of H with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate H] end.

(* ------------------------------------------------------------------------ *)
(* The hand-over.                                                            *)

(* consume_token: an authority required exactly, or, unspecified, any of
   the caller's for its region that a stored pointer owned exactly where the
   requirement says so (MEM-071). *)
Definition token_matches (req t : release) : bool :=
  if rform_eqb (rl_form req) Unspecified
  then Nat.eqb (rl_region t) (rl_region req) && Bool.eqb (rl_owned t) (rl_owned req)
  else release_eqb t req.

Lemma token_matches_ok : forall req t, token_matches req t = true -> token_meets t req.
Proof.
  intros req t H. unfold token_matches in H. destruct (rform_eqb (rl_form req) Unspecified) eqn:U.
  - apply andb_true_iff in H as [H _].
    split; [apply Nat.eqb_eq; exact H|left; exact (rform_eqb_ok _ _ U)].
  - apply release_eqb_eq in H. subst t. split; [reflexivity|right; reflexivity].
Qed.

Fixpoint take_token (req : release) (held : list release) : option (release * list release) :=
  match held with
  | [] => None
  | t :: rest =>
      if token_matches req t then Some (t, rest)
      else match take_token req rest with Some (g, rest') => Some (g, t :: rest') | None => None end
  end.

Lemma take_token_ok : forall req held g rest, take_token req held = Some (g, rest) ->
  token_meets g req /\ Permutation held (g :: rest).
Proof.
  intros req held. induction held as [|t hs IH]; intros g rest H; cbn [take_token] in H; [discriminate H|].
  destruct (token_matches req t) eqn:M.
  - injection H as <- <-. split; [exact (token_matches_ok _ _ M)|reflexivity].
  - destruct (take_token req hs) as [[g0 r0]|] eqn:E; [|discriminate H]. injection H as <- <-.
    destruct (IH g0 r0 eq_refl) as [Tm P]. split; [exact Tm|].
    eapply perm_trans; [apply perm_skip; exact P|]. apply perm_swap.
Qed.

Fixpoint take_tokens (reqs held : list release) : option (list release * list release) :=
  match reqs with
  | [] => Some ([], held)
  | q :: qs =>
      match take_token q held with
      | Some (g, h1) => match take_tokens qs h1 with Some (gs, h2) => Some (g :: gs, h2) | None => None end
      | None => None
      end
  end.

Lemma take_tokens_ok : forall reqs held gs rest, take_tokens reqs held = Some (gs, rest) ->
  Forall2 token_meets gs reqs /\ Permutation held (gs ++ rest).
Proof.
  intros reqs. induction reqs as [|q qs IH]; intros held gs rest H; cbn [take_tokens] in H.
  - injection H as <- <-. split; [constructor|reflexivity].
  - destruct (take_token q held) as [[g h1]|] eqn:E; [|discriminate H]. cbv beta iota in H.
    destruct (take_tokens qs h1) as [[gs0 h2]|] eqn:E2; [|discriminate H]. injection H as <- <-.
    destruct (take_token_ok q held g h1 E) as [Tm P1]. destruct (IH h1 gs0 h2 E2) as [F P2].
    split; [constructor; [exact Tm|exact F]|].
    eapply perm_trans; [exact P1|]. cbn. apply perm_skip. exact P2.
Qed.

(* The guarded requirements gs, from the chunks cs0, authorities ts0 and
   guarded resources hg0 still held; R's facts are the caller's. The result:
   the chunks and authorities consumed through provenance, the guarded
   resources handed as they are, and what is left of the three. *)
Fixpoint hand_guarded (R : rstate) (gs : list guarded) (cs0 : list chunk) (ts0 : list release) (hg0 : list guarded)
    : option (list chunk * list release * list guarded * (list chunk * list release * list guarded)) :=
  match gs with
  | [] => Some ([], [], [], (cs0, ts0, hg0))
  | g :: rest =>
      match remove_one guarded_eqb g hg0 with
      | Some hg1 =>
          match hand_guarded R rest cs0 ts0 hg1 with
          | Some (cs, ts, hs, lf) => Some (cs, ts, g :: hs, lf)
          | None => None
          end
      | None =>
          if existsb (Nat.eqb (gd_ptr g)) (rs_null R) then hand_guarded R rest cs0 ts0 hg0
          else if mem_b prov_eqb (gd_prov g) (rs_provs R) && incl_b extent_eqb (gd_extents g) (rs_extents R) then
            match consume_all chunk_eqb (gd_chunks g) cs0, take_tokens (gd_releases g) ts0 with
            | Some cs1, Some (tks, ts1) =>
                match hand_guarded R rest cs1 ts1 hg0 with
                | Some (cs, ts, hs, lf) => Some (gd_chunks g ++ cs, tks ++ ts, hs, lf)
                | None => None
                end
            | _, _ => None
            end
          else None
      end
  end.

Lemma hand_guarded_ok : forall R gs cs0 ts0 hg0 cs ts hs c' t' h',
  hand_guarded R gs cs0 ts0 hg0 = Some (cs, ts, hs, (c', t', h')) ->
  guarded_meets R gs cs ts hs /\ Permutation cs0 (cs ++ c') /\ Permutation ts0 (ts ++ t') /\
  Permutation hg0 (hs ++ h').
Proof.
  intros R gs. induction gs as [|g rest IH]; intros cs0 ts0 hg0 cs ts hs c' t' h' H; cbn [hand_guarded] in H.
  - injection H as <- <- <- <- <- <-. split; [constructor|]. split; [reflexivity|split; reflexivity].
  - destruct (remove_one guarded_eqb g hg0) as [hg1|] eqn:Eg.
    + cbv beta iota in H.
      destruct (hand_guarded R rest cs0 ts0 hg1) as [[[[cs1 ts1] hs1] [[c1 t1] h1]]|] eqn:E; [|discriminate H].
      injection H as <- <- <- <- <- <-.
      destruct (IH _ _ _ _ _ _ _ _ _ E) as (Gm & P1 & P2 & P3).
      split; [exact (GMSame R g rest cs1 ts1 hs1 Gm)|]. split; [exact P1|]. split; [exact P2|].
      eapply perm_trans; [exact (remove_one_perm guarded_eqb guarded_eqb_eq g hg0 hg1 Eg)|]. cbn.
      apply perm_skip. exact P3.
    + cbv beta iota in H. destruct (existsb (Nat.eqb (gd_ptr g)) (rs_null R)) eqn:Nl.
      * destruct (IH _ _ _ _ _ _ _ _ _ H) as (Gm & P1 & P2 & P3).
        split; [|split; [exact P1|split; [exact P2|exact P3]]].
        apply GMNull; [|exact Gm]. apply existsb_exists in Nl as (y & Hy & Ey). apply Nat.eqb_eq in Ey.
        rewrite Ey. exact Hy.
      * split_if H B.
        destruct (consume_all chunk_eqb (gd_chunks g) cs0) as [cs1|] eqn:Ec; [|discriminate H].
        destruct (take_tokens (gd_releases g) ts0) as [[tks ts1]|] eqn:Et; [|discriminate H].
        cbv beta iota in H.
        destruct (hand_guarded R rest cs1 ts1 hg0) as [[[[cs2 ts2] hs2] [[c2 t2] h2]]|] eqn:E; [|discriminate H].
        injection H as <- <- <- <- <- <-.
        destruct (IH _ _ _ _ _ _ _ _ _ E) as (Gm & P1 & P2 & P3).
        apply andb_true_iff in B as [B1 B2].
        destruct (take_tokens_ok _ _ _ _ Et) as [F Pt].
        split; [exact (GMProv R g rest cs2 ts2 hs2 tks (mem_b_in _ prov_eqb_eq _ _ B1)
                          (incl_b_incl _ extent_eqb_eq _ _ B2) F Gm)|].
        split; [|split; [|exact P3]].
        -- eapply perm_trans; [exact (consume_all_perm _ chunk_eqb_eq _ _ _ Ec)|]. rewrite <- app_assoc.
           apply Permutation_app_head. exact P1.
        -- eapply perm_trans; [exact Pt|]. rewrite <- app_assoc. apply Permutation_app_head. exact P2.
Qed.

(* hand_over: the authorities given for the required ones, and the frame.
   A stored leaf required is handed over exactly, with what it owns, and the
   others stay in the frame (MEM-071). *)
Definition hand_over_b (R S : rstate) : option (list release * rstate) :=
  match consume_all chunk_eqb (rs_chunks S) (rs_chunks R), take_tokens (rs_releases S) (rs_releases R),
        consume_all stored_eqb (rs_stored S) (rs_stored R) with
  | Some c1, Some (given, t1), Some ss =>
      match hand_guarded R (rs_guarded S) c1 t1 (rs_guarded R) with
      | Some (_, _, _, (c', t', h')) =>
          if facts_within_b S R
          then Some (given, {| rs_chunks := c'; rs_releases := t'; rs_guarded := h'; rs_provs := rs_provs R;
                               rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := ss |})
          else None
      | None => None
      end
  | _, _, _ => None
  end.

Lemma hand_over_b_ok : forall R S given Rf, hand_over_b R S = Some (given, Rf) ->
  hands_over R S given Rf /\ Permutation (rs_stored R) (rs_stored S ++ rs_stored Rf).
Proof.
  intros R S given Rf H. unfold hand_over_b in H.
  destruct (consume_all chunk_eqb (rs_chunks S) (rs_chunks R)) as [c1|] eqn:Ec; [|discriminate H].
  destruct (take_tokens (rs_releases S) (rs_releases R)) as [[g t1]|] eqn:Et; [|discriminate H].
  destruct (consume_all stored_eqb (rs_stored S) (rs_stored R)) as [ss|] eqn:Es; [|discriminate H].
  cbv beta iota in H.
  destruct (hand_guarded R (rs_guarded S) c1 t1 (rs_guarded R)) as [[[[cs ts] hs] [[c' t'] h']]|] eqn:Eh;
    [|discriminate H].
  cbv beta iota in H. split_if H Fw. injection H as <- <-.
  destruct (hand_guarded_ok _ _ _ _ _ _ _ _ _ _ _ Eh) as (Gm & P1 & P2 & P3).
  destruct (take_tokens_ok _ _ _ _ Et) as [F Pt].
  split; [|exact (consume_all_perm _ stored_eqb_eq _ _ _ Es)].
  exists cs, ts, hs. split; [exact Gm|]. split; [exact F|]. cbn [rs_chunks rs_releases rs_guarded].
  split; [|split; [|split; [exact P3|split; [exact (facts_within_b_ok _ _ Fw)|]]]].
  - eapply perm_trans; [exact (consume_all_perm _ chunk_eqb_eq _ _ _ Ec)|]. apply Permutation_app_head. exact P1.
  - eapply perm_trans; [exact Pt|]. apply Permutation_app_head. exact P2.
  - split; [apply incl_refl|split; apply incl_refl].
Qed.

(* ------------------------------------------------------------------------ *)
(* The call (CallRule::run).                                                 *)

(* shape: the arguments, results and instantiation match the summary. *)
Definition call_lengths_b (sm : summary) (args gh : list term) (ptrs : list pvar) (rs svs : list lvar)
    (prs : list pvar) (ins : instantiation) : bool :=
  Nat.eqb (List.length args) (List.length (sm_logical sm)) && Nat.eqb (List.length gh) (List.length (sm_ghosts sm)) &&
  Nat.eqb (List.length ptrs) (sm_pointers sm) && Nat.eqb (List.length (in_regions ins)) (sm_regions sm) &&
  Nat.eqb (List.length (in_generations ins)) (sm_regions sm) && Nat.eqb (List.length (in_fresh ins)) (sm_fresh sm) &&
  Nat.eqb (List.length svs) (List.length rs) && Nat.eqb (List.length prs) (sm_pointer_results sm).

(* check_summary.cpp stored_closed: a summary's stored leaves are closed, so
   that no pointer of the caller holds what they own across the call. *)
Definition closed_leaves_b (S : rstate) : bool := forallb (fun s => is_none (sd_opened s)) (rs_stored S).

Lemma closed_leaves_b_ok : forall S, closed_leaves_b S = true -> closed_leaves S.
Proof.
  intros S H s Hs. unfold closed_leaves_b in H. rewrite forallb_forall in H. exact (is_none_ok _ _ (H s Hs)).
Qed.

(* The regions of the stored leaves' holders. *)
Definition stored_in_b (p : region -> bool) (S : rstate) : bool :=
  forallb (fun s => p (fp_region (ch_fp (sd_holder s)))) (rs_stored S).

Lemma stored_in_b_ok : forall p S, stored_in_b p S = true -> stored_in (fun r => p r = true) S.
Proof.
  intros p S H s Hs. unfold stored_in_b in H. rewrite forallb_forall in H. exact (H s Hs).
Qed.

Lemma stored_in_lt : forall n S, stored_in_b (fun j => j <? n) S = true -> stored_in (fun j => j < n) S.
Proof. intros n S H s Hs. apply Nat.ltb_lt. exact (stored_in_b_ok _ _ H s Hs). Qed.

(* check_summary.cpp summary_well_formed: what the call rule needs of the
   summary's states. *)
Definition summary_shape_b (sm : summary) : bool :=
  guarded_wf_b (sm_pre sm) && ptrs_in_b (fun i => i <? sm_pointers sm) (sm_pre sm) &&
  regions_in_b (fun j => j <? sm_regions sm + sm_fresh sm) (oc_state (sm_normal sm)) &&
  ptrs_in_b (fun i => i <? sm_pointers sm + sm_pointer_results sm) (oc_state (sm_normal sm)) &&
  match sm_exceptional sm with
  | Some oc => regions_in_b (fun j => j <? sm_regions sm + sm_fresh sm) (oc_state oc) &&
               ptrs_in_b (fun i => i <? sm_pointers sm) (oc_state oc)
  | None => true
  end.

Lemma summary_shape_ok : forall sm, summary_shape_b sm = true ->
  guarded_wf (sm_pre sm) /\ ptrs_in (fun i => i < sm_pointers sm) (sm_pre sm) /\
  regions_in (fun j => j < sm_regions sm + sm_fresh sm) (oc_state (sm_normal sm)) /\
  ptrs_in (fun i => i < sm_pointers sm + sm_pointer_results sm) (oc_state (sm_normal sm)) /\
  (forall oc, sm_exceptional sm = Some oc ->
     regions_in (fun j => j < sm_regions sm + sm_fresh sm) (oc_state oc) /\
     ptrs_in (fun i => i < sm_pointers sm) (oc_state oc)).
Proof.
  intros sm H. unfold summary_shape_b in H. rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
  split; [exact (guarded_wf_b_ok _ H1)|]. split; [exact (ptrs_in_lt _ _ H2)|].
  split; [exact (regions_in_lt _ _ H3)|]. split; [exact (ptrs_in_lt _ _ H4)|].
  intros oc E. rewrite E in H5. cbv beta iota in H5. apply andb_true_iff in H5 as [H6 H7].
  split; [exact (regions_in_lt _ _ H6)|exact (ptrs_in_lt _ _ H7)].
Qed.

(* The same for the summary's stored leaves (MEM-071). *)
Definition summary_stored_b (sm : summary) : bool :=
  closed_leaves_b (sm_pre sm) && closed_leaves_b (oc_state (sm_normal sm)) &&
  stored_in_b (fun j => j <? sm_regions sm + sm_fresh sm) (oc_state (sm_normal sm)) &&
  match sm_exceptional sm with
  | Some oc => closed_leaves_b (oc_state oc) &&
               stored_in_b (fun j => j <? sm_regions sm + sm_fresh sm) (oc_state oc)
  | None => true
  end.

Lemma summary_stored_ok : forall sm, summary_stored_b sm = true ->
  closed_leaves (sm_pre sm) /\ closed_leaves (oc_state (sm_normal sm)) /\
  stored_in (fun j => j < sm_regions sm + sm_fresh sm) (oc_state (sm_normal sm)) /\
  (forall oc, sm_exceptional sm = Some oc ->
     closed_leaves (oc_state oc) /\ stored_in (fun j => j < sm_regions sm + sm_fresh sm) (oc_state oc)).
Proof.
  intros sm H. unfold summary_stored_b in H. rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
  split; [exact (closed_leaves_b_ok _ H1)|]. split; [exact (closed_leaves_b_ok _ H2)|].
  split; [exact (stored_in_lt _ _ H3)|].
  intros oc E. rewrite E in H4. cbv beta iota in H4. apply andb_true_iff in H4 as [H5 H6].
  split; [exact (closed_leaves_b_ok _ H5)|exact (stored_in_lt _ _ H6)].
Qed.

(* places and results: the variables a call writes and the fresh regions. *)
Definition call_vars_b (nreg : nat) (G : list prop) (R Rf : rstate) (args gh : list term) (ptrs : list pvar)
    (rs svs : list lvar) (prs : list pvar) (fresh : list region) (rm : list (region * generation)) : bool :=
  nodup_b rs && nodup_b svs && nodup_b prs && nodup_b fresh &&
  forallb (fun s => negb (existsb (Nat.eqb s) rs) && negb (state_mentions Rf s) && negb (context_mentions G s) &&
                    negb (existsb (term_mentions s) (args ++ gh))) svs &&
  forallb (fun p => negb (existsb (Nat.eqb p) ptrs) && unguarded_b Rf p) prs &&
  forallb (fun f => negb (existsb (Nat.eqb f) (map fst rm)) && Nat.leb nreg f) fresh &&
  regions_in_b (fun r => negb (existsb (Nat.eqb r) fresh)) Rf &&
  forallb (fun t => negb (existsb (Nat.eqb (rl_region t)) fresh)) (rs_releases R).

(* What the call may not touch of the stored leaves its frame keeps: no holder
   mentions a variable an old value is saved in, none is open with a pointer
   result, and none is of a fresh region. *)
Definition call_stored_b (Rf : rstate) (svs : list lvar) (prs : list pvar) (fresh : list region) : bool :=
  forallb (fun s => negb (holders_mention Rf s)) svs && forallb (unopened_b Rf) prs &&
  stored_in_b (fun r => negb (existsb (Nat.eqb r) fresh)) Rf.

Lemma call_stored_b_ok : forall Rf svs prs fresh, call_stored_b Rf svs prs fresh = true ->
  (forall s, In s svs -> holders_mention Rf s = false) /\ (forall p, In p prs -> unopened Rf p) /\
  stored_in (fun r => ~ In r fresh) Rf.
Proof.
  intros Rf svs prs fresh H. unfold call_stored_b in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  rewrite forallb_forall in H1, H2.
  split; [intros s Hs; apply negb_true_iff; exact (H1 s Hs)|].
  split; [intros p Hp; exact (unopened_b_ok _ _ (H2 p Hp))|].
  intros s Hs. exact (not_in_b _ _ (stored_in_b_ok _ _ H3 s Hs)).
Qed.

(* MEM-062 at a call (places, results). *)
Definition unnamed_versions_b (tbl : list (version * lvar)) (vm : list version) (S : rstate) : bool :=
  forallb (fun ch => is_none (contents_of tbl (vmap_version vm (ch_version ch)))) (held_chunks S).

Definition call_contents_b (tbl : list (version * lvar)) (sm : summary) (rs svs : list lvar) (vm : list version)
    : bool :=
  forallb (unnamed_b tbl) rs && forallb (unnamed_b tbl) svs && unnamed_versions_b tbl vm (oc_state (sm_normal sm)) &&
  match sm_exceptional sm with Some oc => unnamed_versions_b tbl vm (oc_state oc) | None => true end.

Lemma unnamed_versions_ok : forall tbl vm S, unnamed_versions_b tbl vm S = true ->
  forall ch, In ch (held_chunks S) -> contents_of tbl (vmap_version vm (ch_version ch)) = None.
Proof.
  intros tbl vm S H ch Hch. unfold unnamed_versions_b in H. rewrite forallb_forall in H.
  exact (is_none_ok _ _ (H ch Hch)).
Qed.

Lemma call_contents_b_ok : forall tbl sm rs svs vm, call_contents_b tbl sm rs svs vm = true ->
  call_contents_ok tbl sm rs svs vm.
Proof.
  intros tbl sm rs svs vm H. unfold call_contents_b in H. rewrite !andb_true_iff in H.
  destruct H as [[[H1 H2] H3] H4]. rewrite forallb_forall in H1, H2.
  split; [intros x Hx; exact (unnamed_b_unnamed _ _ (H1 x Hx))|].
  split; [intros x Hx; exact (unnamed_b_unnamed _ _ (H2 x Hx))|].
  split; [exact (unnamed_versions_ok _ _ _ H3)|].
  intros oc E. rewrite E in H4. cbv beta iota in H4. exact (unnamed_versions_ok _ _ _ H4).
Qed.

Definition check_call (tbl : list (version * lvar)) (nreg : nat) (sm : summary) (G : list prop) (R : rstate)
    (inst : option instantiation) (op : operation) : option (list (option prop) * list (edge_kind * node_state)) :=
  match op, inst with
  | OCall k args ptrs rs svs prs, Some ins =>
      let gh := in_logical ins in
      let rm := combine (in_regions ins) (in_generations ins) in
      let S := vmap_state (in_versions ins) (inst_state (args ++ gh) rm ptrs (sm_pre sm)) in
      match hand_over_b R S with
      | Some (given, Rf) =>
          if call_lengths_b sm args gh ptrs rs svs prs ins && summary_shape_b sm &&
             call_vars_b nreg G R Rf args gh ptrs rs svs prs (in_fresh ins) rm &&
             call_contents_b tbl sm rs svs (in_versions ins) &&
             summary_stored_b sm && call_stored_b Rf svs prs (in_fresh ins)
          then Some (map (fun P => Some (subst_prop (args ++ gh) 0 P)) (sm_preconditions sm),
                     [(ENormal, call_normal_s sm G (args ++ gh) ptrs rs svs prs rm (in_fresh ins) (in_versions ins) Rf
                                  (recorded given (rs_releases S)));
                      (EExceptional, call_thrown_s sm G (args ++ gh) ptrs rs svs prs rm (in_fresh ins)
                                       (in_versions ins) Rf (recorded given (rs_releases S)))])
          else None
      | None => None
      end
  | _, _ => None
  end.

(* MEM-021/MEM-022 for a call: what the procedure accepts is a derivation of
   the call rule with the hand-over alternatives and of the stored leaves, its
   ghost arguments the instantiation's, its fresh regions at or above nreg
   (the caller's contract's regions). *)
Theorem check_call_given : forall tbl nreg sm G R inst k args ptrs rs svs prs ow outs,
  check_call tbl nreg sm G R inst (OCall k args ptrs rs svs prs) = Some (ow, outs) ->
  exists ins, inst = Some ins /\
    call_rule_g tbl (in_fresh ins) k sm (in_logical ins) G R (OCall k args ptrs rs svs prs) ow outs /\
    (forall r, In r (in_fresh ins) -> nreg <= r).
Proof.
  intros tbl nreg sm G R inst k args ptrs rs svs prs ow outs H. cbn [check_call] in H.
  destruct inst as [ins|]; [|discriminate H]. cbv beta iota zeta in H.
  set (S := vmap_state (in_versions ins) (inst_state (args ++ in_logical ins)
                (combine (in_regions ins) (in_generations ins)) ptrs (sm_pre sm))) in *.
  destruct (hand_over_b R S) as [[given Rf]|] eqn:Eh; [|discriminate H]. cbv beta iota in H.
  split_if H B. injection H as <- <-.
  rewrite !andb_true_iff in B. destruct B as [[[[[B1 B2] B3] B4] B5] B6].
  destruct (hand_over_b_ok _ _ _ _ Eh) as [Ho Ps].
  destruct (summary_stored_ok sm B5) as (Clp & Cln & Rn & Cle). destruct (call_stored_b_ok _ _ _ _ B6) as (Hm & Un & Fr).
  unfold call_lengths_b in B1. rewrite !andb_true_iff in B1.
  destruct B1 as [[[[[[[L1 L2] L3] L4] L5] L6] L7] L8].
  apply Nat.eqb_eq in L1, L2, L3, L4, L5, L6, L7, L8.
  assert (Lrm : List.length (combine (in_regions ins) (in_generations ins)) = sm_regions sm)
    by (rewrite length_combine; lia).
  destruct (summary_shape_ok sm B2) as (Wf & Pn & Sn & Spn & Se).
  unfold call_vars_b in B3. rewrite !andb_true_iff in B3.
  destruct B3 as [[[[[[[[V1 V2] V3] V4] V5] V6] V7] V8] V9].
  rewrite forallb_forall in V5, V6, V7, V9.
  exists ins. split; [reflexivity|]. split.
  - apply (RCallStored tbl (in_fresh ins) k sm (in_logical ins) G R args ptrs rs svs prs
             (combine (in_regions ins) (in_generations ins)) (in_versions ins) Rf given);
      try assumption.
    + exact (nodup_b_ok _ V1).
    + exact (nodup_b_ok _ V2).
    + exact (nodup_b_ok _ V3).
    + exact (nodup_b_ok _ V4).
    + intros s Hs. specialize (V5 s Hs). rewrite !andb_true_iff in V5. destruct V5 as [[[S1 S2] S3] S4].
      apply negb_true_iff in S2, S3, S4. split; [exact (not_in_b _ _ S1)|]. split; [exact S2|]. split; [exact S3|exact S4].
    + intros p Hp. specialize (V6 p Hp). apply andb_true_iff in V6 as [P1 P2].
      split; [exact (not_in_b _ _ P1)|exact (unguarded_b_ok _ _ P2)].
    + intros f Hf. specialize (V7 f Hf). apply andb_true_iff in V7 as [F1 _]. exact (not_in_b _ _ F1).
    + refine (regions_in_impl _ _ _ _ (regions_in_b_ok _ _ V8)). intros r E. exact (not_in_b _ _ E).
    + apply Forall_forall. intros t Ht. exact (not_in_b _ _ (V9 t Ht)).
    + exact (call_contents_b_ok _ _ _ _ _ B4).
  - intros r Hr. specialize (V7 r Hr). apply andb_true_iff in V7 as [_ F2]. apply Nat.leb_le. exact F2.
Qed.

Theorem check_call_sound : forall tbl nreg sm G R inst k args ptrs rs svs prs ow outs,
  check_call tbl nreg sm G R inst (OCall k args ptrs rs svs prs) = Some (ow, outs) ->
  exists fresh, call_rule_s tbl fresh k sm G R (OCall k args ptrs rs svs prs) ow outs /\
    (forall r, In r fresh -> nreg <= r).
Proof.
  intros tbl nreg sm G R inst k args ptrs rs svs prs ow outs H.
  destruct (check_call_given _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (ins & _ & Rule & Fr).
  exists (in_fresh ins). split; [exists (in_logical ins); exact Rule|exact Fr].
Qed.

(* ------------------------------------------------------------------------ *)
(* Returns and unwinds (derive_exit).                                        *)

(* The fresh regions a return hands back: the instantiation's, none where
   the certificate gives none. *)
Definition exit_fresh (inst : option instantiation) : list region :=
  match inst with Some ins => in_fresh ins | None => [] end.

Definition check_exit (sm : summary) (R : rstate) (inst : option instantiation) (op : operation)
    : option (list (option prop)) :=
  match op with
  | OReturn ts qs =>
      if Nat.eqb (List.length ts) (List.length (sm_logical_results sm)) &&
         Nat.eqb (List.length qs) (sm_pointer_results sm) && Nat.eqb (List.length (exit_fresh inst)) (sm_fresh sm) &&
         same_linear_b R (exit_state sm (params_ml (sm_params sm) ++ ts) (exit_fresh inst)
                                     (seq 0 (sm_pointers sm) ++ qs) (oc_state (sm_normal sm))) &&
         facts_within_b (exit_state sm (params_ml (sm_params sm) ++ ts) (exit_fresh inst)
                                    (seq 0 (sm_pointers sm) ++ qs) (oc_state (sm_normal sm))) R &&
         same_stored_b R (exit_state sm (params_ml (sm_params sm) ++ ts) (exit_fresh inst)
                                     (seq 0 (sm_pointers sm) ++ qs) (oc_state (sm_normal sm)))
      then Some (map (fun P => Some (subst_prop (params_ml (sm_params sm) ++ ts) 0 P)) (oc_facts (sm_normal sm)))
      else None
  | OUnwind =>
      match sm_exceptional sm with
      | Some oc =>
          if Nat.eqb (List.length (exit_fresh inst)) (sm_fresh sm) &&
             same_linear_b R (exit_state sm (params_ml (sm_params sm)) (exit_fresh inst) (seq 0 (sm_pointers sm))
                                         (oc_state oc)) &&
             facts_within_b (exit_state sm (params_ml (sm_params sm)) (exit_fresh inst) (seq 0 (sm_pointers sm))
                                        (oc_state oc)) R &&
             same_stored_b R (exit_state sm (params_ml (sm_params sm)) (exit_fresh inst) (seq 0 (sm_pointers sm))
                                         (oc_state oc))
          then Some (map (fun P => Some (subst_prop (params_ml (sm_params sm)) 0 P)) (oc_facts oc))
          else None
      | None => Some [Some PFalse]
      end
  | _ => None
  end.

Theorem check_exit_sound : forall sm R inst op ow, check_exit sm R inst op = Some ow -> exit_rule_s sm R op ow.
Proof.
  intros sm R inst op ow H.
  destruct op; cbn [check_exit] in H; try discriminate H; cbn [exit_rule_s].
  - split_if H B. injection H as <-. rewrite !andb_true_iff in B. destruct B as [[[[[B1 B2] B3] B4] B5] B6].
    apply Nat.eqb_eq in B1, B2, B3. exists (exit_fresh inst).
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [exact (same_linear_b_ok _ _ B4)|]. split; [exact (facts_within_b_ok _ _ B5)|].
    split; [exact (same_stored_b_ok _ _ B6)|reflexivity].
  - destruct (sm_exceptional sm) as [oc|] eqn:Eo.
    + split_if H B. injection H as <-. rewrite !andb_true_iff in B. destruct B as [[[B1 B2] B3] B4].
      apply Nat.eqb_eq in B1. left. exists oc, (exit_fresh inst). split; [reflexivity|]. split; [exact B1|].
      split; [exact (same_linear_b_ok _ _ B2)|]. split; [exact (facts_within_b_ok _ _ B3)|].
      split; [exact (same_stored_b_ok _ _ B4)|reflexivity].
    + injection H as <-. right. split; reflexivity.
Qed.
