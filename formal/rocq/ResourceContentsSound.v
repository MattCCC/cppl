(* The contents of a version (docs/SPEC.md MEM-062) through every rule, ghost
   step and arrival, and through a whole execution prefix (MEM-023).

   rules_sound_c: every rule of ResourceJudgment.rule with the function's
   contents table is sound with contents (rule_sound_c): from a valid state
   whose named contents hold (contents_ok), each transition whose named
   stores are the lowering's (stores_named) keeps every block, the leaf values
   of the frame's initialized chunks (frame_keeps), and reaches an outcome
   that is valid, whose named contents hold, and whose context holds; for a
   Read that context includes the equality MEM-062 adds. Assume needs its
   boundary to keep the interpretation of every region the state holds a
   chunk of (the trust assumption boundary_keeps, with region_held).

   prefix_sound_c: a complete certificate whose nodes are sound with contents
   and whose edges are sound (ghost steps and arrival) keeps, along every
   finite execution prefix, validity, contents_ok, the context (every read
   fact included) and the frame's leaf values, and reaches no undefined
   operation. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceAllocSound ResourceAccessSound
  ResourceGhostSound ResourceLocalSound ResourceCertificateCoverage ResourceComposition ResourceContents.

Open Scope Z_scope.

(* A region the state holds a chunk of, guarded ones included. *)
Definition region_held (R : rstate) (r : region) : Prop := exists ch, In ch (held_chunks R) /\ fp_region (ch_fp ch) = r.

Section ContentsSound.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* From a rule's soundness with validity (lane 5) and its contents on each
   transition. *)
Lemma sound_c_of_k : forall tbl (keep0 keep : region -> Prop) G R op ow ow0 outs,
  (forall r, keep r -> keep0 r) -> ~ is_call op -> (forall rho, owed_all I rho ow -> owed_all I rho ow0) ->
  rule_sound_k I call_defined call_step keep0 G R op ow0 outs ->
  (forall iota rho M F e rho' M' s iota', machine_ok M -> valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
     owed_all I rho ow -> step I call_step rho M op e rho' M' -> stores_named tbl rho M op M' ->
     out_for outs e = Some s -> (forall r, keep0 r -> iota' r = iota r) ->
     frame_keeps F (mc_mem M) (mc_mem M') /\ contents_ok I tbl iota' rho' M' (ns_resources s)) ->
  rule_sound_c I call_defined call_step tbl keep G R op ow outs.
Proof.
  intros tbl keep0 keep G R op ow ow0 outs Sub Nc Ow H C iota rho M F Ok V Cn SG OW.
  destruct (H iota rho M F Ok V SG (Ow rho OW)) as [D N]. split; [exact D|].
  intros e rho' M' St Sn. destruct (N e rho' M' St) as (s & Hs & S1 & O1 & iota' & Kp & V1).
  destruct (C iota rho M F e rho' M' s iota' Ok V Cn OW St Sn Hs Kp) as [Fk C1].
  split; [exact (step_keeps I call_step rho M op e rho' M' Ok Nc St)|]. split; [exact Fk|].
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (Sub r Hr))|]. split; [exact V1|exact C1].
Qed.

Lemma sound_c_true : forall tbl (keep : region -> Prop) G R op ow ow0 outs,
  ~ is_call op -> (forall rho, owed_all I rho ow -> owed_all I rho ow0) ->
  rule_sound_k I call_defined call_step (fun _ => True) G R op ow0 outs ->
  (forall iota rho M F e rho' M' s, machine_ok M -> valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
     owed_all I rho ow -> step I call_step rho M op e rho' M' -> stores_named tbl rho M op M' ->
     out_for outs e = Some s ->
     frame_keeps F (mc_mem M) (mc_mem M') /\ contents_ok I tbl iota rho' M' (ns_resources s)) ->
  rule_sound_c I call_defined call_step tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow ow0 outs Nc Ow H C.
  apply (sound_c_of_k tbl (fun _ => True) keep G R op ow ow0 outs); [intros; exact Logic.I|exact Nc|exact Ow|exact H|].
  intros iota rho M F e rho' M' s iota' Ok V Cn OW St Sn Hs Ki.
  destruct (C iota rho M F e rho' M' s Ok V Cn OW St Sn Hs) as [Fk C1]. split; [exact Fk|].
  apply (contents_ext I tbl iota iota'); [intros r; exact (Ki r Logic.I)|exact C1].
Qed.

(* The steps that change one pointer variable only. *)
Lemma step_set_ptr : forall rho M op e rho' M' res,
  step I call_step rho M op e rho' M' ->
  match op with
  | OLaunder r _ _ _ | OOffset r _ _ | OMember r _ _ _ _ | OCopy r _ | ONull r | OReadPointer r _ _ => r = res
  | _ => False
  end ->
  e = ENormal /\ rho' = rho /\ exists v, M' = set_ptr M res v.
Proof.
  intros rho M op e rho' M' res S H. destruct S; cbn in H; try contradiction; subst;
    (split; [reflexivity|split; [reflexivity|eexists; reflexivity]]).
Qed.

Ltac ptr_contents res :=
  let iota := fresh "iota" in let rho := fresh "rho" in let M := fresh "M" in let F := fresh "F" in
  let e := fresh "e" in let rho' := fresh "rho'" in let M' := fresh "M'" in let sn := fresh "sn" in
  let Ok := fresh "Ok" in let V := fresh "V" in let Cn := fresh "Cn" in let OW := fresh "OW" in
  let St := fresh "St" in let Sn := fresh "Sn" in let Hs := fresh "Hs" in let x := fresh "x" in
  intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs;
  destruct (step_set_ptr rho M _ e rho' M' res St eq_refl) as (-> & -> & x & ->);
  cbn [out_for edge_kind_eqb] in Hs; injection Hs as <-; cbn [ns_resources nstate];
  split; [apply frame_keeps_refl|];
  apply (contents_ptr I _ _ _ _ _ _ _ Cn); [reflexivity|reflexivity| |reflexivity].

(* MEM-016 with MEM-062 for every rule of the operations other than Call,
   Return and Unwind. *)
Theorem rules_sound_c : forall tbl (keep : region -> Prop) G R op ow outs, rule tbl G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary ->
     boundary_keeps I (fun r => keep r \/ region_held R r) R granted) ->
  (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> ~ keep r) ->
  rule_sound_c I call_defined call_step tbl keep G R op ow outs.
Proof.
  intros tbl keep G R op ow outs H B A.
  assert (Same : forall (ow0 : list (option prop)) rho, owed_all I rho ow0 -> owed_all I rho ow0) by (intros; assumption).
  destruct H.
  - (* Assign *)
    eapply (sound_c_true tbl keep G R _ [] [] _); [intros C; exact C|exact (Same _)|apply assign_sound_k; assumption|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    inversion St; subst. cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-. cbn [ns_resources nstate].
    split; [apply frame_keeps_refl|].
    apply (assign_contents_any I); [assumption|assumption| |assumption|exact Cn].
    intros ch Hin. apply H4. exact (open_in_held _ R ch Hin).
  - (* Branch *)
    eapply (sound_c_true tbl keep G R _ [] [] _); [intros C; exact C|exact (Same _)|apply branch_sound_k|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    inversion St; subst; cbn [out_for edge_kind_eqb] in Hs; injection Hs as <-;
      (split; [apply frame_keeps_refl|exact Cn]).
  - (* TestNull *)
    eapply (sound_c_true tbl keep G R _ [] [] _); [intros C; exact C|exact (Same _)|apply testnull_sound_k|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    split; [inversion St; subst; apply frame_keeps_refl|].
    exact (testnull_contents I call_step tbl R p iota rho M e rho' M' G sn St Cn Hs).
  - (* Acquire *)
    eapply (sound_c_of_k tbl (fun r' => r' <> r) keep G R _ _ _ _).
    + intros r' Hk E. subst r'. exact (A res r st f d n s mn eq_refl Hk).
    + intros C; exact C.
    + exact (Same _).
    + apply acquire_sound_k; assumption.
    + intros iota rho M F e rho' M' sn iota' Ok V Cn OW St Sn Hs Ki.
      destruct (acquire_contents I call_step tbl R res r st f d n s mn iota iota' rho M e rho' M' G sn Ok H H0 Ki St Cn Hs)
        as [K C1].
      split; [exact (values_kept_frame F _ _ K)|exact C1].
  - (* Begin *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply begin_sound_k; eassumption|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    pose proof (step_begin_inv I call_step _ _ _ _ _ _ _ _ _ _ _ St) as (-> & _).
    cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-. cbn [ns_resources nstate].
    split; [exact (begin_frame I call_step R res p n s est v k f c iota rho M F rho' M' V H H0 H2 OW St)|].
    exact (begin_contents I call_step tbl R res p n s est v k f c iota rho M F rho' M' V Cn H H0 H2 H4 OW H5 St Sn).
  - (* Read *)
    intros iota rho M F Ok V Cn SG OW.
    destruct (read_sound_k I call_defined call_step G R t sv p n v k f c H H0 H1 H2 H3 H4 H5 iota rho M F Ok V SG OW)
      as [D Nx].
    split; [exact D|]. intros e rho' M' St Sn.
    destruct (Nx e rho' M' St) as (s0 & Hs0 & S1 & O1 & iota' & Kp & V1).
    destruct (read_step_contents I call_step tbl R t sv p n v k f c ot iota rho M F e rho' M' V Cn H H0 H2 H3 H4 H6 H7
                OW St) as [Fact C1].
    pose proof (step_read_value_inv I call_step rho M t sv p n v e rho' M' St) as (Ee & EM & _). subst e M'.
    cbn [out_for edge_kind_eqb] in Hs0. injection Hs0 as <-.
    split; [apply mem_keeps_refl|]. split; [apply frame_keeps_refl|].
    eexists. split; [reflexivity|]. cbn [ns_context ns_resources nstate] in S1, V1 |- *.
    split; [apply sat_app; split; [exact S1|exact Fact]|]. split; [exact O1|].
    exists iota'. split; [intros r _; exact (Kp r Logic.I)|]. split; [exact V1|].
    apply (contents_ext I tbl iota iota'); [intros r; exact (Kp r Logic.I)|exact C1].
  - (* ReadPointer *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply read_pointer_sound_k; eassumption|].
    ptr_contents t. apply unguarded_set_ptr. assumption.
  - (* Write *)
    eapply (sound_c_true tbl keep G R _ _ (owe_access c f n) _); [intros C; exact C| |eapply write_sound_k; eassumption|].
    { intros rho OW. unfold owed_all in OW |- *. apply Forall_app in OW. exact (proj1 OW). }
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    unfold owed_all in OW. apply Forall_app in OW as [OWa OWn].
    pose proof (step_write_inv I call_step _ _ _ _ _ _ _ _ St) as (-> & _).
    cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-. cbn [ns_resources nstate].
    split; [exact (write_frame I call_step R p n v k f c iota rho M F rho' M' V H H0 H2 OWa St)|].
    apply (write_contents I call_step tbl R p n v k f c iota rho M F rho' M' V Cn H H0 H2 OWa); [|exact St|exact Sn].
    intros x0 Hx. split; [exact (H4 x0 Hx)|]. unfold named_owes in OWn. rewrite Hx in OWn. exact OWn.
  - (* End *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply end_sound_k; eassumption|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    destruct (end_contents I call_step tbl R p n v k f c iota rho M F e rho' M' V H H0 St Cn) as (_ & K & C1).
    pose proof (step_end_inv I call_step _ _ _ _ _ _ _ _ St) as (-> & _).
    cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-.
    split; [exact (values_kept_frame F _ _ K)|exact C1].
  - (* Release *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply release_sound_k; eassumption|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    destruct (release_contents I call_step tbl R p fm d k j iota rho M e rho' M' St Cn) as (_ & K & C1).
    pose proof (step_release_inv I call_step _ _ _ _ _ _ _ _ St) as (-> & _).
    cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-.
    split; [exact (values_kept_frame F _ _ K)|exact C1].
  - (* Launder *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply launder_sound_k; eassumption|].
    ptr_contents res. apply unguarded_set_ptr. assumption.
  - (* Offset *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply offset_sound_k; eassumption|].
    ptr_contents res. apply unguarded_set_ptr. assumption.
  - (* Member *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|eapply member_sound_k; eassumption|].
    ptr_contents res. apply unguarded_set_ptr. assumption.
  - (* Copy of a pointer to itself *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|apply copy_same_sound_k|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    inversion St; subst. cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-. cbn [ns_resources nstate].
    split; [apply frame_keeps_refl|].
    apply (contents_ptr I _ _ _ _ _ _ _ Cn); [reflexivity|reflexivity| |reflexivity].
    apply Forall_forall. intros g _. cbn [set_ptr mc_ptr].
    match goal with |- context [Nat.eqb (gd_ptr g) ?q] => destruct (Nat.eqb_spec (gd_ptr g) q) as [->|_] end;
      reflexivity.
  - (* Copy *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|apply copy_sound_k; assumption|].
    ptr_contents res. apply unguarded_set_ptr. assumption.
  - (* Null *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|apply null_sound_k; assumption|].
    ptr_contents res. apply unguarded_set_ptr. assumption.
  - (* Assume *)
    eapply (sound_c_of_k tbl (fun r => keep r \/ region_held R r) keep G R _ [] [] _).
    + intros r Hr. left. exact Hr.
    + intros C; exact C.
    + exact (Same _).
    + apply assume_sound_k. exact (B granted boundary eq_refl).
    + intros iota rho M F e rho' M' sn iota' Ok V Cn OW St Sn Hs Ki.
      inversion St; subst. cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-. cbn [ns_resources nstate].
      split; [apply frame_keeps_refl|].
      apply (assume_contents_in I tbl R granted iota iota' _ _ H); [|exact Cn].
      intros ch Hch. apply Ki. right. exists ch. split; [exact Hch|reflexivity].
  - (* Terminate *)
    eapply (sound_c_true tbl keep G R _ [] [] []); [intros C; exact C|exact (Same _)|apply terminate_sound_k|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St. inversion St.
  - (* Require *)
    eapply (sound_c_true tbl keep G R _ _ _ _); [intros C; exact C|exact (Same _)|apply require_sound_k|].
    intros iota rho M F e rho' M' sn Ok V Cn OW St Sn Hs.
    inversion St; subst. cbn [out_for edge_kind_eqb] in Hs. injection Hs as <-.
    split; [apply frame_keeps_refl|exact Cn].
Qed.

(* ------------------------------------------------------------------------ *)
(* A whole execution prefix.                                                 *)

Definition certificate_sound_c (fc : function_certificate) : Prop :=
  forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
    exists ow outs,
      rule_sound_c I call_defined call_step (fn_contents (fc_program fc)) (fun _ => False)
        (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
      entails I (ns_context (np_input np)) (fun rho => owed_all I rho ow) /\
      forall j ed, nth_error (n_edges nd) j = Some ed ->
        exists s, out_for outs (e_kind ed) = Some s /\
          forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
            edge_proof_sound I fc ep s (e_target ed).

(* What holds at every node an execution reaches, the named contents
   included. *)
Definition invariant_c (fc : function_certificate) (F : frame) (n : nat) (rho : list (val Abs)) (M : machine) : Prop :=
  exists np, nth_error (fc_nodes fc) n = Some np /\ machine_ok M /\
    (exists iota, valid_in I iota rho M (ns_resources (np_input np)) F /\
                  contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np))) /\
    sat I rho (ns_context (np_input np)).

(* An edge proof keeps contents: its ghost steps and its arrival. *)
Lemma edge_contents : forall fc ep s t tbl iota rho M,
  edge_proof_sound I fc ep s t -> tbl = fn_contents (fc_program fc) -> ep_infeasible ep = false ->
  sat I rho (ns_context s) -> contents_ok I tbl iota rho M (ns_resources s) ->
  exists np, nth_error (fc_nodes fc) t = Some np /\ contents_ok I tbl iota rho M (ns_resources (np_input np)).
Proof.
  intros fc ep s t tbl iota rho M E -> Inf SG Cn. unfold edge_proof_sound in E. rewrite Inf in E.
  destruct E as (ow & R' & np & Gs & Ht & Ent & Same & _).
  destruct (Ent rho SG) as [Ow _]. exists np. split; [exact Ht|].
  apply (arrive_contents I _ iota rho M R'); [exact Same|].
  exact (ghosts_contents I _ _ _ _ _ Gs iota rho M Cn Ow).
Qed.

Lemma invariant_c_step : forall fc F n rho M nd j ed rho1 M1,
  structurally_covered fc = true -> certificate_sound_c fc -> invariant_c fc F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I call_step rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  frame_keeps F (mc_mem M) (mc_mem M1) /\ invariant_c fc F (e_target ed) rho1 M1.
Proof.
  intros fc F n rho M nd j ed rho1 M1 C S (np & Hnp & Ok & (iota & V & Cn) & SG) Hn Hj St Sn.
  destruct (S n nd np Hn Hnp) as (ow & outs & RS & D & Edges).
  destruct (RS iota rho M F Ok V Cn SG (D rho SG)) as [_ Next].
  destruct (Next _ _ _ St Sn) as (_ & Fk & s & Hs & SG1 & Ok1 & iota1 & _ & V1 & C1).
  split; [exact Fk|].
  destruct (Edges j ed Hj) as (s' & Hs' & Eps). rewrite Hs in Hs'. injection Hs' as <-.
  destruct (covered_edge_proof fc n nd j ed C Hn Hj) as (ep & Inep & En & Ej).
  pose proof (Eps ep Inep En Ej) as E.
  destruct (ep_infeasible ep) eqn:Inf.
  - exfalso. unfold edge_proof_sound in E. rewrite Inf in E. exact (E rho1 SG1).
  - destruct (edge_contents fc ep s (e_target ed) _ iota1 rho1 M1 E eq_refl Inf SG1 C1) as (npc & Htc & Ct).
    unfold edge_proof_sound in E. rewrite Inf in E.
    destruct E as (ow' & R' & npt & Gs & Ht & Ent & Same & Within).
    rewrite Ht in Htc. injection Htc as <-.
    destruct (Ent rho1 SG1) as [Ow' SGt].
    exists npt. split; [exact Ht|]. split; [exact Ok1|]. split; [|exact SGt].
    exists iota1. split; [|exact Ct].
    apply (valid_in_arrive I iota1 rho1 M1 R' _ F Same Within).
    exact (ghosts_sound I _ _ _ _ _ Gs iota1 rho1 M1 F V1 Ow').
Qed.

(* MEM-023 with MEM-062: every finite prefix of execution from a state
   satisfying the invariant keeps it (validity, the named contents, the
   context with every fact a Read added), keeps the leaf values of the
   frame's initialized chunks, and reaches no undefined operation. *)
Theorem prefix_sound_c : forall fc F n0 rho0 M0 n rho M,
  structurally_covered fc = true -> certificate_sound_c fc -> invariant_c fc F n0 rho0 M0 ->
  exec I call_step (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_c fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I call_defined rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M C S Inv0 X.
  induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn X IH].
  - split; [exact Inv0|]. split; [apply frame_keeps_refl|]. intros nd Hn.
    destruct Inv0 as (np & Hnp & Ok & (iota & V & Cn) & SG).
    destruct (S n nd np Hn Hnp) as (ow & outs & RS & D & _).
    exact (proj1 (RS iota rho M F Ok V Cn SG (D rho SG))).
  - destruct (invariant_c_step fc F n rho M nd j ed rho1 M1 C S Inv0 Hn Hj St Sn) as [Fk Inv1].
    destruct (IH Inv1) as (Inv2 & Fk2 & D2). split; [exact Inv2|]. split; [|exact D2].
    exact (frame_keeps_trans F _ _ _ Fk Fk2).
Qed.

End ContentsSound.
