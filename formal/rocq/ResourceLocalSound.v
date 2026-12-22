(* Soundness of the remaining rules that need no summary (docs/SPEC.md
   MEM-016, MEM-020, MEM-022): Assign, Branch, Copy, Null, Assume,
   Terminate and Require, and the soundness of every rule of ResourceJudgment.rule
   (rules_sound). Assume grants what a trusted boundary grants: its soundness
   is the boundary's trust assumption (boundary_holds), recorded as such by
   the checker. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceAllocSound ResourceAccessSound.

Open Scope Z_scope.

Section Local.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Theorem assign_sound_k : forall G R t v s T,
  t <> s -> state_mentions R s = false -> context_mentions G s = false -> term_mentions s v = false ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OAssign t v s) []
    [(ENormal, nstate (rename_context [(t, s)] G ++ [PEq T (Var t) (rename_term [(t, s)] v)])
                      (rename_state [(t, s)] R))].
Proof.
  intros G R t v s T Ne Ms Mg Mv iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
  split.
  - apply sat_app. split.
    + apply (proj2 (sat_rename I [(t, s)] rho _ G (agree_rebind t s rho _ _ Ne Mg))). exact SG.
    + constructor; [|constructor]. cbn [holds].
      rewrite (eval_rename I [(t, s)] rho _ v (agree_rebind t s rho (eval Abs I rho v) _ Ne Mv)).
      cbn [eval]. unfold rebind. rewrite nth_update, Nat.eqb_refl. reflexivity.
  - split; [exact Ok|]. exists iota. split; [intros ? ?; reflexivity|].
    exact (valid_in_rename I iota [(t, s)] rho _ _ R F (agree_rebind t s rho _ _ Ne Ms) V).
Qed.

Theorem branch_sound_k : forall G R c,
  rule_sound_k I call_defined call_step (fun _ => True) G R (OBranch c) []
    [(ETrue, nstate (G ++ [c]) R); (EFalse, nstate (G ++ [PImp c PFalse]) R)].
Proof.
  intros G R c iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  - eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
    split; [apply sat_app; split; [exact SG|constructor; [assumption|constructor]]|].
    split; [exact Ok|]. exists iota. split; [intros ? ?; reflexivity|]. exact V.
  - eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
    split; [apply sat_app; split; [exact SG|constructor; [cbn [holds]; assumption|constructor]]|].
    split; [exact Ok|]. exists iota. split; [intros ? ?; reflexivity|]. exact V.
Qed.

Theorem copy_same_sound_k : forall G R p,
  rule_sound_k I call_defined call_step (fun _ => True) G R (OCopy p p) [] [(ENormal, nstate G R)].
Proof.
  intros G R p iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|].
  assert (Hp : forall q, mc_ptr (set_ptr M p (mc_ptr M p)) q = mc_ptr M q).
  { intros q. destruct (Nat.eq_dec q p) as [->|E]; [apply set_ptr_same|apply set_ptr_other; exact E]. }
  exact (valid_in_mem I iota _ M _ R F Hp (mem_keeps_refl _) (proj1 V) V).
Qed.

Theorem copy_sound_k : forall G R res src, res <> src -> unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (OCopy res src) [] [(ENormal, nstate G (copied R res src))].
Proof.
  intros G R res src Ne U iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|].
  pose proof (valid_in_overwrite I iota _ M R F res (mc_ptr M src) U V) as [Vc (FP & FX & FN & FG)].
  pose proof V as [_ (FP0 & _ & FN0 & _)].
  split; [exact Vc|].
  unfold facts_hold, copied. cbn [rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [exact FX|split; [|exact FG]]].
  - apply Forall_app. split; [exact FP|]. apply Forall_forall. intros g Hg.
    apply in_map_iff in Hg as (f & <- & Hf). apply filter_In in Hf as [Hf E]. apply Nat.eqb_eq in E.
    rewrite Forall_forall in FP0. destruct (FP0 f Hf) as [Ptr Bd].
    unfold prov_holds, retarget. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same. rewrite E in Ptr. exact (conj Ptr Bd).
  - apply Forall_app. split; [exact FN|].
    destruct (existsb (Nat.eqb src) (rs_null R)) eqn:En; [|constructor].
    constructor; [|constructor]. apply existsb_exists in En as (q & Hq & Eq). apply Nat.eqb_eq in Eq. subst q.
    rewrite Forall_forall in FN0. unfold null_holds in *. rewrite set_ptr_same. exact (FN0 src Hq).
Qed.

Theorem null_sound_k : forall G R res, unguarded R res ->
  rule_sound_k I call_defined call_step (fun _ => True) G R (ONull res) [] [(ENormal, nstate G (add_null (overwrite R res) res))].
Proof.
  intros G R res U iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|]. apply valid_in_add_null; [exact (valid_in_overwrite I iota _ M R F res PNull U V)|].
  unfold null_holds. apply set_ptr_same.
Qed.

(* The trust assumption of a boundary: what it grants is held, with the frame,
   wherever the state it is granted to is. *)
Definition boundary_holds (R granted : rstate) : Prop :=
  forall iota rho M F, machine_ok M -> valid_in I iota rho M R F ->
    exists iota', valid_in I iota' rho M (rs_union R granted) F.

Theorem assume_sound : forall G R granted boundary, boundary_holds R granted ->
  rule_sound I call_defined call_step G R (OAssume granted boundary) [] [(ENormal, nstate G (rs_union R granted))].
Proof.
  intros G R granted boundary B iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact Ok|]. exact (B iota _ _ F Ok V).
Qed.

Theorem terminate_sound_k : forall G R, rule_sound_k I call_defined call_step (fun _ => True) G R OTerminate [] [].
Proof. intros G R iota rho M F Ok V SG _. split; [exact Logic.I|]. intros e rho' M' S. inversion S. Qed.

(* Require: defined exactly where its proposition holds, which the rule owes;
   the proposition then joins the context and nothing else changes. *)
Theorem require_sound_k : forall G R P,
  rule_sound_k I call_defined call_step (fun _ => True) G R (ORequire P) [Some P] [(ENormal, nstate (G ++ [P]) R)].
Proof.
  intros G R P iota rho M F Ok V SG Ow.
  assert (HP : holds Abs I rho P) by (inversion Ow; assumption).
  split; [exact HP|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
  split; [apply sat_app; split; [exact SG|constructor; [exact HP|constructor]]|].
  split; [exact Ok|]. exists iota. split; [intros ? ?; reflexivity|]. exact V.
Qed.

Theorem require_sound : forall G R P,
  rule_sound I call_defined call_step G R (ORequire P) [Some P] [(ENormal, nstate (G ++ [P]) R)].
Proof. intros. eapply rule_sound_k_sound. apply require_sound_k. Qed.

(* The lane-5 statements, unchanged. *)
Theorem assign_sound : forall G R t v s T,
  t <> s -> state_mentions R s = false -> context_mentions G s = false -> term_mentions s v = false ->
  rule_sound I call_defined call_step G R (OAssign t v s) []
    [(ENormal, nstate (rename_context [(t, s)] G ++ [PEq T (Var t) (rename_term [(t, s)] v)])
                      (rename_state [(t, s)] R))].
Proof. intros. eapply rule_sound_k_sound. apply assign_sound_k; assumption. Qed.

Theorem branch_sound : forall G R c,
  rule_sound I call_defined call_step G R (OBranch c) []
    [(ETrue, nstate (G ++ [c]) R); (EFalse, nstate (G ++ [PImp c PFalse]) R)].
Proof. intros. eapply rule_sound_k_sound. apply branch_sound_k. Qed.

Theorem copy_same_sound : forall G R p,
  rule_sound I call_defined call_step G R (OCopy p p) [] [(ENormal, nstate G R)].
Proof. intros. eapply rule_sound_k_sound. apply copy_same_sound_k. Qed.

Theorem copy_sound : forall G R res src, res <> src -> unguarded R res ->
  rule_sound I call_defined call_step G R (OCopy res src) [] [(ENormal, nstate G (copied R res src))].
Proof. intros. eapply rule_sound_k_sound. apply copy_sound_k; assumption. Qed.

Theorem null_sound : forall G R res, unguarded R res ->
  rule_sound I call_defined call_step G R (ONull res) [] [(ENormal, nstate G (add_null (overwrite R res) res))].
Proof. intros. eapply rule_sound_k_sound. apply null_sound_k; assumption. Qed.

Theorem terminate_sound : forall G R, rule_sound I call_defined call_step G R OTerminate [] [].
Proof. intros. eapply rule_sound_k_sound. apply terminate_sound_k. Qed.

(* The trust assumption of a boundary inside a checked function: what it
   grants is held, with the frame, and the regions `keep` selects keep their
   interpretation (a boundary grants storage of its own regions, not the
   contract's).

   This is a hypothesis of the rule, not a property any checker establishes,
   and it ranges over every machine and frame in which R is valid. No grant
   of storage meets it: where R is empty, the machine with no allocation and
   the empty frame are valid for R, and no interpretation of regions makes a
   granted chunk valid there (ResourceModel.chunk_ok needs its block). The
   checking procedure therefore refuses every Assume
   (ResourceCheckProgram.check_node); what follows states what a boundary
   would have to guarantee for the rule to be sound. *)
Definition boundary_keeps (keep : region -> Prop) (R granted : rstate) : Prop :=
  forall iota rho M F, machine_ok M -> valid_in I iota rho M R F ->
    exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_in I iota' rho M (rs_union R granted) F.

Theorem assume_sound_k : forall keep G R granted boundary, boundary_keeps keep R granted ->
  rule_sound_k I call_defined call_step keep G R (OAssume granted boundary) []
    [(ENormal, nstate G (rs_union R granted))].
Proof.
  intros keep G R granted boundary B iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact Ok|]. exact (B iota _ _ F Ok V).
Qed.

Lemma rule_not_call : forall tbl G R op ow outs, rule tbl G R op ow outs -> ~ is_call op.
Proof. intros tbl G R op ow outs H. destruct H; cbn [is_call]; intros C; exact C. Qed.

(* With the empty contents table a Read adds nothing to the context and a
   Write owes nothing more: the rules of lane 5. *)
Lemma read_fact_nil : forall ot t v n, read_fact [] ot t v n = [].
Proof. reflexivity. Qed.

Lemma named_owes_nil : forall v c f n, named_owes [] v c f n = [].
Proof. reflexivity. Qed.

(* Every rule keeps the regions `keep` selects, when no Acquire binds one of
   them and every boundary keeps them; and keeps each block's size, storage
   and form. *)
Theorem rules_sound_k : forall (keep : region -> Prop) G R op ow outs, rule [] G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary -> boundary_keeps keep R granted) ->
  (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> ~ keep r) ->
  rule_sound_k I call_defined call_step keep G R op ow outs.
Proof.
  intros keep G R op ow outs H B A.
  assert (T : forall r, keep r -> True) by (intros; exact Logic.I).
  destruct H.
  - eapply rule_sound_k_mono; [exact T|apply assign_sound_k; assumption].
  - eapply rule_sound_k_mono; [exact T|apply branch_sound_k].
  - eapply rule_sound_k_mono; [exact T|apply testnull_sound_k].
  - eapply rule_sound_k_mono; [|apply acquire_sound_k; assumption].
    intros r' Hr' E. subst r'. eapply A; [reflexivity|exact Hr'].
  - eapply rule_sound_k_mono; [exact T|eapply begin_sound_k; eassumption].
  - rewrite read_fact_nil, app_nil_r. eapply rule_sound_k_mono; [exact T|eapply read_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply read_pointer_sound_k; eassumption].
  - rewrite named_owes_nil, app_nil_r. eapply rule_sound_k_mono; [exact T|eapply write_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply end_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply release_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply launder_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply offset_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|eapply member_sound_k; eassumption].
  - eapply rule_sound_k_mono; [exact T|apply copy_same_sound_k].
  - eapply rule_sound_k_mono; [exact T|apply copy_sound_k; assumption].
  - eapply rule_sound_k_mono; [exact T|apply null_sound_k; assumption].
  - apply assume_sound_k. exact (B granted boundary eq_refl).
  - eapply rule_sound_k_mono; [exact T|apply terminate_sound_k].
  - eapply rule_sound_k_mono; [exact T|apply require_sound_k].
Qed.

Theorem rules_sound_in : forall (keep : region -> Prop) G R op ow outs, rule [] G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary -> boundary_keeps keep R granted) ->
  (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> ~ keep r) ->
  rule_sound_in I call_defined call_step keep G R op ow outs.
Proof.
  intros keep G R op ow outs H B A. apply rule_sound_k_in; [exact (rule_not_call [] G R op ow outs H)|].
  exact (rules_sound_k keep G R op ow outs H B A).
Qed.

(* MEM-016 for every rule of the operations other than Call, Return and
   Unwind: each is sound, Assume under its boundary's trust assumption. *)
Theorem rules_sound : forall G R op ow outs, rule [] G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary -> boundary_holds R granted) ->
  rule_sound I call_defined call_step G R op ow outs.
Proof.
  intros G R op ow outs H B. destruct H.
  - apply assign_sound; assumption.
  - apply branch_sound.
  - apply testnull_sound.
  - apply acquire_sound; assumption.
  - eapply begin_sound; eassumption.
  - rewrite read_fact_nil, app_nil_r. eapply read_sound; eassumption.
  - eapply read_pointer_sound; eassumption.
  - rewrite named_owes_nil, app_nil_r. eapply write_sound; eassumption.
  - eapply end_sound; eassumption.
  - eapply release_sound; eassumption.
  - eapply launder_sound; eassumption.
  - eapply offset_sound; eassumption.
  - eapply member_sound; eassumption.
  - apply copy_same_sound.
  - apply copy_sound; assumption.
  - apply null_sound; assumption.
  - apply assume_sound. exact (B granted boundary eq_refl).
  - apply terminate_sound.
  - apply require_sound.
Qed.

End Local.
