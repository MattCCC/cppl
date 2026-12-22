(* Soundness of the remaining rules that need no summary (docs/SPEC.md
   MEM-016, MEM-020, MEM-022): Assign, Branch, Copy, Null, Assume and
   Terminate, and the soundness of every rule of ResourceJudgment.rule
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

Theorem assign_sound : forall G R t v s T,
  t <> s -> state_mentions R s = false -> context_mentions G s = false -> term_mentions s v = false ->
  rule_sound I call_defined call_step G R (OAssign t v s) []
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
  - split; [exact Ok|]. exists iota.
    exact (valid_in_rename I iota [(t, s)] rho _ _ R F (agree_rebind t s rho _ _ Ne Ms) V).
Qed.

Theorem branch_sound : forall G R c,
  rule_sound I call_defined call_step G R (OBranch c) []
    [(ETrue, nstate (G ++ [c]) R); (EFalse, nstate (G ++ [PImp c PFalse]) R)].
Proof.
  intros G R c iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  - eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
    split; [apply sat_app; split; [exact SG|constructor; [assumption|constructor]]|].
    split; [exact Ok|]. exists iota. exact V.
  - eexists. split; [reflexivity|]. cbn [ns_context ns_resources].
    split; [apply sat_app; split; [exact SG|constructor; [cbn [holds]; assumption|constructor]]|].
    split; [exact Ok|]. exists iota. exact V.
Qed.

Theorem copy_same_sound : forall G R p,
  rule_sound I call_defined call_step G R (OCopy p p) [] [(ENormal, nstate G R)].
Proof.
  intros G R p iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota.
  assert (Hp : forall q, mc_ptr (set_ptr M p (mc_ptr M p)) q = mc_ptr M q).
  { intros q. destruct (Nat.eq_dec q p) as [->|E]; [apply set_ptr_same|apply set_ptr_other; exact E]. }
  exact (valid_in_mem I iota _ M _ R F Hp (mem_keeps_refl _) (proj1 V) V).
Qed.

Theorem copy_sound : forall G R res src, res <> src -> unguarded R res ->
  rule_sound I call_defined call_step G R (OCopy res src) [] [(ENormal, nstate G (copied R res src))].
Proof.
  intros G R res src Ne U iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota.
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

Theorem null_sound : forall G R res, unguarded R res ->
  rule_sound I call_defined call_step G R (ONull res) [] [(ENormal, nstate G (add_null (overwrite R res) res))].
Proof.
  intros G R res U iota rho M F Ok V SG _. split; [exact Logic.I|].
  intros e rho' M' S. inversion S; subst.
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. apply valid_in_add_null; [exact (valid_in_overwrite I iota _ M R F res PNull U V)|].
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

Theorem terminate_sound : forall G R, rule_sound I call_defined call_step G R OTerminate [] [].
Proof. intros G R iota rho M F Ok V SG _. split; [exact Logic.I|]. intros e rho' M' S. inversion S. Qed.

(* MEM-016 for every rule of the operations other than Call, Return and
   Unwind: each is sound, Assume under its boundary's trust assumption. *)
Theorem rules_sound : forall G R op ow outs, rule G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary -> boundary_holds R granted) ->
  rule_sound I call_defined call_step G R op ow outs.
Proof.
  intros G R op ow outs H B. destruct H.
  - apply assign_sound; assumption.
  - apply branch_sound.
  - apply testnull_sound.
  - apply acquire_sound; assumption.
  - eapply begin_sound; eassumption.
  - eapply read_sound; eassumption.
  - eapply read_pointer_sound; eassumption.
  - eapply write_sound; eassumption.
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
Qed.

End Local.
