(* Compositional safety for closed indirect calls. The local proof obligations
   cover all possible targets, not only a selected successful execution.
   The same frames, continuation and exceptional return machinery as direct
   scalar calls are used; no second stack semantics is introduced. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation NativeCallMachine
  NativeArithmeticExecution NativeScalarCallExecution NativeScalarCallSafety NativeIndirectCalls.
Import ListNotations ArithmeticExecution CallMachineRefinement ScalarCallExecution.

Module IndirectCallContracts.
Import IndirectCalls.
Section Closure.
Variable p : program.
Variable sites : inventory.
Hypothesis linked : linked_valid p sites = true.
Definition frame_closed := ScalarCallSafety.frame_wf p.
Definition kont_closed := ScalarCallSafety.continuation_wf p.
Definition closed_config (c : config frame continuation unit value) : Prop :=
  match c with
  | Active fr _ ks => frame_closed fr /\ Forall kont_closed ks
  | Returning _ ks => Forall kont_closed ks
  | Complete _ => True end.
Lemma activate_closed : forall o ks,
  (forall u fr, o = Returned u fr -> frame_closed fr) -> Forall kont_closed ks -> closed_config (activate o ks).
Proof.
  intros [u fr|u e| |] ks E K; cbn [activate closed_config]; try exact K; try exact I.
  split; [exact (E u fr eq_refl)|exact K].
Qed.
Lemma closed_enter : forall fid args u ks,
  Forall kont_closed ks -> closed_config (activate (enter p fid args u) ks).
Proof.
  intros. apply activate_closed; [|assumption]. intros.
  eapply ScalarCallSafety.enter_wf; eauto using linked_program_valid.
Qed.
Theorem step_preserves_closure : forall c d,
  closed_config c -> IndirectCalls.execute_step p sites c = Some d -> closed_config d.
Proof.
  intros [fr u ks|o ks|o] d C E;
    unfold IndirectCalls.execute_step in E; cbn [step] in E.
  - destruct C as [W K].
    destruct (advance_indirect p sites fr u) as [v next|v fid args k|result] eqn:A;
      inversion E; subst d.
    + split; [eapply local_step_wf; eauto|exact K].
    + apply closed_enter. constructor; [|exact K].
      exact (proj1 (invoke_step_closed p sites fr u v fid args k linked W A)).
    + exact K.
  - destruct ks as [|k ks]; [inversion E; exact I|].
    cbn [closed_config] in C. inversion C as [|? ? K Rest]; subst.
    destruct o as [u v|u e| |]; cbn [step] in E; inversion E; subst d; try exact I;
      apply activate_closed; [|exact Rest| |exact Rest].
    + intros t fr R. eapply ScalarCallSafety.resume_wf; eauto.
    + intros t fr R. eapply ScalarCallSafety.unwind_wf; eauto.
  - discriminate.
Qed.
Theorem reachable_frames_closed : forall fid args c,
  reaches (IndirectCalls.execute_step p sites) (initial_frame p fid args) c -> closed_config c.
Proof.
  intros fid args c E. eapply reaches_invariant; [exact step_preserves_closure|exact E|].
  unfold initial_frame, initial. apply closed_enter. constructor.
Qed.
End Closure.

Section Contracts.
Variable p : program.
Variable sites : inventory.
Hypothesis linked : linked_valid p sites = true.
Variable frame_assertion : frame -> Prop.
Variable continuation_assertion : continuation -> Prop.
Variable outcome_assertion : outcome unit value -> Prop.
Definition active_ok fr := ScalarCallSafety.frame_wf p fr /\ frame_assertion fr.
Definition kont_ok k := ScalarCallSafety.continuation_wf p k /\ continuation_assertion k.
Definition outcome_ok o := o <> Undefined /\ outcome_assertion o.
Definition entry_ok (o : outcome unit frame) : Prop :=
  match o with
  | Returned _ fr => active_ok fr
  | Raised s ex => outcome_ok (Raised s ex)
  | Terminated => outcome_ok Terminated
  | Undefined => False end.
Definition signal_ok (s : call_signal) : Prop :=
  match s with
  | CallLocal _ fr => active_ok fr
  | CallInvoke u fid args k => kont_ok k /\ entry_ok (enter p fid args u)
  | CallDone o => outcome_ok o end.
Definition configuration_ok (c : config frame continuation unit value) : Prop :=
  match c with
  | Active fr _ ks => active_ok fr /\ Forall kont_ok ks
  | Returning o ks => outcome_ok o /\ Forall kont_ok ks
  | Complete o => outcome_ok o end.

(* The first obligation is discharged by actual designator-expression proofs.
   The second is the argument/continuation obligation at this call site. The
   third is the contract of every target in the independently closed inventory.
   None of these takes a completed indirect-call execution as a premise. *)
Definition designator_total s fr := exists fid, resolve s fr = Some fid.
Definition call_arguments_ready fr u := exists t base args k,
  ScalarCallExecution.advance p fr u = CallInvoke t base args k /\ kont_ok k.
Definition all_targets_ready s fr u := forall t base args k,
  ScalarCallExecution.advance p fr u = CallInvoke t base args k ->
  forall fid, In fid (targets s) -> entry_ok (enter p fid args t).
Hypothesis direct_instruction : forall fr u,
  active_ok fr -> lookup sites (owner fr) (pc fr) = Some None -> signal_ok (ScalarCallExecution.advance p fr u).
Hypothesis indirect_designator : forall fr s,
  active_ok fr -> lookup sites (owner fr) (pc fr) = Some (Some s) -> designator_total s fr.
Hypothesis indirect_arguments : forall fr u s,
  active_ok fr -> lookup sites (owner fr) (pc fr) = Some (Some s) -> call_arguments_ready fr u.
Hypothesis indirect_targets : forall fr u s,
  active_ok fr -> lookup sites (owner fr) (pc fr) = Some (Some s) -> all_targets_ready s fr u.
Hypothesis local_return : forall k u v,
  kont_ok k -> outcome_ok (Returned u v) -> entry_ok (resume p k v u).
Hypothesis local_exception : forall k u e,
  kont_ok k -> outcome_ok (Raised u e) -> entry_ok (unwind p k e u).

Theorem indirect_instruction_contract : forall fr u,
  active_ok fr -> signal_ok (advance_indirect p sites fr u).
Proof.
  intros fr u A. unfold advance_indirect.
  destruct (lookup sites (owner fr) (pc fr)) as [[s|]|] eqn:L.
  - pose proof (lookup_exact _ _ _ _ L) as [J _].
    destruct (linked_site_valid p sites s linked J) as [V _]. rewrite V.
    destruct (indirect_designator fr s A L) as [fid R].
    destruct (indirect_arguments fr u s A L) as [t [base [args [k [C K]]]]].
    rewrite R,C. split; [exact K|].
    apply (indirect_targets fr u s A L t base args k C fid).
    apply resolve_exact in R as [v [_ [_ [_ J']]]]. exact J'.
  - exact (direct_instruction fr u A L).
  - exfalso. exact (linked_lookup_unambiguous p sites (owner fr) (pc fr) linked L).
Qed.
Lemma activate_ok : forall o ks,
  entry_ok o -> Forall kont_ok ks -> configuration_ok (activate o ks).
Proof. intros [u fr|u e| |] ks E K; cbn [entry_ok configuration_ok activate] in *; tauto. Qed.
Theorem step_preserves_contract : forall c d,
  configuration_ok c -> IndirectCalls.execute_step p sites c = Some d -> configuration_ok d.
Proof.
  intros [fr u ks|o ks|o] d C E;
    unfold IndirectCalls.execute_step in E; cbn [step] in E.
  - destruct C as [A K]. pose proof (indirect_instruction_contract fr u A) as H.
    destruct (advance_indirect p sites fr u) as [t next|t fid args k|result];
      inversion E; subst d; cbn [signal_ok] in H.
    + split; assumption.
    + destruct H as [K0 Entry]. apply activate_ok; [exact Entry|now constructor].
    + split; assumption.
  - destruct C as [O K]. destruct ks as [|k ks].
    + inversion E; subst d. exact O.
    + inversion K as [|? ? K0 Rest]; subst.
      destruct o as [u v|u e| |]; cbn [step] in E; inversion E; subst d.
      * apply activate_ok; [now apply local_return|exact Rest].
      * apply activate_ok; [now apply local_exception|exact Rest].
      * exfalso. exact (proj1 O eq_refl).
      * exact O.
  - discriminate.
Qed.
Theorem run_contract : forall fid args o,
  entry_ok (enter p fid args tt) -> IndirectCalls.run p sites fid args o -> outcome_ok o.
Proof.
  intros fid args o Entry [_ Run].
  assert (Start : configuration_ok (initial_frame p fid args)).
  { unfold initial_frame, initial. apply activate_ok; [exact Entry|constructor]. }
  exact (reaches_invariant _ _ _ step_preserves_contract _ _ Run Start).
Qed.
Theorem run_no_undefined : forall fid args,
  entry_ok (enter p fid args tt) -> ~ IndirectCalls.run p sites fid args Undefined.
Proof. intros fid args Entry Run. exact (proj1 (run_contract fid args Undefined Entry Run) eq_refl). Qed.
Theorem bound_run_contract : forall expected fid args o,
  entry_ok (enter p fid args tt) -> bound_run p expected sites fid args o ->
  outcome_ok o /\ expected = inventory_of sites.
Proof.
  intros expected fid args o Entry R. apply bound_run_refines in R as [Run I].
  split; [eapply run_contract; eauto|exact I].
Qed.
End Contracts.
End IndirectCallContracts.
