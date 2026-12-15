(* Structural closure and compositional safety obligations for the concrete
   scalar call machine. Static program validation is deliberately distinct
   from proving all arithmetic reads, operations and returns defined. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation NativeCallMachine
  NativeArithmeticExecution NativeScalarCallExecution.
Import ListNotations ArithmeticExecution CallMachineRefinement ScalarCallExecution.

Module ScalarCallSafety.
Definition frame_wf p fr := exists f,
  nth_error p (owner fr) = Some f /\ target_valid f (pc fr) = true /\
  length (locals fr) = length (slot_types f).
Definition continuation_wf p k := frame_wf p (caller k) /\ exists f,
  nth_error p (owner (caller k)) = Some f /\ target_valid f (normal_pc k) = true /\
  handler_valid f (exception_pc k) = true.
Lemma valid_function_at : forall p fid f,
  program_valid p = true -> nth_error p fid = Some f -> function_valid p f = true.
Proof.
  intros p fid f V F. unfold program_valid in V. rewrite forallb_forall in V.
  apply V. eapply nth_error_In; eauto.
Qed.
Lemma target_has_instruction : forall f i,
  target_valid f i = true -> exists ins, nth_error (code f) i = Some ins.
Proof.
  intros f i H. unfold target_valid in H. apply Nat.ltb_lt in H.
  destruct (nth_error (code f) i) as [ins|] eqn:E; [eauto|].
  apply nth_error_None in E. lia.
Qed.
Theorem well_formed_frame_has_instruction : forall p fr,
  frame_wf p fr -> exists f ins, nth_error p (owner fr) = Some f /\ nth_error (code f) (pc fr) = Some ins.
Proof.
  intros p fr [f [F [PC _]]]. destruct (target_has_instruction f (pc fr) PC) as [ins I].
  exists f,ins. auto.
Qed.
Theorem enter_wf : forall p fid args u t fr,
  program_valid p = true -> enter p fid args u = Returned t fr -> frame_wf p fr.
Proof.
  intros p fid args u t fr V E. apply enter_exact in E as [f [bound [F [B [O [PC [L _]]]]]]].
  exists f. rewrite O,PC,L. split; [exact F|].
  pose proof (valid_function_at p fid f V F) as H. unfold function_valid in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ Entry].
  split; [exact Entry|]. unfold slot_types. rewrite !length_app, repeat_length.
  apply bind_parameters_length in B as [_ Len]. now rewrite Len.
Qed.
Theorem local_step_wf : forall p fr u t next,
  program_valid p = true -> frame_wf p fr -> advance p fr u = CallLocal t next -> frame_wf p next.
Proof.
  intros p fr u t next V [f [F [PC Len]]] E.
  destruct (target_has_instruction f (pc fr) PC) as [ins I].
  pose proof (program_instruction_valid p (owner fr) f (pc fr) ins V F I) as Valid.
  unfold advance in E. rewrite F,I in E.
  destruct ins as [dst e n|e yes no|e n| |n|callee es dst n handler|e|ex]; cbn [instruction_valid] in Valid.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (write_slot f (locals fr) dst v) as [s|] eqn:W; [|discriminate].
    inversion E; subst next. apply andb_true_iff in Valid as [_ N].
    apply write_slot_exact in W as [_ [Size _]]. exists f. cbn. split; [exact F|]. split; [exact N|congruence].
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    inversion E; subst next. apply andb_true_iff in Valid as [Valid N].
    apply andb_true_iff in Valid as [_ Y]. exists f. cbn. split; [exact F|].
    split; [destruct (truth v); assumption|exact Len].
  - destruct (evaluate (environment_of (locals fr)) e); [|discriminate]. inversion E; subst next.
    apply andb_true_iff in Valid as [_ N]. exists f. cbn. auto.
  - discriminate.
  - inversion E; subst next. exists f. cbn. auto.
  - destruct (evaluate_arguments (locals fr) es); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (as_type (result_type f) v); try unfold finish in E; destruct (is_noexcept f); discriminate.
  - unfold finish in E. destruct (is_noexcept f); discriminate.
Qed.
Theorem invoke_step_wf : forall p fr u t fid args k,
  program_valid p = true -> frame_wf p fr -> advance p fr u = CallInvoke t fid args k ->
  continuation_wf p k /\ exists callee, nth_error p fid = Some callee.
Proof.
  intros p fr u t fid args k V W E. destruct W as [f [F [PC Len]]].
  destruct (target_has_instruction f (pc fr) PC) as [ins I].
  pose proof (program_instruction_valid p (owner fr) f (pc fr) ins V F I) as Valid.
  unfold advance in E. rewrite F,I in E.
  destruct ins as [dst e n|e yes no|e n| |n|callee es dst n handler|e|ex].
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (write_slot f (locals fr) dst v); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e); discriminate.
  - discriminate.
  - discriminate.
  - destruct (evaluate_arguments (locals fr) es) as [actual|] eqn:A; [|discriminate].
    inversion E; subst. destruct (checked_call_resolves _ _ _ _ _ _ _ Valid) as [g [G [_ [_ [N H]]]]].
    split; [|exists g; exact G]. split.
    + exists f. cbn. auto.
    + exists f. cbn. auto.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (as_type (result_type f) v); try unfold finish in E; destruct (is_noexcept f); discriminate.
  - unfold finish in E. destruct (is_noexcept f); discriminate.
Qed.
Theorem resume_wf : forall p k v u t fr,
  continuation_wf p k -> resume p k v u = Returned t fr -> frame_wf p fr.
Proof.
  intros p k v u t fr [[f [F [PC Len]]] [g [G [N H]]]] E.
  assert (f = g) by congruence. subst g. unfold resume in E. rewrite F in E.
  destruct (write_slot f (locals (caller k)) (destination k) v) as [s|] eqn:W; [|discriminate].
  inversion E; subst fr. apply write_slot_exact in W as [_ [Size _]].
  exists f. cbn. split; [exact F|]. split; [exact N|congruence].
Qed.
Theorem unwind_wf : forall p k ex u t fr,
  continuation_wf p k -> unwind p k ex u = Returned t fr -> frame_wf p fr.
Proof.
  intros p k ex u t fr [[f [F [PC Len]]] [g [G [N H]]]] E.
  assert (f = g) by congruence. subst g. unfold unwind in E. rewrite F in E.
  destruct (exception_pc k) as [next|] eqn:X; [|destruct (is_noexcept f); discriminate].
  inversion E; subst fr. exists f. cbn. unfold handler_valid in H. auto.
Qed.

(* The invariant is supplied per frame and continuation, not as a statement
   about completed program runs. A terminal predicate can reject termination
   as well as undefined behavior, depending on the verified contract. *)
Section LocalProof.
Variable p : program.
Variable frame_assertion : frame -> Prop.
Variable continuation_assertion : continuation -> Prop.
Variable terminal_assertion : outcome unit value -> Prop.
Definition active_ok fr := frame_wf p fr /\ frame_assertion fr.
Definition kont_ok k := continuation_wf p k /\ continuation_assertion k.
Definition outcome_ok o := o <> Undefined /\ terminal_assertion o.
Definition entry_ok (o : outcome unit frame) := match o with
  | Returned _ fr => active_ok fr
  | Raised s ex => outcome_ok (Raised s ex)
  | Terminated => outcome_ok Terminated
  | Undefined => False end.
Definition signal_ok (s : call_signal) := match s with
  | CallLocal _ fr => active_ok fr
  | CallInvoke u fid args k => kont_ok k /\ entry_ok (enter p fid args u)
  | CallDone o => outcome_ok o end.
Definition configuration_ok (c : config frame continuation unit value) :=
  match c with
  | Active fr _ stack => active_ok fr /\ Forall kont_ok stack
  | Returning o stack => outcome_ok o /\ Forall kont_ok stack
  | Complete o => outcome_ok o end.
Lemma activate_ok : forall o stack,
  entry_ok o -> Forall kont_ok stack -> configuration_ok (activate o stack).
Proof. intros [u fr|u ex| |] stack E K; cbn [entry_ok activate configuration_ok] in *; tauto. Qed.
Hypothesis local_instruction : forall fr u, active_ok fr -> signal_ok (advance p fr u).
Hypothesis local_return : forall k u v,
  kont_ok k -> outcome_ok (Returned u v) -> entry_ok (resume p k v u).
Hypothesis local_exception : forall k u ex,
  kont_ok k -> outcome_ok (Raised u ex) -> entry_ok (unwind p k ex u).
Theorem step_preserves_contract : forall c d,
  configuration_ok c -> execute_step p c = Some d -> configuration_ok d.
Proof.
  intros [fr u stack|o stack|o] d C E.
  - cbn [configuration_ok] in C. destruct C as [A K].
    pose proof (local_instruction fr u A) as L. unfold execute_step in E. cbn [step] in E.
    destruct (advance p fr u) as [t next|t fid args k|result]; inversion E; subst d;
      cbn [signal_ok] in L.
    + cbn [configuration_ok]. auto.
    + destruct L as [Kont Enter]. apply activate_ok; [exact Enter|now constructor].
    + cbn [configuration_ok]. auto.
  - cbn [configuration_ok] in C. destruct C as [O K].
    destruct stack as [|k stack].
    + inversion E; subst d. exact O.
    + inversion K as [|? ? K0 Rest]; subst. destruct o as [u v|u ex| |];
        unfold execute_step in E; cbn [step] in E; inversion E; subst d.
      * apply activate_ok; [now apply local_return|exact Rest].
      * apply activate_ok; [now apply local_exception|exact Rest].
      * exfalso. apply (proj1 O). reflexivity.
      * exact O.
  - discriminate.
Qed.
Theorem scalar_run_contract : forall fid args result,
  entry_ok (enter p fid args tt) -> run p fid args result -> outcome_ok result.
Proof.
  intros fid args result E R. unfold run in R.
  assert (Start : configuration_ok (initial_frame p fid args)).
  { unfold initial_frame, initial. apply activate_ok; [exact E|constructor]. }
  exact (reaches_invariant _ _ _ step_preserves_contract _ _ R Start).
Qed.
Theorem scalar_run_no_undefined : forall fid args,
  entry_ok (enter p fid args tt) -> ~ run p fid args Undefined.
Proof. intros fid args E R. exact (proj1 (scalar_run_contract fid args Undefined E R) eq_refl). Qed.
End LocalProof.
End ScalarCallSafety.
