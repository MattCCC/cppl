(* Control-flow inventory for the executable call machine. Local transfers and
   possible callees are enumerated from the actual instruction, independently
   of an execution trace. The runtime trace records call/return attempts,
   including exceptions and refused entries; an attempted call is not a
   successful entry or a proof of its contract. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation NativeCallMachine
  NativeArithmeticExecution NativeScalarCallExecution NativeIndirectCalls.
Import ListNotations ArithmeticExecution CallMachineRefinement ScalarCallExecution.

Module CallControlFlow.
Definition instruction_at p fid ip :=
  match nth_error p fid with Some f => nth_error (code f) ip | None => None end.
Definition local_destinations (i : instruction) : list nat :=
  match i with
  | Assign _ _ next | Evaluate _ next | Jump next => [next]
  | Branch _ yes no => [yes; no]
  | _ => [] end.
Definition call_destinations sites fid ip i : list nat :=
  match i with
  | Invoke base _ _ _ _ => match IndirectCalls.lookup sites fid ip with
      | Some None => [base]
      | Some (Some s) => IndirectCalls.targets s
      | None => [] end
  | _ => [] end.
Theorem scalar_local_edge : forall p fr u t next,
  ScalarCallExecution.advance p fr u = CallLocal t next ->
  owner next = owner fr /\ exists i, instruction_at p (owner fr) (pc fr) = Some i /\ In (pc next) (local_destinations i).
Proof.
  intros p fr u t next E. unfold ScalarCallExecution.advance in E.
  destruct (nth_error p (owner fr)) as [f|] eqn:F; [|discriminate].
  destruct (nth_error (code f) (pc fr)) as [ins|] eqn:I; [|discriminate].
  destruct ins as [dst e n|e yes no|e n| |n|fid es dst n h|e|ex].
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (write_slot f (locals fr) dst v); [|discriminate].
    inversion E; subst next. split; [reflexivity|]. exists (Assign dst e n).
    unfold instruction_at. rewrite F,I. cbn. auto.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    inversion E; subst next. split; [reflexivity|]. exists (Branch e yes no).
    unfold instruction_at. rewrite F,I. cbn. destruct (truth v); auto.
  - destruct (evaluate (environment_of (locals fr)) e); [|discriminate].
    inversion E; subst next. split; [reflexivity|]. exists (Evaluate e n).
    unfold instruction_at. rewrite F,I. cbn. auto.
  - discriminate.
  - inversion E; subst next. split; [reflexivity|]. exists (Jump n).
    unfold instruction_at. rewrite F,I. cbn. auto.
  - destruct (evaluate_arguments (locals fr) es); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (as_type (result_type f) v); discriminate.
  - discriminate.
Qed.
Theorem scalar_call_edge : forall p fr u t fid args k,
  ScalarCallExecution.advance p fr u = CallInvoke t fid args k ->
  exists es dst next handler, instruction_at p (owner fr) (pc fr) = Some (Invoke fid es dst next handler) /\
    evaluate_arguments (locals fr) es = Some args /\ k = Continuation fr dst next handler.
Proof.
  intros p fr u t fid args k E. unfold ScalarCallExecution.advance in E.
  destruct (nth_error p (owner fr)) as [f|] eqn:F; [|discriminate].
  destruct (nth_error (code f) (pc fr)) as [ins|] eqn:I; [|discriminate].
  destruct ins as [dst e n|e yes no|e n| |n|base es dst n h|e|ex].
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (write_slot f (locals fr) dst v); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e); discriminate.
  - destruct (evaluate (environment_of (locals fr)) e); discriminate.
  - discriminate.
  - discriminate.
  - destruct (evaluate_arguments (locals fr) es) as [vs|] eqn:A; [|discriminate].
    inversion E; subst. exists es,dst,n,h. unfold instruction_at. rewrite F,I. auto.
  - destruct (evaluate (environment_of (locals fr)) e) as [v|]; [|discriminate].
    destruct (as_type (result_type f) v); discriminate.
  - discriminate.
Qed.
Theorem indirect_local_edge : forall p sites fr u t next,
  IndirectCalls.advance_indirect p sites fr u = CallLocal t next ->
  owner next = owner fr /\ exists i, instruction_at p (owner fr) (pc fr) = Some i /\ In (pc next) (local_destinations i).
Proof.
  intros p sites fr u t next E.
  destruct (IndirectCalls.lookup sites (owner fr) (pc fr)) as [[s|]|] eqn:L.
  - exfalso. eapply IndirectCalls.annotated_never_local; eauto.
  - rewrite (IndirectCalls.direct_unchanged _ _ _ _ L) in E. eapply scalar_local_edge; eauto.
  - unfold IndirectCalls.advance_indirect in E. rewrite L in E. discriminate.
Qed.
Theorem indirect_call_edge : forall p sites fr u t fid args k,
  IndirectCalls.advance_indirect p sites fr u = CallInvoke t fid args k ->
  exists i, instruction_at p (owner fr) (pc fr) = Some i /\
    In fid (call_destinations sites (owner fr) (pc fr) i) /\ caller k = fr.
Proof.
  intros p sites fr u t fid args k E.
  destruct (IndirectCalls.lookup sites (owner fr) (pc fr)) as [[s|]|] eqn:L.
  - destruct (IndirectCalls.indirect_invocation_exact _ _ _ _ _ _ _ _ _ L E) as [_ [R [base A]]].
    destruct (scalar_call_edge _ _ _ _ _ _ _ A) as [es [dst [n [h [I [_ K]]]]]].
    exists (Invoke base es dst n h). split; [exact I|].
    unfold call_destinations. rewrite L. split.
    + apply IndirectCalls.resolve_exact in R as [v [_ [_ [_ J]]]]. exact J.
    + now rewrite K.
  - rewrite (IndirectCalls.direct_unchanged _ _ _ _ L) in E.
    destruct (scalar_call_edge _ _ _ _ _ _ _ E) as [es [dst [n [h [I [_ K]]]]]].
    exists (Invoke fid es dst n h). split; [exact I|]. unfold call_destinations. rewrite L.
    split; [simpl; auto|now rewrite K].
  - unfold IndirectCalls.advance_indirect in E. rewrite L in E. discriminate.
Qed.

Inductive event :=
| LocalTransfer : nat -> nat -> nat -> event
| CallAttempt : nat -> nat -> nat -> event
| BodyExit : nat -> nat -> outcome unit value -> event
| ReturnAttempt : nat -> nat -> nat -> event
| ExceptionAttempt : nat -> nat -> option nat -> exception_kind -> event
| AbortUndefined : event
| AbortTerminated : event
| FinalExit : outcome unit value -> event.
Definition event_at p sites (c : config frame continuation unit value) : option event :=
  match c with
  | Complete _ => None
  | Active fr u _ => Some (match IndirectCalls.advance_indirect p sites fr u with
      | CallLocal _ next => LocalTransfer (owner fr) (pc fr) (pc next)
      | CallInvoke _ fid _ _ => CallAttempt (owner fr) (pc fr) fid
      | CallDone o => BodyExit (owner fr) (pc fr) o end)
  | Returning o [] => Some (FinalExit o)
  | Returning o (k::_) => Some (match o with
      | Returned _ _ => ReturnAttempt (owner (caller k)) (pc (caller k)) (normal_pc k)
      | Raised _ ex => ExceptionAttempt (owner (caller k)) (pc (caller k)) (exception_pc k) ex
      | Undefined => AbortUndefined | Terminated => AbortTerminated end)
  end.
Definition labeled_step p sites c : option (event * config frame continuation unit value) :=
  match event_at p sites c, IndirectCalls.execute_step p sites c with
  | Some ev, Some next => Some (ev,next) | _,_ => None end.
Lemma event_exists_for_step : forall p sites c d,
  IndirectCalls.execute_step p sites c = Some d -> exists ev, event_at p sites c = Some ev.
Proof.
  intros p sites [fr u ks|o ks|o] d E; cbn [event_at].
  - eexists; reflexivity.
  - destruct ks; eexists; reflexivity.
  - discriminate.
Qed.
Lemma labeled_step_exact : forall p sites c ev d,
  labeled_step p sites c = Some (ev,d) <->
  event_at p sites c = Some ev /\ IndirectCalls.execute_step p sites c = Some d.
Proof.
  intros p sites c ev d. unfold labeled_step.
  destruct (event_at p sites c) as [e|], (IndirectCalls.execute_step p sites c) as [next|];
    split; intro H; try discriminate; try (destruct H; discriminate).
  - inversion H; auto.
  - destruct H as [A B]. now inversion A; inversion B.
Qed.
Inductive trace p sites : config frame continuation unit value -> list event -> config frame continuation unit value -> Prop :=
| TraceNil : forall c, trace p sites c [] c
| TraceNext : forall c d f ev rest, labeled_step p sites c = Some (ev,d) ->
    trace p sites d rest f -> trace p sites c (ev::rest) f.
Theorem trace_projects : forall p sites c es d,
  trace p sites c es d -> reaches (IndirectCalls.execute_step p sites) c d.
Proof.
  intros p sites c es d H. induction H as [c|c d f ev rest E R IH]; [constructor|].
  apply labeled_step_exact in E as [_ S]. econstructor; eauto.
Qed.
Theorem every_run_has_trace : forall p sites c d,
  reaches (IndirectCalls.execute_step p sites) c d -> exists es, trace p sites c es d.
Proof.
  intros p sites c d R. induction R as [c|c d f E R IH].
  - exists []. constructor.
  - destruct IH as [rest T]. destruct (event_exists_for_step _ _ _ _ E) as [ev L].
    exists (ev::rest). eapply TraceNext; [apply labeled_step_exact; split; [exact L|exact E]|exact T].
Qed.
Theorem event_local_covered : forall p sites fr u ks fid from to,
  event_at p sites (Active fr u ks) = Some (LocalTransfer fid from to) ->
  exists i, instruction_at p fid from = Some i /\ In to (local_destinations i).
Proof.
  intros p sites fr u ks fid from to E. cbn [event_at] in E.
  destruct (IndirectCalls.advance_indirect p sites fr u) as [t next|t target args k|o] eqn:A; try discriminate.
  inversion E; subst. destruct (indirect_local_edge _ _ _ _ _ _ A) as [_ R]. exact R.
Qed.
Theorem event_call_covered : forall p sites fr u ks fid from to,
  event_at p sites (Active fr u ks) = Some (CallAttempt fid from to) ->
  exists i, instruction_at p fid from = Some i /\ In to (call_destinations sites fid from i).
Proof.
  intros p sites fr u ks fid from to E. cbn [event_at] in E.
  destruct (IndirectCalls.advance_indirect p sites fr u) as [t next|t target args k|o] eqn:A; try discriminate.
  inversion E; subst. destruct (indirect_call_edge _ _ _ _ _ _ _ _ A) as [i [I [J _]]]. exists i. auto.
Qed.
Theorem trace_append : forall p sites a es b,
  trace p sites a es b -> forall rest c, trace p sites b rest c -> trace p sites a (es ++ rest) c.
Proof.
  intros p sites a es b H. induction H as [x|x y z e es E T IH]; intros rest c R; cbn.
  - exact R.
  - econstructor; [exact E|now apply IH].
Qed.
End CallControlFlow.
