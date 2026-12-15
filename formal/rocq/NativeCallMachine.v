(* Explicit call/return stack, using the existing native outcome algebra.
   This is a generic execution composition layer for C++ call operations,
   not a second language interpreter or a definition of native acceptance.
   enter, advance and resume must be bound to the existing native statement,
   object, constructor, destructor, standard-library and exception models.
   In particular the callee must perform its mandated cleanup before CallDone. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation.
From CppL Require Import RefinementTrace.
Import ListNotations.
Module CallMachineRefinement.
Inductive signal (F Arg Frame K S R : Type) :=
| CallLocal : S -> Frame -> signal F Arg Frame K S R
| CallInvoke : S -> F -> Arg -> K -> signal F Arg Frame K S R
| CallDone : outcome S R -> signal F Arg Frame K S R.
Arguments CallLocal {F Arg Frame K S R} _ _.
Arguments CallInvoke {F Arg Frame K S R} _ _ _ _.
Arguments CallDone {F Arg Frame K S R} _.
Inductive config (Frame K S R : Type) :=
| Active : Frame -> S -> list K -> config Frame K S R
| Returning : outcome S R -> list K -> config Frame K S R
| Complete : outcome S R -> config Frame K S R.
Arguments Active {Frame K S R} _ _ _.
Arguments Returning {Frame K S R} _ _.
Arguments Complete {Frame K S R} _.
Definition activate {Frame K S R} (o : outcome S Frame) (stack : list K) : config Frame K S R :=
  match o with
  | Returned s f => Active f s stack
  | Raised s ex => Returning (Raised s ex) stack
  | Undefined => Returning Undefined stack
  | Terminated => Returning Terminated stack
  end.
Section Execution.
Context {F Arg Frame K S R : Type}.
Variables (enter : F -> Arg -> computation S Frame)
  (advance : Frame -> S -> signal F Arg Frame K S R)
  (on_return : K -> R -> computation S Frame)
  (on_raise : K -> exception_kind -> computation S Frame).
Definition step (c : config Frame K S R) : option (config Frame K S R) :=
  match c with
  | Complete _ => None
  | Active frame s stack => Some (match advance frame s with
      | CallLocal t next => Active next t stack
      | CallInvoke t f arg k => activate (enter f arg t) (k::stack)
      | CallDone o => Returning o stack
      end)
  | Returning o [] => Some (Complete o)
  | Returning o (k::stack) => Some (match o with
      | Returned s r => activate (on_return k r s) stack
      | Raised s ex => activate (on_raise k ex s) stack
      | Undefined => Complete Undefined
      | Terminated => Complete Terminated
      end)
  end.
Definition initial f arg s : config Frame K S R := activate (enter f arg s) [].
Theorem call_enters : forall frame s stack t f arg k,
  advance frame s = CallInvoke t f arg k ->
  step (Active frame s stack) = Some (activate (enter f arg t) (k::stack)).
Proof. intros. cbn [step]. now rewrite H. Qed.
Theorem normal_resumes : forall s r k stack,
  step (Returning (Returned s r) (k::stack)) = Some (activate (on_return k r s) stack).
Proof. reflexivity. Qed.
Theorem exception_resumes_handler : forall s e k stack,
  step (Returning (Raised s e) (k::stack)) = Some (activate (on_raise k e s) stack).
Proof. reflexivity. Qed.
Theorem undefined_does_not_resume : forall stack,
  step (Returning Undefined stack) = Some (Complete Undefined).
Proof. intros []; reflexivity. Qed.
Theorem termination_does_not_resume : forall stack,
  step (Returning Terminated stack) = Some (Complete Terminated).
Proof. intros []; reflexivity. Qed.
Theorem complete_irreducible : forall o, step (Complete o) = None.
Proof. reflexivity. Qed.
Theorem call_machine_progress : forall c,
  (exists o, c = Complete o) \/ (exists d, step c = Some d).
Proof. intros [f s stack|o stack|o]; [right; eexists; reflexivity| |left; eauto].
  destruct stack; right; eexists; reflexivity.
Qed.
Theorem terminal_outcome_unique : forall c r q,
  reaches step c (Complete r) -> reaches step c (Complete q) -> r = q.
Proof.
  intros c r q R1 R2.
  assert (E : Complete r = Complete q) by (eapply reaches_halted_unique; [exact R1|exact R2|reflexivity|reflexivity]).
  now inversion E.
Qed.

(* Domain closure is derived from local caller ownership, the resolved
   dynamic call inventory and the entry/resume ownership obligations. *)
Variable domain : F -> Prop.
Variable frame_owner : Frame -> F.
Variable continuation_owner : K -> F.
Hypothesis advance_local_owner : forall frame s t next,
  advance frame s = CallLocal t next -> frame_owner next = frame_owner frame.
Hypothesis advance_call_owner : forall frame s t f arg k,
  advance frame s = CallInvoke t f arg k -> continuation_owner k = frame_owner frame.
Hypothesis advance_call_closed : forall frame s t f arg k,
  domain (frame_owner frame) -> advance frame s = CallInvoke t f arg k -> domain f.
Hypothesis enter_owner : forall f arg s t frame,
  enter f arg s = Returned t frame -> frame_owner frame = f.
Hypothesis return_owner : forall k r s t frame,
  on_return k r s = Returned t frame -> frame_owner frame = continuation_owner k.
Hypothesis raise_owner : forall k e s t frame,
  on_raise k e s = Returned t frame -> frame_owner frame = continuation_owner k.
Definition stack_closed (stack : list K) := Forall (fun k => domain (continuation_owner k)) stack.
Definition config_closed (c : config Frame K S R) : Prop :=
  match c with
  | Active f _ stack => domain (frame_owner f) /\ stack_closed stack
  | Returning _ stack => stack_closed stack
  | Complete _ => True
  end.
Lemma activate_closed : forall o stack,
  stack_closed stack ->
  (forall s f, o = Returned s f -> domain (frame_owner f)) -> config_closed (activate o stack).
Proof.
  intros [s f|s e| |] stack Closed H; cbn [activate config_closed]; auto. split; [eapply H; reflexivity|assumption].
Qed.
Theorem initial_closed : forall f arg s,
  domain f -> config_closed (initial f arg s).
Proof.
  intros f arg s F0. unfold initial. apply activate_closed; [constructor|].
  intros t frame E. rewrite (enter_owner _ _ _ _ _ E). exact F0.
Qed.
Theorem step_closed : forall c d,
  config_closed c -> step c = Some d -> config_closed d.
Proof.
  intros [frame s stack|o stack|o] d C D.
  - cbn [config_closed] in C. destruct C as [F0 Stack]. cbn [step] in D.
    destruct (advance frame s) as [t next|t f arg k|res] eqn:E; inversion D; subst d.
    + cbn [config_closed]. split; [rewrite (advance_local_owner _ _ _ _ E); exact F0|exact Stack].
    + apply activate_closed.
      * constructor; [rewrite (advance_call_owner _ _ _ _ _ _ E); exact F0|exact Stack].
      * intros u entered H. rewrite (enter_owner _ _ _ _ _ H).
        eapply advance_call_closed; eauto.
    + exact Stack.
  - destruct stack as [|k stack]; [inversion D; constructor|].
    cbn [config_closed] in C. inversion C as [|? ? K0 Stack]; subst.
    destruct o as [s r|s e| |]; cbn [step] in D; inversion D; subst d.
    + apply activate_closed; [exact Stack|]. intros t frame H. now rewrite (return_owner _ _ _ _ _ H).
    + apply activate_closed; [exact Stack|]. intros t frame H. now rewrite (raise_owner _ _ _ _ _ H).
    + constructor.
    + constructor.
  - discriminate.
Qed.
Theorem reachable_call_domain : forall f arg s c,
  domain f -> reaches step (initial f arg s) c -> config_closed c.
Proof.
  intros f arg s c F0 Run. eapply reaches_invariant; [exact step_closed|exact Run|now apply initial_closed].
Qed.
End Execution.

(* Representation projection for complete call stacks. Callee-local frames,
   continuation payloads, and heap representation can vary independently;
   function identity, arguments, result values and exception classes are
   preserved here. Other transports can be composed using TraceRefinement. *)
Section Projection.
Context {F Arg CFrame AFrame CK AK CS AS R : Type}.
Variables (state : CS -> AS) (frame : CFrame -> AFrame) (kont : CK -> AK).
Variables (ce : F -> Arg -> computation CS CFrame)
  (ca : CFrame -> CS -> signal F Arg CFrame CK CS R)
  (cr : CK -> R -> computation CS CFrame)
  (cx : CK -> exception_kind -> computation CS CFrame)
  (ae : F -> Arg -> computation AS AFrame)
  (aa : AFrame -> AS -> signal F Arg AFrame AK AS R)
  (ar : AK -> R -> computation AS AFrame)
  (ax : AK -> exception_kind -> computation AS AFrame).
Definition project_result {X Y} (f : X -> Y) (o : outcome CS X) : outcome AS Y :=
  match o with
  | Returned s x => Returned (state s) (f x)
  | Raised s ex => Raised (state s) ex
  | Undefined => Undefined
  | Terminated => Terminated
  end.
Definition project_signal (o : signal F Arg CFrame CK CS R) : signal F Arg AFrame AK AS R :=
  match o with
  | CallLocal s f => CallLocal (state s) (frame f)
  | CallInvoke s f a k => CallInvoke (state s) f a (kont k)
  | CallDone result => CallDone (project_result (fun x => x) result)
  end.
Definition project_config (c : config CFrame CK CS R) : config AFrame AK AS R :=
  match c with
  | Active f s ks => Active (frame f) (state s) (map kont ks)
  | Returning r ks => Returning (project_result (fun x => x) r) (map kont ks)
  | Complete r => Complete (project_result (fun x => x) r)
  end.
Hypothesis entry_exact : forall f a s, project_result frame (ce f a s) = ae f a (state s).
Hypothesis advance_exact : forall f s, project_signal (ca f s) = aa (frame f) (state s).
Hypothesis return_exact : forall k r s, project_result frame (cr k r s) = ar (kont k) r (state s).
Hypothesis raise_exact : forall k e s, project_result frame (cx k e s) = ax (kont k) e (state s).
Lemma activate_projection : forall o ks,
  project_config (activate o ks) = activate (project_result frame o) (map kont ks).
Proof. intros [] ks; reflexivity. Qed.
Theorem call_step_projection : forall c,
  option_map project_config (step ce ca cr cx c) = step ae aa ar ax (project_config c).
Proof.
  intros [f s ks|r ks|r].
  - cbn [step project_config]. rewrite <- advance_exact.
    destruct (ca f s) as [t next|t g a k|result]; cbn [project_signal option_map]; try reflexivity.
    rewrite activate_projection, entry_exact. reflexivity.
  - destruct ks as [|k ks]; [reflexivity|].
    destruct r as [s r|s ex| |]; cbn [step project_config project_result map option_map]; try reflexivity.
    + now rewrite activate_projection, return_exact.
    + now rewrite activate_projection, raise_exact.
  - reflexivity.
Qed.
Theorem call_trace_projection : forall c d,
  reaches (step ce ca cr cx) c d ->
  reaches (step ae aa ar ax) (project_config c) (project_config d).
Proof.
  intros c d Run. induction Run as [c|c d e H T IH]; [constructor|].
  econstructor; [|exact IH]. rewrite <- call_step_projection, H. reflexivity.
Qed.
Theorem call_terminal_projection : forall f a s r,
  reaches (step ce ca cr cx) (initial ce f a s) (Complete r) ->
  reaches (step ae aa ar ax) (initial ae f a (state s))
    (Complete (project_result (fun x => x) r)).
Proof.
  intros f a s r H. apply call_trace_projection in H. cbn [project_config] in H.
  unfold initial in *. rewrite activate_projection, entry_exact in H. exact H.
Qed.
End Projection.
End CallMachineRefinement.
