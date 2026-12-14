(* Independent, fuel-free transition semantics for the admitted statement
   language.  The continuation stack exposes every control transfer, including
   cleanup, early return, loop continuation and exception propagation.  The
   simulation theorem is over arbitrary finite traces, not a bounded test or
   a definition of native execution in terms of the target evaluator.  Leaf
   contracts remain explicit: this is not an ISO C++ implementation theorem. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementExecution.
Import ListNotations.

Inductive continuation (Op Test Expr : Type) :=
| KSequence : statement Op Test Expr -> continuation Op Test Expr
| KLoop : Test -> statement Op Test Expr -> continuation Op Test Expr
| KHandler : exception_kind -> statement Op Test Expr -> continuation Op Test Expr
| KCleanup : Op -> continuation Op Test Expr
| KNoexcept : continuation Op Test Expr.
Arguments KSequence {Op Test Expr} _.
Arguments KLoop {Op Test Expr} _ _.
Arguments KHandler {Op Test Expr} _ _.
Arguments KCleanup {Op Test Expr} _.
Arguments KNoexcept {Op Test Expr}.

Inductive configuration (S A Op Test Expr : Type) :=
| Running : statement Op Test Expr -> S -> list (continuation Op Test Expr) -> configuration S A Op Test Expr
| Yielding : outcome S (control A) -> list (continuation Op Test Expr) -> configuration S A Op Test Expr
| Halted : outcome S (control A) -> configuration S A Op Test Expr.
Arguments Running {S A Op Test Expr} _ _ _.
Arguments Yielding {S A Op Test Expr} _ _.
Arguments Halted {S A Op Test Expr} _.

Definition close_scope {S B} (d : computation S unit) (r : outcome S B) : outcome S B :=
  match r with
  | Returned t b => scoped (fun _ => Returned t b) d t
  | Raised t ex => scoped (fun _ => Raised t ex) d t
  | Undefined => Undefined | Terminated => Terminated end.
Definition close_noexcept {S B} (r : outcome S B) : outcome S B :=
  match r with Raised _ _ => Terminated | _ => r end.

Section Machine.
Context {S A Op Test Expr : Type}.
Variable action : Op -> computation S unit.
Variable test : Test -> computation S bool.
Variable expression : Expr -> computation S A.
Definition machine_config := configuration S A Op Test Expr.

Definition machine_step (c : machine_config) : option machine_config :=
  match c with
  | Halted _ => None
  | Running p s k => Some (match p with
      | StSkip => Yielding (Returned s FallThrough) k
      | StAction op => Yielding (map_outcome (fun _ => FallThrough) (action op s)) k
      | StReturn exp => Yielding (map_outcome ReturnValue (expression exp s)) k
      | StBreak => Yielding (Returned s BreakLoop) k
      | StContinue => Yielding (Returned s ContinueLoop) k
      | StSequence p q => Running p s (KSequence q :: k)
      | StIf cond p q => match test cond s with
          | Returned t b => Running (if b then p else q) t k
          | Raised t ex => Yielding (Raised t ex) k
          | Undefined => Yielding Undefined k | Terminated => Yielding Terminated k end
      | StWhile cond body => match test cond s with
          | Returned t true => Running body t (KLoop cond body :: k)
          | Returned t false => Yielding (Returned t FallThrough) k
          | Raised t ex => Yielding (Raised t ex) k
          | Undefined => Yielding Undefined k | Terminated => Yielding Terminated k end
      | StThrow ex => Yielding (Raised s ex) k
      | StCatch p ex handler => Running p s (KHandler ex handler :: k)
      | StScope p cleanup => Running p s (KCleanup cleanup :: k)
      | StNoexcept p => Running p s (KNoexcept :: k)
      end)
  | Yielding r [] => Some (Halted r)
  | Yielding r (f :: k) => Some (match f with
      | KSequence q => match r with
          | Returned t FallThrough => Running q t k | _ => Yielding r k end
      | KLoop cond body => match r with
          | Returned t FallThrough | Returned t ContinueLoop => Running (StWhile cond body) t k
          | Returned t BreakLoop => Yielding (Returned t FallThrough) k
          | _ => Yielding r k end
      | KHandler caught handler => match r with
          | Raised t ex => if exception_kind_eq_dec ex caught then Running handler t k else Yielding r k
          | _ => Yielding r k end
      | KCleanup op => Yielding (close_scope (action op) r) k
      | KNoexcept => Yielding (close_noexcept r) k end)
  end.
End Machine.

Arguments machine_step {S A Op Test Expr} _ _ _ _.

(* Finite execution is defined by the transition relation independently of
   execute_statement.  In particular there is no fuel parameter in reaches. *)
Inductive reaches {C : Type} (step : C -> option C) : C -> C -> Prop :=
| ReachRefl : forall c, reaches step c c
| ReachStep : forall c d e, step c = Some d -> reaches step d e -> reaches step c e.
Arguments ReachRefl {C step} _.
Arguments ReachStep {C step} _ _ _ _ _.
Lemma reaches_trans : forall C (step : C -> option C) a b c,
  reaches step a b -> reaches step b c -> reaches step a c.
Proof. intros C step a b c R Q. induction R; [exact Q|econstructor; eauto]. Qed.
Lemma reaches_one : forall C (step : C -> option C) a b,
  step a = Some b -> reaches step a b.
Proof. intros. econstructor; [exact H|constructor]. Qed.
Lemma reaches_halted_unique : forall C (step : C -> option C) a b c,
  reaches step a b -> reaches step a c -> step b = None -> step c = None -> b = c.
Proof.
  intros C step a b c R. revert c. induction R as [a|a d b E R IH]; intros c Q B F.
  - inversion Q; subst; [reflexivity|congruence].
  - inversion Q as [a0|a0 d0 c0 E0 R0]; subst.
    + congruence.
    + assert (d = d0) by congruence. subst d0. eapply IH; eauto.
Qed.

Section Projection.
Context {Concrete Abstract A Op Test Expr : Type}.
Variable project : Concrete -> Abstract.
Variable concrete_action : Op -> computation Concrete unit.
Variable concrete_test : Test -> computation Concrete bool.
Variable concrete_expression : Expr -> computation Concrete A.
Variable abstract_action : Op -> computation Abstract unit.
Variable abstract_test : Test -> computation Abstract bool.
Variable abstract_expression : Expr -> computation Abstract A.
Definition project_outcome {B} (r : outcome Concrete B) : outcome Abstract B :=
  match r with
  | Returned s b => Returned (project s) b
  | Raised s ex => Raised (project s) ex
  | Undefined => Undefined | Terminated => Terminated end.
Definition project_configuration (c : configuration Concrete A Op Test Expr)
    : configuration Abstract A Op Test Expr :=
  match c with
  | Running p s k => Running p (project s) k
  | Yielding r k => Yielding (project_outcome r) k
  | Halted r => Halted (project_outcome r) end.
Hypothesis action_projection : forall op s,
  project_outcome (concrete_action op s) = abstract_action op (project s).
Hypothesis test_projection : forall cond s,
  project_outcome (concrete_test cond s) = abstract_test cond (project s).
Hypothesis expression_projection : forall exp s,
  project_outcome (concrete_expression exp s) = abstract_expression exp (project s).
Lemma project_outcome_map : forall B D (f : B -> D) r,
  project_outcome (map_outcome f r) = map_outcome f (project_outcome r).
Proof. intros B D f []; reflexivity. Qed.
Lemma project_close_scope : forall B op (r : outcome Concrete B),
  project_outcome (close_scope (concrete_action op) r) =
  close_scope (abstract_action op) (project_outcome r).
Proof.
  intros B op [s b|s ex| |]; cbn [close_scope project_outcome]; try reflexivity;
    unfold scoped; rewrite <- action_projection;
    destruct (concrete_action op s); reflexivity.
Qed.
Lemma project_close_noexcept : forall B (r : outcome Concrete B),
  project_outcome (close_noexcept r) = close_noexcept (project_outcome r).
Proof. intros B []; reflexivity. Qed.

(* Every concrete transition has exactly its corresponding abstract
   transition. No erased exception, UB, control transfer or termination. *)
Theorem machine_step_projection : forall c,
  option_map project_configuration (machine_step concrete_action concrete_test concrete_expression c) =
  machine_step abstract_action abstract_test abstract_expression (project_configuration c).
Proof.
  intros [p s k|r k|r].
  - destruct p as [|op|exp| | |p q|cond p q|cond body|ex|p ex handler|p cleanup|p];
      cbn [machine_step project_configuration option_map]; try reflexivity.
    + rewrite project_outcome_map, action_projection. reflexivity.
    + rewrite project_outcome_map, expression_projection. reflexivity.
    + rewrite <- test_projection. destruct (concrete_test cond s) as [t []|t e| |]; reflexivity.
    + rewrite <- test_projection. destruct (concrete_test cond s) as [t []|t e| |]; reflexivity.
  - destruct k as [|f k]; [reflexivity|]. destruct f as [q|cond body|ex handler|op|];
      cbn [machine_step project_configuration option_map].
    + destruct r as [t []|t e| |]; reflexivity.
    + destruct r as [t []|t e| |]; reflexivity.
    + destruct r as [t a|t e| |]; try reflexivity. cbn [project_outcome]. destruct (exception_kind_eq_dec e ex); reflexivity.
    + rewrite project_close_scope. reflexivity.
    + rewrite project_close_noexcept. reflexivity.
  - reflexivity.
Qed.
Theorem machine_trace_projection : forall c d,
  reaches (machine_step concrete_action concrete_test concrete_expression) c d ->
  reaches (machine_step abstract_action abstract_test abstract_expression)
    (project_configuration c) (project_configuration d).
Proof.
  intros c d R. induction R as [c|c d e Step Run IH].
  - constructor.
  - econstructor; [|exact IH]. rewrite <- machine_step_projection, Step. reflexivity.
Qed.
Theorem machine_terminal_refinement : forall p s r,
  reaches (machine_step concrete_action concrete_test concrete_expression)
    (Running p s []) (Halted r) ->
  reaches (machine_step abstract_action abstract_test abstract_expression)
    (Running p (project s) []) (Halted (project_outcome r)).
Proof. intros p s r R. exact (machine_trace_projection _ _ R). Qed.
Theorem machine_terminal_no_undefined : forall p s,
  ~ reaches (machine_step abstract_action abstract_test abstract_expression)
      (Running p (project s) []) (Halted Undefined) ->
  ~ reaches (machine_step concrete_action concrete_test concrete_expression)
      (Running p s []) (Halted Undefined).
Proof. intros p s Safe Run. apply Safe. exact (machine_terminal_refinement _ _ _ Run). Qed.
End Projection.

(* Generic transition invariant; explicit Undefined is never an allowed
   halted observation. This theorem also covers every intermediate state. *)
Theorem reaches_invariant : forall C (step : C -> option C) (I : C -> Prop),
  (forall c d, I c -> step c = Some d -> I d) ->
  forall c d, reaches step c d -> I c -> I d.
Proof. intros C step I Stable c d R. induction R as [c|c d e E R IH]; intro Start.
  - exact Start.
  - apply IH. eapply Stable; eauto.
Qed.

Section Adequacy.
Context {S A Op Test Expr : Type}.
Variable action : Op -> computation S unit.
Variable test : Test -> computation S bool.
Variable expression : Expr -> computation S A.
Local Abbreviation eval := (@execute_statement S A Op Test Expr action test expression).
Local Abbreviation step := (@machine_step S A Op Test Expr action test expression).

Lemma scope_some : forall (r : outcome S (control A)) op,
  scoped_result (Some r) (action op) = Some (close_scope (action op) r).
Proof. intros [] op; reflexivity. Qed.
Lemma noexcept_some : forall (r : outcome S (control A)),
  noexcept_statement (Some r) = Some (close_noexcept r).
Proof. intros []; reflexivity. Qed.

(* The executable evaluator is adequate for every completed result, even
   inside an arbitrary pending continuation. No induction on a fixed bound
   for a native execution is required by the transition simulation. *)
Theorem evaluator_reaches_yield : forall fuel p s r k,
  eval fuel p s = Some r ->
  reaches step (Running p s k) (Yielding r k).
Proof.
  induction fuel as [|fuel IH]; intros p s r k E; [discriminate|].
  destruct p as [|op|exp| | |p q|cond p q|cond body|ex|p ex handler|p cleanup|p];
    cbn [execute_statement] in E.
  - inversion E; subst; apply reaches_one; reflexivity.
  - inversion E; subst; apply reaches_one; reflexivity.
  - inversion E; subst; apply reaches_one; reflexivity.
  - inversion E; subst; apply reaches_one; reflexivity.
  - inversion E; subst; apply reaches_one; reflexivity.
  - destruct (eval fuel p s) as [[t c|t e| |]|] eqn:R; try discriminate E.
    all: eapply ReachStep; [reflexivity|]; eapply reaches_trans; [eapply IH; exact R|].
    + destruct c; cbn [next_statement] in E.
      * eapply ReachStep; [reflexivity|]. eapply IH; exact E.
      * inversion E; subst; apply reaches_one; reflexivity.
      * inversion E; subst; apply reaches_one; reflexivity.
      * inversion E; subst; apply reaches_one; reflexivity.
    + inversion E; subst; apply reaches_one; reflexivity.
    + inversion E; subst; apply reaches_one; reflexivity.
    + inversion E; subst; apply reaches_one; reflexivity.
  - destruct (test cond s) as [t [|]|t e| |] eqn:T; cbn [branch_statement] in E.
    + eapply ReachStep; [cbn [machine_step]; now rewrite T|]. eapply IH; exact E.
    + eapply ReachStep; [cbn [machine_step]; now rewrite T|]. eapply IH; exact E.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
  - destruct (test cond s) as [t [|]|t e| |] eqn:T; cbn [branch_statement] in E.
    + eapply ReachStep; [cbn [machine_step]; now rewrite T|].
      destruct (eval fuel body t) as [[u c|u e| |]|] eqn:R; try discriminate E.
      all: eapply reaches_trans; [eapply IH; exact R|].
      * destruct c; cbn [loop_statement] in E.
        -- eapply ReachStep; [reflexivity|]. eapply IH; exact E.
        -- inversion E; subst; apply reaches_one; reflexivity.
        -- inversion E; subst; apply reaches_one; reflexivity.
        -- eapply ReachStep; [reflexivity|]. eapply IH; exact E.
      * inversion E; subst; apply reaches_one; reflexivity.
      * inversion E; subst; apply reaches_one; reflexivity.
      * inversion E; subst; apply reaches_one; reflexivity.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
    + inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite T.
  - inversion E; subst; apply reaches_one; reflexivity.
  - destruct (eval fuel p s) as [[t c|t e| |]|] eqn:R; try discriminate E.
    all: eapply ReachStep; [reflexivity|]; eapply reaches_trans; [eapply IH; exact R|].
    + inversion E; subst; apply reaches_one; reflexivity.
    + cbn [catch_statement] in E. destruct (exception_kind_eq_dec e ex) as [Q|Q] eqn:C.
      * eapply ReachStep; [cbn [machine_step]; now rewrite C|]. eapply IH; exact E.
      * inversion E; subst; apply reaches_one; cbn [machine_step]; now rewrite C.
    + inversion E; subst; apply reaches_one; reflexivity.
    + inversion E; subst; apply reaches_one; reflexivity.
  - destruct (eval fuel p s) as [o|] eqn:R; [|discriminate].
    rewrite scope_some in E. inversion E; subst r.
    eapply ReachStep; [reflexivity|]. eapply reaches_trans; [eapply IH; exact R|].
    apply reaches_one; reflexivity.
  - destruct (eval fuel p s) as [o|] eqn:R; [|discriminate].
    rewrite noexcept_some in E. inversion E; subst r.
    eapply ReachStep; [reflexivity|]. eapply reaches_trans; [eapply IH; exact R|].
    apply reaches_one; reflexivity.
Qed.
Theorem evaluator_reaches_halt : forall fuel p s r,
  eval fuel p s = Some r -> reaches step (Running p s []) (Halted r).
Proof.
  intros. eapply reaches_trans; [eapply evaluator_reaches_yield; exact H|].
  apply reaches_one; reflexivity.
Qed.
Theorem machine_completed_evaluator_agreement : forall p s r fuel q,
  reaches step (Running p s []) (Halted r) -> eval fuel p s = Some q -> r = q.
Proof.
  intros p s r fuel q R E.
  assert (H : @Halted S A Op Test Expr r = @Halted S A Op Test Expr q).
  { eapply reaches_halted_unique; [exact R|eapply evaluator_reaches_halt; exact E|reflexivity|reflexivity]. }
  now inversion H.
Qed.
End Adequacy.
