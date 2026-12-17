(* Compositional finite execution of the statement forms needed by the
   native source bridge.  The leaf algebra is supplied by concrete native
   memory/arithmetic/container operations, not by an oracle for acceptance.
   Fuel bounds the evaluator's derivation depth, not the native step counter.
   No successful or exceptional result is manufactured on exhaustion. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution.
Import ListNotations.

Inductive control (A : Type) :=
| FallThrough | ReturnValue : A -> control A | BreakLoop | ContinueLoop.
Arguments FallThrough {A}.
Arguments ReturnValue {A} _.
Arguments BreakLoop {A}.
Arguments ContinueLoop {A}.

Inductive statement (Op Test Expr : Type) :=
| StSkip
| StAction : Op -> statement Op Test Expr
| StReturn : Expr -> statement Op Test Expr
| StBreak | StContinue
| StSequence : statement Op Test Expr -> statement Op Test Expr -> statement Op Test Expr
| StIf : Test -> statement Op Test Expr -> statement Op Test Expr -> statement Op Test Expr
| StWhile : Test -> statement Op Test Expr -> statement Op Test Expr
| StThrow : exception_kind -> statement Op Test Expr
| StCatch : statement Op Test Expr -> exception_kind -> statement Op Test Expr -> statement Op Test Expr
| StScope : statement Op Test Expr -> Op -> statement Op Test Expr
| StNoexcept : statement Op Test Expr -> statement Op Test Expr.
Arguments StSkip {Op Test Expr}.
Arguments StAction {Op Test Expr} _.
Arguments StReturn {Op Test Expr} _.
Arguments StBreak {Op Test Expr}.
Arguments StContinue {Op Test Expr}.
Arguments StSequence {Op Test Expr} _ _.
Arguments StIf {Op Test Expr} _ _ _.
Arguments StWhile {Op Test Expr} _ _.
Arguments StThrow {Op Test Expr} _.
Arguments StCatch {Op Test Expr} _ _ _.
Arguments StScope {Op Test Expr} _ _.
Arguments StNoexcept {Op Test Expr} _.

Definition exception_kind_eq_dec : forall x y : exception_kind, {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.

(* Generalize NativeExecution.scoped to the partial evaluator, where a
   missing result is not an exception or an undefined C++ execution. *)
Definition scoped_result {S A} (r : option (outcome S A))
    (destroy : computation S unit) : option (outcome S A) :=
  match r with
  | None => None
  | Some (Returned t a) => Some (scoped (fun _ => Returned t a) destroy t)
  | Some (Raised t ex) => Some (scoped (fun _ => Raised t ex) destroy t)
  | Some Undefined => Some Undefined
  | Some Terminated => Some Terminated
  end.
Definition map_outcome {S A B} (f : A -> B) (o : outcome S A) : outcome S B :=
  match o with Returned s a => Returned s (f a) | Raised s ex => Raised s ex
  | Undefined => Undefined | Terminated => Terminated end.
Definition next_statement {S A} (r : option (outcome S (control A)))
    (next : S -> option (outcome S (control A))) :=
  match r with Some (Returned t FallThrough) => next t | _ => r end.
Definition branch_statement {S A} (r : outcome S bool)
    (yes no : S -> option (outcome S (control A))) : option (outcome S (control A)) :=
  match r with Returned t b => if b then yes t else no t
  | Raised t ex => Some (Raised t ex) | Undefined => Some Undefined | Terminated => Some Terminated end.
Definition loop_statement {S A} (r : option (outcome S (control A)))
    (next : S -> option (outcome S (control A))) :=
  match r with
  | Some (Returned t FallThrough) | Some (Returned t ContinueLoop) => next t
  | Some (Returned t BreakLoop) => Some (Returned t FallThrough)
  | _ => r end.
Definition catch_statement {S A} (r : option (outcome S (control A))) caught
    (handler : S -> option (outcome S (control A))) :=
  match r with Some (Raised t ex) => if exception_kind_eq_dec ex caught then handler t else r | _ => r end.
Definition noexcept_statement {S A} (r : option (outcome S A)) :=
  match r with Some (Raised _ _) => Some Terminated | _ => r end.

Section Execute.
Context {S A Op Test Expr : Type}.
Variable action : Op -> computation S unit.
Variable test : Test -> computation S bool.
Variable expression : Expr -> computation S A.
Definition program := statement Op Test Expr.
Definition result := option (outcome S (control A)).

Fixpoint execute_statement (fuel : nat) (p : program) (s : S) {struct fuel} : result :=
  match fuel with
  | O => None
  | Datatypes.S k =>
    match p with
    | StSkip => Some (Returned s FallThrough)
    | StAction op => Some (map_outcome (fun _ => FallThrough) (action op s))
    | StReturn exp => Some (map_outcome ReturnValue (expression exp s))
    | StBreak => Some (Returned s BreakLoop)
    | StContinue => Some (Returned s ContinueLoop)
    | StSequence p q => next_statement (execute_statement k p s) (execute_statement k q)
    | StIf cond p q => branch_statement (test cond s) (execute_statement k p) (execute_statement k q)
    | StWhile cond body => branch_statement (test cond s)
        (fun t => loop_statement (execute_statement k body t) (execute_statement k (StWhile cond body)))
        (fun t => Some (Returned t FallThrough))
    | StThrow ex => Some (Raised s ex)
    | StCatch p ex handler => catch_statement (execute_statement k p s) ex (execute_statement k handler)
    | StScope p cleanup => scoped_result (execute_statement k p s) (action cleanup)
    | StNoexcept p => noexcept_statement (execute_statement k p s)
    end
  end.

(* A partial result is safe iff every state it returns or exposes during
   unwinding satisfies the invariant.  Termination is not UB; exhaustion
   makes no claim about further execution.  The theorem below is a local
   composition theorem and does not infer a leaf contract from source bytes. *)
Definition outcome_safe {B} (I : S -> Prop) (r : outcome S B) : Prop :=
  match r with Returned s _ | Raised s _ => I s | Undefined => False | Terminated => True end.
Definition result_safe (I : S -> Prop) (r : result) : Prop :=
  match r with Some o => outcome_safe I o | None => True end.
Definition safe_leaf {B} I (f : computation S B) := forall s, I s -> outcome_safe I (f s).
Lemma map_outcome_safe : forall B D I (f : B -> D) r,
  outcome_safe I r -> outcome_safe I (map_outcome f r).
Proof. intros B D I f [s b|s ex| |]; exact (fun H => H). Qed.
Lemma next_statement_safe : forall I r next,
  result_safe I r -> (forall s, I s -> result_safe I (next s)) -> result_safe I (next_statement r next).
Proof.
  intros I [[s c|s ex| |]|] next R N; simpl in *; try exact R.
  destruct c; simpl in *; auto.
Qed.
Lemma branch_statement_safe : forall I r yes no,
  outcome_safe I r -> (forall s, I s -> result_safe I (yes s)) ->
  (forall s, I s -> result_safe I (no s)) -> result_safe I (branch_statement r yes no).
Proof. intros I [s [|]|s ex| |] yes no R Y N; simpl in *; auto. Qed.
Lemma loop_statement_safe : forall I r next,
  result_safe I r -> (forall s, I s -> result_safe I (next s)) -> result_safe I (loop_statement r next).
Proof.
  intros I [[s c|s ex| |]|] next R N; simpl in *; try exact R.
  destruct c; simpl in *; auto.
Qed.
Lemma catch_statement_safe : forall I r ex handler,
  result_safe I r -> (forall s, I s -> result_safe I (handler s)) ->
  result_safe I (catch_statement r ex handler).
Proof.
  intros I [[s c|s raised| |]|] ex handler R H; simpl in *; try exact R.
  destruct (exception_kind_eq_dec raised ex); simpl; auto.
Qed.
Lemma scoped_result_safe : forall I r cleanup,
  result_safe I r -> safe_leaf I cleanup -> result_safe I (scoped_result r cleanup).
Proof.
  intros I [[s c|s ex| |]|] cleanup R C; simpl in *; try exact R.
  - specialize (C s R). unfold scoped. destruct (cleanup s) as [t []|t raised| |]; simpl in *; auto.
  - specialize (C s R). unfold scoped. destruct (cleanup s) as [t []|t raised| |]; simpl in *; auto.
Qed.
Lemma noexcept_statement_safe : forall I r,
  result_safe I r -> result_safe I (noexcept_statement r).
Proof. intros I [[s c|s ex| |]|] R; simpl in *; auto. Qed.

Theorem execute_statement_safe : forall I,
  (forall op, safe_leaf I (action op)) -> (forall cond, safe_leaf I (test cond)) ->
  (forall exp, safe_leaf I (expression exp)) ->
  forall fuel p s, I s -> result_safe I (execute_statement fuel p s).
Proof.
  intros I Act TestSafe Exp fuel. induction fuel as [|k IH]; intros p s W; [constructor|].
  destruct p as [|op|exp| | |p q|cond p q|cond body|ex|p ex handler|p cleanup|p]; cbn [execute_statement].
  - exact W.
  - apply map_outcome_safe, Act, W.
  - apply map_outcome_safe, Exp, W.
  - exact W.
  - exact W.
  - apply next_statement_safe; [apply IH|intros; apply IH]; assumption.
  - apply branch_statement_safe; [apply TestSafe|intros; apply IH|intros; apply IH]; assumption.
  - apply branch_statement_safe.
    + apply TestSafe, W.
    + intros t T. apply loop_statement_safe; [apply IH|intros; apply IH]; assumption.
    + intros t T. exact T.
  - exact W.
  - apply catch_statement_safe; [apply IH|intros; apply IH]; assumption.
  - apply scoped_result_safe; [apply IH; exact W|apply Act].
  - apply noexcept_statement_safe, IH, W.
Qed.
Corollary execute_statement_no_undefined : forall I,
  (forall op, safe_leaf I (action op)) -> (forall cond, safe_leaf I (test cond)) ->
  (forall exp, safe_leaf I (expression exp)) ->
  forall fuel p s, I s -> execute_statement fuel p s <> Some Undefined.
Proof.
  intros I Act TestSafe Exp fuel p s W E.
  pose proof (execute_statement_safe I Act TestSafe Exp fuel p s W) as Safe.
  rewrite E in Safe. exact Safe.
Qed.
Corollary execute_statement_return_preserves : forall I,
  (forall op, safe_leaf I (action op)) -> (forall cond, safe_leaf I (test cond)) ->
  (forall exp, safe_leaf I (expression exp)) ->
  forall fuel p s t v, I s -> execute_statement fuel p s = Some (Returned t v) -> I t.
Proof.
  intros I Act TestSafe Exp fuel p s t v W E.
  pose proof (execute_statement_safe I Act TestSafe Exp fuel p s W) as Safe.
  now rewrite E in Safe.
Qed.

(* The evaluator gives priority to the first non-normal control transfer.
   In particular return/break/continue never execute the next statement. *)
Theorem sequence_return_skips : forall fuel p q s t a,
  execute_statement fuel p s = Some (Returned t (ReturnValue a)) ->
  execute_statement (Datatypes.S fuel) (StSequence p q) s = Some (Returned t (ReturnValue a)).
Proof. intros. cbn [execute_statement]. now rewrite H. Qed.
Theorem sequence_undefined_propagates : forall fuel p q s,
  execute_statement fuel p s = Some Undefined ->
  execute_statement (Datatypes.S fuel) (StSequence p q) s = Some Undefined.
Proof. intros. cbn [execute_statement]. now rewrite H. Qed.
Theorem catch_cannot_recover_undefined : forall fuel p ex handler s,
  execute_statement fuel p s = Some Undefined ->
  execute_statement (Datatypes.S fuel) (StCatch p ex handler) s = Some Undefined.
Proof. intros. cbn [execute_statement]. now rewrite H. Qed.
Theorem catch_exact_exception : forall fuel p ex handler s t,
  execute_statement fuel p s = Some (Raised t ex) ->
  execute_statement (Datatypes.S fuel) (StCatch p ex handler) s = execute_statement fuel handler t.
Proof.
  intros. cbn [execute_statement]. rewrite H. unfold catch_statement.
  destruct (exception_kind_eq_dec ex ex); [reflexivity|contradiction].
Qed.
Theorem scope_return_runs_cleanup : forall fuel p cleanup s t u c,
  execute_statement fuel p s = Some (Returned t c) -> action cleanup t = Returned u tt ->
  execute_statement (Datatypes.S fuel) (StScope p cleanup) s = Some (Returned u c).
Proof. intros. cbn [execute_statement]. rewrite H. cbn [scoped_result scoped]. now rewrite H0. Qed.
Theorem scope_unwind_runs_cleanup : forall fuel p cleanup s t u ex,
  execute_statement fuel p s = Some (Raised t ex) -> action cleanup t = Returned u tt ->
  execute_statement (Datatypes.S fuel) (StScope p cleanup) s = Some (Raised u ex).
Proof. intros. cbn [execute_statement]. rewrite H. cbn [scoped_result scoped]. now rewrite H0. Qed.
Theorem scope_unwind_second_exception : forall fuel p cleanup s t u ex ex',
  execute_statement fuel p s = Some (Raised t ex) -> action cleanup t = Raised u ex' ->
  execute_statement (Datatypes.S fuel) (StScope p cleanup) s = Some Terminated.
Proof. intros. cbn [execute_statement]. rewrite H. cbn [scoped_result scoped]. now rewrite H0. Qed.
Theorem statement_noexcept_exception : forall fuel p s t ex,
  execute_statement fuel p s = Some (Raised t ex) ->
  execute_statement (Datatypes.S fuel) (StNoexcept p) s = Some Terminated.
Proof. intros. cbn [execute_statement]. now rewrite H. Qed.
Theorem loop_break_is_normal : forall fuel cond body s t u,
  test cond s = Returned t true -> execute_statement fuel body t = Some (Returned u BreakLoop) ->
  execute_statement (Datatypes.S fuel) (StWhile cond body) s = Some (Returned u FallThrough).
Proof. intros. cbn [execute_statement]. rewrite H. cbn [branch_statement]. now rewrite H0. Qed.
Theorem loop_continue_retests : forall fuel cond body s t u,
  test cond s = Returned t true -> execute_statement fuel body t = Some (Returned u ContinueLoop) ->
  execute_statement (Datatypes.S fuel) (StWhile cond body) s = execute_statement fuel (StWhile cond body) u.
Proof. intros. cbn [execute_statement]. rewrite H. cbn [branch_statement]. now rewrite H0. Qed.
Theorem scope_exhaustion_not_cleanup : forall fuel p cleanup s,
  execute_statement fuel p s = None ->
  execute_statement (Datatypes.S fuel) (StScope p cleanup) s = None.
Proof. intros. cbn [execute_statement]. now rewrite H. Qed.
(* A completed finite execution cannot change its result when the evaluator
   receives more derivation fuel. In particular a refusal, exception or UB
   cannot turn into a successful return merely by changing the fuel. *)
Definition completed_result_extends (a b : result) : Prop :=
  forall r, a = Some r -> b = Some r.
Lemma completed_next : forall a b f g,
  completed_result_extends a b ->
  (forall s, completed_result_extends (f s) (g s)) ->
  completed_result_extends (next_statement a f) (next_statement b g).
Proof.
  unfold completed_result_extends. intros [[s c|s ex| |]|] b f g H K r E; try discriminate.
  - specialize (H _ eq_refl). subst b. destruct c; simpl in *; eauto.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). now subst b.
Qed.
Lemma completed_branch : forall t f g h j,
  (forall s, completed_result_extends (f s) (g s)) ->
  (forall s, completed_result_extends (h s) (j s)) ->
  completed_result_extends (branch_statement t f h) (branch_statement t g j).
Proof.
  unfold completed_result_extends. intros [s [|]|s ex| |] f g h j F H r E; simpl in *; auto.
Qed.
Lemma completed_loop : forall a b f g,
  completed_result_extends a b ->
  (forall s, completed_result_extends (f s) (g s)) ->
  completed_result_extends (loop_statement a f) (loop_statement b g).
Proof.
  unfold completed_result_extends. intros [[s c|s ex| |]|] b f g H K r E; try discriminate.
  - specialize (H _ eq_refl). subst b. destruct c; simpl in *; eauto.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). now subst b.
Qed.
Lemma completed_catch : forall a b ex f g,
  completed_result_extends a b ->
  (forall s, completed_result_extends (f s) (g s)) ->
  completed_result_extends (catch_statement a ex f) (catch_statement b ex g).
Proof.
  unfold completed_result_extends. intros [[s c|s raised| |]|] b ex f g H K r E; try discriminate.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). subst b. simpl in *. destruct (exception_kind_eq_dec raised ex); eauto.
  - specialize (H _ eq_refl). now subst b.
  - specialize (H _ eq_refl). now subst b.
Qed.
Lemma completed_scope : forall a b cleanup,
  completed_result_extends a b ->
  completed_result_extends (scoped_result a cleanup) (scoped_result b cleanup).
Proof.
  intros [a|] b cleanup H r E; [|discriminate]. specialize (H _ eq_refl). now subst b.
Qed.
Lemma completed_noexcept : forall a b,
  completed_result_extends a b ->
  completed_result_extends (noexcept_statement a) (noexcept_statement b).
Proof.
  intros [a|] b H r E; [|discriminate]. specialize (H _ eq_refl). now subst b.
Qed.
Theorem execute_statement_more_fuel : forall fuel p s,
  completed_result_extends (execute_statement fuel p s) (execute_statement (Datatypes.S fuel) p s).
Proof.
  induction fuel as [|k IH]; intros p s; [intros r E; discriminate|].
  destruct p as [|op|exp| | |p q|cond p q|cond body|ex|p ex handler|p cleanup|p];
    cbn [execute_statement].
  - intros r E; exact E.
  - intros r E; exact E.
  - intros r E; exact E.
  - intros r E; exact E.
  - intros r E; exact E.
  - apply completed_next; [apply IH|intros; apply IH].
  - apply completed_branch; intros; apply IH.
  - apply completed_branch.
    + intros t. apply completed_loop; [apply IH|intros; apply IH].
    + intros t r E. exact E.
  - intros r E; exact E.
  - apply completed_catch; [apply IH|intros; apply IH].
  - apply completed_scope, IH.
  - apply completed_noexcept, IH.
Qed.
Theorem execute_statement_fuel_monotone : forall f g p s r,
  f <= g -> execute_statement f p s = Some r -> execute_statement g p s = Some r.
Proof.
  intros f g p s r L E. induction L as [|g L IH]; [exact E|].
  eapply execute_statement_more_fuel. exact IH.
Qed.
(* Fuel-independent finite semantics, exposing only completed derivations.
   This is a conservative completion of the existing executable semantics,
   not a claim about diverging C++ executions or machine-code execution. *)
Definition finite_statement_execution (p : program) (s : S) (r : outcome S (control A)) : Prop :=
  exists fuel, execute_statement fuel p s = Some r.
Theorem finite_statement_deterministic : forall p s r q,
  finite_statement_execution p s r -> finite_statement_execution p s q -> r = q.
Proof.
  intros p s r q [f F] [g G].
  pose proof (execute_statement_fuel_monotone f (Nat.max f g) p s r (Nat.le_max_l _ _) F) as A0.
  pose proof (execute_statement_fuel_monotone g (Nat.max f g) p s q (Nat.le_max_r _ _) G) as B0.
  congruence.
Qed.
Theorem finite_statement_safe : forall I,
  (forall op, safe_leaf I (action op)) -> (forall cond, safe_leaf I (test cond)) ->
  (forall exp, safe_leaf I (expression exp)) ->
  forall p s r, I s -> finite_statement_execution p s r -> outcome_safe I r.
Proof.
  intros I Act TestSafe Exp p s r W [fuel E].
  pose proof (execute_statement_safe I Act TestSafe Exp fuel p s W) as Safe.
  rewrite E in Safe. exact Safe.
Qed.
Theorem finite_statement_no_undefined : forall I,
  (forall op, safe_leaf I (action op)) -> (forall cond, safe_leaf I (test cond)) ->
  (forall exp, safe_leaf I (expression exp)) ->
  forall p s, I s -> ~ finite_statement_execution p s Undefined.
Proof.
  intros I Act TestSafe Exp p s W E.
  exact (finite_statement_safe I Act TestSafe Exp p s Undefined W E).
Qed.
End Execute.
