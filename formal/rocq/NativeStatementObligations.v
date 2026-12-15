(* Path-sensitive Hoare rules for NativeStatementExecution. Unlike a global
   invariant imposed on every leaf, each control-flow path receives its own
   precondition. Loops use a supplied invariant and handle break/continue
   separately. The judgment proves partial correctness, not termination. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation.
Import ListNotations.
Module StatementObligations.
Section Rules.
Context {S A Op Test Expr : Type}.
Variables (action : Op -> computation S unit) (test : Test -> computation S bool)
  (expression : Expr -> computation S A).
Local Abbreviation stmt := (statement Op Test Expr).
Local Abbreviation result := (outcome S (control A)).
Definition assertion := S -> Prop.
Definition postcondition := result -> Prop.
Definition completed (Q : postcondition) (r : option result) : Prop :=
  match r with Some o => Q o | None => True end.
Definition sequence_post (R : assertion) (Q : postcondition) : postcondition := fun o =>
  match o with Returned s FallThrough => R s | _ => Q o end.
Definition loop_post (I : assertion) (Q : postcondition) : postcondition := fun o =>
  match o with
  | Returned s FallThrough | Returned s ContinueLoop => I s
  | Returned s BreakLoop => Q (Returned s FallThrough)
  | _ => Q o end.
Definition branch_post (Y N : assertion) (Q : postcondition) (o : outcome S bool) : Prop :=
  match o with
  | Returned s b => if b then Y s else N s
  | Raised s e => Q (Raised s e)
  | Undefined => Q Undefined
  | Terminated => Q Terminated end.
Definition catch_post ex (H : assertion) (Q : postcondition) : postcondition := fun o =>
  match o with Raised s e => if exception_kind_eq_dec e ex then H s else Q o | _ => Q o end.
Definition scope_post op (Q : postcondition) : postcondition := fun o => Q (close_scope (action op) o).
Definition noexcept_post (Q : postcondition) : postcondition := fun o => Q (close_noexcept o).

Inductive verifies : assertion -> stmt -> postcondition -> Prop :=
| VSkip : forall P Q, (forall s, P s -> Q (Returned s FallThrough)) -> verifies P StSkip Q
| VAction : forall P Q op, (forall s, P s -> Q (map_outcome (fun _ => FallThrough) (action op s))) ->
    verifies P (StAction op) Q
| VReturn : forall P Q e, (forall s, P s -> Q (map_outcome ReturnValue (expression e s))) ->
    verifies P (StReturn e) Q
| VBreak : forall P Q, (forall s, P s -> Q (Returned s BreakLoop)) -> verifies P StBreak Q
| VContinue : forall P Q, (forall s, P s -> Q (Returned s ContinueLoop)) -> verifies P StContinue Q
| VSequence : forall P R Q p q,
    verifies P p (sequence_post R Q) -> verifies R q Q -> verifies P (StSequence p q) Q
| VIf : forall P Y N Q cond p q,
    (forall s, P s -> branch_post Y N Q (test cond s)) ->
    verifies Y p Q -> verifies N q Q -> verifies P (StIf cond p q) Q
| VWhile : forall P I R Q cond body,
    (forall s, P s -> I s) ->
    (forall s, I s -> branch_post R (fun t => Q (Returned t FallThrough)) Q (test cond s)) ->
    verifies R body (loop_post I Q) -> verifies P (StWhile cond body) Q
| VThrow : forall P Q ex, (forall s, P s -> Q (Raised s ex)) -> verifies P (StThrow ex) Q
| VCatch : forall P H Q p ex handler,
    verifies P p (catch_post ex H Q) -> verifies H handler Q -> verifies P (StCatch p ex handler) Q
| VScope : forall P Q p cleanup,
    verifies P p (scope_post cleanup Q) -> verifies P (StScope p cleanup) Q
| VNoexcept : forall P Q p,
    verifies P p (noexcept_post Q) -> verifies P (StNoexcept p) Q
| VConsequence : forall P P' Q Q' p,
    (forall s, P s -> P' s) -> verifies P' p Q' -> (forall o, Q' o -> Q o) -> verifies P p Q.

Lemma completed_mono : forall Q R r,
  (forall o, Q o -> R o) -> completed Q r -> completed R r.
Proof. intros Q R [o|] M H; [now apply M|exact I]. Qed.
Lemma sequence_completed : forall R Q r next,
  completed (sequence_post R Q) r -> (forall s, R s -> completed Q (next s)) ->
  completed Q (next_statement r next).
Proof. intros R Q [[s c|s e| |]|] next H N; simpl in *; try exact H; destruct c; simpl in *; auto. Qed.
Lemma branch_completed : forall Y N Q o yes no,
  branch_post Y N Q o -> (forall s, Y s -> completed Q (yes s)) ->
  (forall s, N s -> completed Q (no s)) -> completed Q (branch_statement o yes no).
Proof. intros Y N Q [s []|s e| |] yes no H A0 B0; simpl in *; auto. Qed.
Lemma loop_completed : forall I Q r next,
  completed (loop_post I Q) r -> (forall s, I s -> completed Q (next s)) ->
  completed Q (loop_statement r next).
Proof. intros I Q [[s c|s e| |]|] next H N; simpl in *; try exact H; destruct c; simpl in *; auto. Qed.
Lemma catch_completed : forall ex H Q r handler,
  completed (catch_post ex H Q) r -> (forall s, H s -> completed Q (handler s)) ->
  completed Q (catch_statement r ex handler).
Proof.
  intros ex H Q [[s c|s e| |]|] handler C R; simpl in *; try exact C.
  destruct (exception_kind_eq_dec e ex); simpl in *; auto.
Qed.
Lemma scope_completed : forall op Q r,
  completed (scope_post op Q) r -> completed Q (scoped_result r (action op)).
Proof. intros op Q [[s c|s e| |]|] H; exact H. Qed.
Lemma noexcept_completed : forall Q r,
  completed (noexcept_post Q) r -> completed Q (noexcept_statement r).
Proof. intros Q [[s c|s e| |]|] H; exact H. Qed.

(* The consequence rule is handled by induction on the derivation inside the
   induction on fuel, so it does not consume any execution budget. *)
Theorem verifies_sound : forall fuel P p Q s,
  verifies P p Q -> P s -> completed Q (execute_statement action test expression fuel p s).
Proof.
  induction fuel as [|fuel IH]; intros P p Q s D Pre; [exact I|].
  revert s Pre. induction D as
    [P Q H |P Q op H |P Q e H |P Q H |P Q H
    |P R Q p q Dp IHp Dq IHq
    |P Y N Q cond p q Guard Dp IHp Dq IHq
    |P Inv R Q cond body Entry Guard Db IHb
    |P Q ex H |P H Q p ex handler Dp IHp Dh IHh
    |P Q p cleanup Dp IHp |P Q p Dp IHp
    |P P' Q Q' p PreImp Dp IHp PostImp]; intros s Pre; cbn [execute_statement].
  - now apply H.
  - now apply H.
  - now apply H.
  - now apply H.
  - now apply H.
  - eapply sequence_completed; [eapply IH; eauto|intros; eapply IH; eauto].
  - eapply branch_completed; [now apply Guard|intros; eapply IH; eauto|intros; eapply IH; eauto].
  - eapply branch_completed.
    + apply Guard, Entry, Pre.
    + intros t R0. apply loop_completed with (I:=Inv).
      * eapply IH; eauto.
      * intros u I0. eapply IH with (P:=Inv); [eapply VWhile with (I:=Inv) (R:=R); eauto|exact I0].
    + intros t Q0. exact Q0.
  - now apply H.
  - eapply catch_completed; [eapply IH; eauto|intros; eapply IH; eauto].
  - apply scope_completed. eapply IH; eauto.
  - apply noexcept_completed. eapply IH; eauto.
  - eapply completed_mono; [exact PostImp|]. apply IHp, PreImp, Pre.
Qed.
Theorem completed_postcondition : forall P p Q s o,
  verifies P p Q -> P s -> finite_statement_execution action test expression p s o -> Q o.
Proof.
  intros P p Q s o D Pre [fuel E].
  pose proof (verifies_sound fuel P p Q s D Pre) as H. rewrite E in H. exact H.
Qed.
Theorem verified_no_undefined : forall P p Q s fuel,
  verifies P p Q -> ~ Q Undefined -> P s ->
  execute_statement action test expression fuel p s <> Some Undefined.
Proof.
  intros P p Q s fuel D Safe Pre E. apply Safe.
  eapply completed_postcondition; [exact D|exact Pre|exists fuel; exact E].
Qed.
(* A ranked loop may use this postcondition on each body derivation. It
   proves descent for actual completed continuing iterations, not a claim
   that the body itself terminates. *)
Definition ranked_loop_post (I : assertion) (rank : S -> nat) (entry : S)
  (Q : postcondition) : postcondition := fun o =>
  match o with
  | Returned s FallThrough | Returned s ContinueLoop => I s /\ rank s < rank entry
  | Returned s BreakLoop => Q (Returned s FallThrough)
  | _ => Q o end.
Theorem ranked_body_descends : forall P p Inv rank entry Q s o,
  verifies P p (ranked_loop_post Inv rank entry Q) -> P s ->
  finite_statement_execution action test expression p s o ->
  forall t, (o = Returned t FallThrough \/ o = Returned t ContinueLoop) -> Inv t /\ rank t < rank entry.
Proof.
  intros P p Inv rank entry Q s o D Pre Run t [E|E]; subst o;
    exact (completed_postcondition _ _ _ _ _ D Pre Run).
Qed.
End Rules.
End StatementObligations.
