(* The source heap stays a snapshot. Each successful captured call is
   compared separately, using the actual clock at that call. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelLinearState NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelExpressionExit
  NativeKernelExpressionScan NativeKernelScannedSubtraction NativeKernelSubtractionInputs
  NativeKernelSubtractionReplay.
Import ListNotations.
Local Open Scope nat_scope.

Theorem checked_history : forall E low under im V m lhs rhs M n a b R x D y t u os s,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) ->
  attempts E lhs rhs (State V m) os s ->
  Forall (decoded_exit E R D x y) os /\ memory s = V /\ advances_store (State V m) s /\
  check_inputs E low under im (memory s) (next s) lhs rhs M n a b =
    Some ((R,x),(D,y),(t,u)).
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u os s Check Run.
  destruct (proj1 (check_inputs_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Check)
    as (Live & _ & _ & Scan & _).
  destruct (retries_safe _ _ _ _ _ _ _ _ _ _ _ _ _ Live Scan Run)
    as [Answers [Keep [Step _]]].
  split; [exact Answers|]. split; [exact Keep|]. split; [exact Step|].
  exact (inputs_preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Keep (proj1 Step)).
Qed.

Lemma attempt_split : forall E lhs rhs s pre o post last,
  attempts E lhs rhs s (pre ++ o :: post) last ->
  exists at_call depth, attempts E lhs rhs s pre at_call /\
    builder_subtract E lhs rhs depth at_call = Some o /\
    attempts E lhs rhs (exit_state at_call o) post last.
Proof.
  intros E lhs rhs s pre. revert s. induction pre as [|x pre IH]; intros s o post last Run.
  - inversion Run; subst. eexists _,_. split; [constructor|]. split; eassumption.
  - inversion Run; subst.
    match goal with H : attempts _ _ _ _ (pre ++ _ :: _) _ |- _ =>
      destruct (IH _ _ _ _ H) as (q & k & Head & At & Tail) end.
    exists q,k. split; [econstructor; eassumption|auto].
Qed.

Theorem replay_at_call : forall E low under im V m lhs rhs M n a b R x D y t u
    pre post returned payload last,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) ->
  attempts E lhs rhs (State V m) (pre ++ Returned returned (expression_success payload) :: post) last ->
  exists k depth,
    m <= k /\ k <= next returned /\ next returned <= next last /\
    attempts E lhs rhs (State V m) pre (State V k) /\
    builder_subtract E lhs rhs depth (State V k) = Some (Returned returned (expression_success payload)) /\
    attempts E lhs rhs returned post last /\
    replayed E im V k lhs rhs M n a b R x D y t u payload.
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u pre post returned payload last Check Run.
  destruct (attempt_split _ _ _ _ _ _ _ _ Run) as ([W k] & depth & Head & At & Tail).
  destruct (checked_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Head)
    as [_ [Keep [First Ready]]]. cbn [memory] in Keep. subst W.
  destruct (checked_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)
    as (o & _ & Unique & Exit & Next).
  specialize (Unique depth _ At). subst o.
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [_ [Middle _]].
  destruct returned as [P j].
  destruct (checked_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tail)
    as [_ [_ [End _]]].
  exists k,depth. split; [exact (proj1 First)|]. split; [exact Middle|]. split; [exact (proj1 End)|].
  split; [exact Head|]. split; [exact At|]. split; [exact Tail|].
  exact (checked_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready At).
Qed.

Lemma same_decoded_arguments : forall E F le lf ue uf i j V lhs rhs R x D y P c Q d,
  scan_operands E le ue i V lhs rhs = Some ((R,x),(D,y)) ->
  scan_operands F lf uf j V lhs rhs = Some ((P,c),(Q,d)) ->
  R = P /\ x = c /\ D = Q /\ y = d.
Proof.
  intros E F le lf ue uf i j V lhs rhs R x D y P c Q d Left Right.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Left) as [[L _] [[H _] _]].
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Right) as [[K _] [[G _] _]].
  rewrite L in K. rewrite H in G. injection K as -> ->. injection G as -> ->. auto.
Qed.

Theorem consistent_successes : forall E F le lf ue uf i j V m n lhs rhs R x D y P c Q d
    os ps s t v w a b,
  live (State V m) -> live (State V n) ->
  scan_operands E le ue i V lhs rhs = Some ((R,x),(D,y)) ->
  scan_operands F lf uf j V lhs rhs = Some ((P,c),(Q,d)) ->
  attempts E lhs rhs (State V m) os s -> attempts F lhs rhs (State V n) ps t ->
  In (Returned v (expression_success a)) os -> In (Returned w (expression_success b)) ps ->
  a = b /\ memory s = memory t.
Proof.
  intros E F le lf ue uf i j V m n lhs rhs R x D y P c Q d os ps s t v w a b
    Live Other Left Right Run Runs InL InR.
  destruct (same_decoded_arguments _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Left Right)
    as [<- [<- [<- <-]]].
  destruct (retries_safe _ _ _ _ _ _ _ _ _ _ _ _ _ Live Left Run) as [L [M _]].
  destruct (retries_safe _ _ _ _ _ _ _ _ _ _ _ _ _ Other Right Runs) as [H [N _]].
  rewrite Forall_forall in L,H. specialize (L _ InL). specialize (H _ InR).
  destruct L as [[A _]|[err [Bad _]]]; [|discriminate].
  destruct H as [[B _]|[err [Bad _]]]; [|discriminate].
  split; [unfold expression_success in A,B; congruence|now rewrite M,N].
Qed.
