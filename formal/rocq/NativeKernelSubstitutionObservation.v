From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls NativeKernelSubstitutionLayer NativeKernelNestedSubstitution NativeKernelSubstitutionSchedule NativeKernelSubstitutionPlan NativeKernelSubstitutionQuery.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Definition request_post job M m (o : outcome state rv) :=
  match o with
  | Returned t r => returns M m (request_result (request_checked job)) t r
  | Raised t e => returns M m (overflows (request_checked job)) t e
  | Undefined | Terminated => False
  end.

Definition observed_request g job M m a b c o :=
  below m M /\ request_valid job M a b c /\
  ends (invoke_request g job a b c) (State M m) o.

Theorem observation_exists : forall g job M m a b c, correct_calls g ->
  below m M -> request_valid job M a b c ->
  exists o, observed_request g job M m a b c o.
Proof.
  intros * Correct Below Args.
  destruct (invoke_correct _ Correct job M m a b c Below Args) as [o [End Post]].
  exists o. unfold observed_request. auto.
Qed.

Theorem observation_post : forall g job M m a b c o, correct_calls g ->
  observed_request g job M m a b c o -> request_post job M m o.
Proof.
  intros * Correct [Below [Ready [k Run]]].
  destruct (invoke_correct _ Correct job M m a b c Below Ready) as [v [[l Done] Post]].
  specialize (Run (Nat.max k l) (Nat.le_max_l _ _)). rewrite Done in Run by lia.
  injection Run as ->. exact Post.
Qed.

Definition request_storage_error (o : outcome state rv) :=
  match o with Raised _ e => only_allocation e | _ => False end.

Definition public_substitution_result job : outcome unit rv :=
  match request_checked job with
  | Some v => Returned tt (RVal v)
  | None => Raised tt SubstitutionFailure
  end.

Definition forget_request_state (o : outcome state rv) : outcome unit rv :=
  match o with
  | Returned _ r => Returned tt r
  | Raised _ e => Raised tt e
  | Undefined => Undefined
  | Terminated => Terminated
  end.

Lemma request_heap : forall job M m o, request_post job M m o ->
  exists t, memory t = M /\ m <= next t /\
    ((exists r, o = Returned t r) \/ (exists e, o = Raised t e)).
Proof.
  intros job M m [t r|t e| |] Post; try contradiction;
    destruct Post as [Mem [Clock _]]; exists t; repeat split; eauto.
Qed.

Theorem request_outcome : forall job M m o, request_post job M m o ->
  request_storage_error o \/ forget_request_state o = public_substitution_result job.
Proof.
  intros job M m [t r|t e| |] Post; try contradiction; unfold public_substitution_result.
  - destruct Post as [_ [_ [v [Ans ->]]]]. right. now rewrite Ans.
  - destruct Post as [_ [_ [Allocation|[-> Ans]]]]; [now left|right; now rewrite Ans].
Qed.

Theorem request_faults : forall job M m o, request_post job M m o ->
  o <> Undefined /\ o <> Terminated.
Proof. intros job M m []; cbn [request_post]; intuition discriminate. Qed.

Theorem request_agreement : forall g h job M m a b c M' m' a' b' c' o v,
  correct_calls g -> correct_calls h ->
  observed_request g job M m a b c o ->
  observed_request h job M' m' a' b' c' v ->
  ~ request_storage_error o -> ~ request_storage_error v ->
  forget_request_state o = forget_request_state v.
Proof.
  intros * G H X Y A B.
  pose proof (observation_post _ _ _ _ _ _ _ _ G X) as P.
  pose proof (observation_post _ _ _ _ _ _ _ _ H Y) as Q.
  destruct (request_outcome _ _ _ _ P), (request_outcome _ _ _ _ Q); congruence.
Qed.

Theorem plan_source_agreement : forall refuse plan source job M m a b c o v,
  observed_request (plan_calls refuse plan) job M m a b c o ->
  observed_request (base_calls source) job M m a b c v ->
  ~ request_storage_error o -> ~ request_storage_error v ->
  forget_request_state o = forget_request_state v.
Proof.
  intros * X Y. exact (request_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (plans_correct _ _) (base_correct _) X Y).
Qed.
