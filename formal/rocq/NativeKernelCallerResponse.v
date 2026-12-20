(* Compare a recorded normal or exceptional outcome with a computed
   outcome. Fail closed on fuel exhaustion, termination and UB. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
Import ListNotations.
Local Open Scope nat_scope.

Definition same_observation (x y : rv) :=
  match x,y with
  | RVal v,RVal w => value_same v w
  | RLoc p,RLoc q | RMove p,RMove q => place_same p q
  | _,_ => false
  end.

Theorem observation_exact : forall x y, same_observation x y = true <-> x = y.
Proof.
  intros [v|p|p] [w|q|q]; cbn [same_observation]; try (split;discriminate);
    rewrite ?value_same_iff,?place_same_iff; split; congruence.
Qed.

Definition usable_response (o : outcome state rv) :=
  match o with Returned _ _ | Raised _ _ => true | _ => false end.

Theorem usable_exact : forall o,
  usable_response o = true <-> o <> Undefined /\ o <> Terminated.
Proof. intros [s r|s e| |]; cbn [usable_response]; intuition congruence. Qed.

Definition compare_response (actual : option (outcome state rv)) expected :=
  match actual,expected with
  | Some (Returned s r),Returned t v => same_caller s t && same_observation r v
  | Some (Raised s e),Raised t f => same_caller s t && same_reply (Some e) (Some f)
  | _,_ => false
  end.

Theorem compare_response_exact : forall actual expected,
  compare_response actual expected = true <->
  actual = Some expected /\ expected <> Undefined /\ expected <> Terminated.
Proof.
  intros [[s r|s e| |]|] [t v|t f| |]; cbn [compare_response];
    rewrite ?andb_true_iff,?same_caller_exact,?same_reply_exact,?observation_exact;
    intuition congruence.
Qed.

Theorem compare_response_unique : forall actual x y,
  compare_response actual x = true -> compare_response actual y = true -> x = y.
Proof.
  intros * One Two. apply compare_response_exact in One,Two. destruct One,Two. congruence.
Qed.

Theorem compare_response_false : forall actual expected,
  compare_response actual expected = false <->
  actual <> Some expected \/ expected = Undefined \/ expected = Terminated.
Proof.
  intros actual expected. split.
  - intros Miss. destruct expected as [s r|s e| |]; [left|left|now right;left|now right;right];
      intros Eq; subst actual; rewrite <- not_true_iff_false,compare_response_exact in Miss;
      apply Miss; intuition congruence.
  - rewrite <- not_true_iff_false,compare_response_exact. tauto.
Qed.

Theorem compare_execution : forall (m : exec rv) s expected d,
  compare_response (m d s) expected = true -> m d s = Some expected.
Proof. intros * Match. exact (proj1 (proj1 (compare_response_exact _ _) Match)). Qed.

Theorem compare_eventually : forall (m : exec rv) s expected,
  (exists n, forall d, n <= d -> compare_response (m d s) expected = true) <->
  ends m s expected /\ expected <> Undefined /\ expected <> Terminated.
Proof.
  intros m s expected. split.
  - intros [n All]. split.
    + exists n. intros d Le. exact (compare_execution _ _ _ _ (All d Le)).
    + exact (proj2 (proj1 (compare_response_exact _ _) (All n (le_n n)))).
  - intros [[n All] Good]. exists n. intros d Le. apply compare_response_exact. now split;auto.
Qed.

Theorem compare_depth_agreement : forall (m : exec rv) s o r,
  ends m s o ->
  (forall n, exists d, n <= d /\ compare_response (m d s) r = true) ->
  o = r /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros m s o r [bound Run] Frequent.
  destruct (Frequent bound) as (d & Le & Same).
  apply compare_response_exact in Same as [Eq Good]. rewrite (Run d Le) in Eq.
  injection Eq as ->. now split.
Qed.
