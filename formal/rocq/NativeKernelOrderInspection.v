From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderDepthTest.
From CppL Require Import NativeKernelOrderProfiles NativeKernelScheduleTransport NativeKernelExactSlots NativeKernelTrialTransport NativeKernelOrderPartition NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
From CppL Require Import NativeKernelOrderSlots.
From CppL Require Import NativeKernelOrderCoupling.
From CppL Require Import NativeKernelSlotProfiles.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive verdict :=
| AcceptedAnswer
| NeedDepth
| InvalidAnswer
| TerminatedAnswer
| RejectedReturn
| RejectedException.

Section Inspection.
Variable accept : state -> rv -> bool.
Variable allow : state -> exception_kind -> bool.

Definition inspect (answer : option (outcome state rv)) :=
  match answer with
  | None => NeedDepth
  | Some Undefined => InvalidAnswer
  | Some Terminated => TerminatedAnswer
  | Some (Returned t r) => if accept t r then AcceptedAnswer else RejectedReturn
  | Some (Raised t e) => if allow t e then AcceptedAnswer else RejectedException
  end.

Definition permitted_answer (o : outcome state rv) :=
  meets_exit (fun t r => accept t r = true) (fun t e => allow t e = true) o.

Lemma inspection_pass : forall a, inspect a = AcceptedAnswer <->
  exists o, a = Some o /\ permitted_answer o.
Proof.
  intros a. split.
  - destruct a as [[t r|t e| |]|];cbn [inspect];try discriminate.
    + destruct (accept t r) eqn:Ok;[|discriminate]. intros _. exists (Returned t r). now split.
    + destruct (allow t e) eqn:Ok;[|discriminate]. intros _. exists (Raised t e). now split.
  - intros ([t r|t e| |] & -> & Good);cbn [permitted_answer meets_exit] in Good;try contradiction;
      cbn [inspect];now rewrite Good.
Qed.

Lemma inspection_wait : forall a, inspect a = NeedDepth <-> a = None.
Proof.
  intros [[t r|t e| |]|];cbn [inspect];try destruct (accept t r);try destruct (allow t e);
    split;congruence.
Qed.

Lemma inspection_invalid : forall a, inspect a = InvalidAnswer <-> a = Some Undefined.
Proof.
  intros [[t r|t e| |]|];cbn [inspect];try destruct (accept t r);try destruct (allow t e);
    split;congruence.
Qed.

Lemma inspection_termination : forall a, inspect a = TerminatedAnswer <-> a = Some Terminated.
Proof.
  intros [[t r|t e| |]|];cbn [inspect];try destruct (accept t r);try destruct (allow t e);
    split;congruence.
Qed.

Lemma inspection_return : forall a, inspect a = RejectedReturn <->
  exists t r, a = Some (Returned t r) /\ accept t r = false.
Proof.
  intros a. split.
  - destruct a as [[t r|t e| |]|];cbn [inspect];try discriminate.
    + destruct (accept t r) eqn:Bad;[discriminate|]. intros _. now exists t,r.
    + destruct (allow t e);discriminate.
  - intros (t & r & -> & Bad). cbn [inspect]. now rewrite Bad.
Qed.

Lemma inspection_raise : forall a, inspect a = RejectedException <->
  exists t e, a = Some (Raised t e) /\ allow t e = false.
Proof.
  intros a. split.
  - destruct a as [[t r|t e| |]|];cbn [inspect];try discriminate.
    + destruct (accept t r);discriminate.
    + destruct (allow t e) eqn:Bad;[discriminate|]. intros _. now exists t,e.
  - intros (t & e & -> & Bad). cbn [inspect]. now rewrite Bad.
Qed.

Variable us : list operand.
Variable k : list rv -> exec rv.
Variable s : state.

Definition audit_plan d plan := inspect (compile_plan rv plan us k d s).

Fixpoint first_issue d plans : option (list nat * verdict) :=
  match plans with
  | [] => None
  | p::ps =>
    match audit_plan d p with
    | AcceptedAnswer => first_issue d ps
    | reason => Some (p,reason)
    end
  end.

Definition examine d := first_issue d (ballots (length us)).

Theorem verified_plans : forall d plans, first_issue d plans = None <->
  forall p, In p plans -> audit_plan d p = AcceptedAnswer.
Proof.
  intros d plans. induction plans as [|p ps IH].
  - split;[intros _ a Bad;contradiction|reflexivity].
  - cbn [first_issue]. destruct (audit_plan d p) eqn:Head.
    { rewrite IH. split;[intros All a [<-|Inside];auto|intros All a Inside;apply All;now right]. }
    all: split;[discriminate|intros All;specialize (All p (or_introl eq_refl));congruence].
Qed.

Theorem first_issue_prefix : forall d plans p reason, first_issue d plans = Some (p,reason) ->
  exists before after, plans = before ++ p::after /\
    (forall q, In q before -> audit_plan d q = AcceptedAnswer) /\
    audit_plan d p = reason /\ reason <> AcceptedAnswer.
Proof.
  intros d plans. induction plans as [|q qs IH];intros p reason Found;[discriminate|].
  cbn [first_issue] in Found. destruct (audit_plan d q) eqn:Head.
  { destruct (IH _ _ Found) as (before & after & -> & Earlier & Hit & Fail).
    exists (q::before),after. split;[reflexivity|]. split;[|now split].
    intros a [<-|Here];auto. }
  all: injection Found as <- <-;exists [],qs;split;[reflexivity|];
    split;[intros a Bad;contradiction|split;[assumption|discriminate]].
Qed.

Theorem examine_issue : forall d p reason, examine d = Some (p,reason) ->
  valid_positions (length us) p /\
    inspect (adaptive_order rv (scripted p) us k d s) = reason /\ reason <> AcceptedAnswer.
Proof.
  intros * Found.
  destruct (first_issue_prefix _ _ _ _ Found) as (before & after & Eq & _ & Hit & Fail).
  assert (Valid : valid_positions (length us) p).
  { apply ballot_membership. rewrite Eq. apply in_or_app. right. now left. }
  rewrite (compiled_replay rv p us Valid). split;[assumption|now split].
Qed.

Theorem examine_iff : forall d, examine d = None <->
  forall pick, inspect (adaptive_order rv pick us k d s) = AcceptedAnswer.
Proof.
  intros. unfold examine. rewrite verified_plans. split.
  - intros All pick. destruct (adaptive_ballot rv pick us d s) as (p & Hit & Eq).
    rewrite Eq. exact (All p Hit).
  - intros All p Inside. apply ballot_membership in Inside.
    specialize (All (scripted p)). rewrite (compiled_replay rv p us Inside) in All. exact All.
Qed.

End Inspection.
