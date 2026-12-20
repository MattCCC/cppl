From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
From CppL Require Import NativeKernelTaskEvaluation.
From CppL Require Import NativeKernelTaskSlots.
From CppL Require Import NativeKernelTaskSchedule.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelTaskRoutes.
From CppL Require Import NativeKernelTaskDispatch.
From CppL Require Import NativeKernelTaskReplay.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma legal_position : forall i x xs ls a rs, i < length (slots (x::xs)) ->
  focus_task i x xs = (ls,a,rs) -> length ls = i.
Proof.
  intros * Range Pick. rewrite (proj2 (task_split _ _ _ _ _ _ Pick)).
  rewrite slots_size in Range. unfold task_position. apply Nat.min_l. lia.
Qed.

Theorem legal_plan_next : forall x tail i ps ls a rs,
  schedule (slots (x::tail)) (i::ps) ->
  focus_task i x tail = (ls,a,rs) ->
  length ls = i /\ forall r, schedule (slots (after_stage ls a rs r)) ps.
Proof.
  intros * Full Pick. apply schedule_cons in Full as [Range More].
  pose proof (legal_position _ _ _ _ _ _ Range Pick) as Eq.
  split;[assumption|]. intros r. rewrite <- (stage_slots _ _ _ _ _ _ Pick),Eq. exact More.
Qed.

Theorem issued_prefix : forall fuel pick history xs plan d s,
  schedule (slots xs) plan -> runs_plan pick (length history) plan ->
  exists extra, plan = issued pick fuel history xs d s ++ extra.
Proof.
  induction fuel as [|fuel IH];intros pick history [|x tail] plan d s Full Follow;
    try solve [exists plan;reflexivity].
  destruct plan as [|i ps].
  - apply schedule_empty in Full. discriminate.
  - cbn [issued]. rewrite (Follow 0 i eq_refl history s x tail ltac:(lia)).
    destruct (focus_task i x tail) as [[ls a] rs] eqn:Pick.
    destruct (legal_plan_next _ _ _ _ _ _ _ Full Pick) as [Size Next].
    destruct (act (current a) d s) as [[t r|t e| |]|];try solve [exists ps;cbn [app];now rewrite Size].
    destruct (IH pick (r::history) _ ps d t (Next r) (runs_tail _ _ _ _ Follow))
      as (extra & Eq).
    exists extra. cbn [app]. now rewrite Size,Eq.
Qed.

Theorem issued_plan : forall xs plan, In plan (schedules (slots xs)) ->
  forall d s, exists extra, plan = issue_log (replay_tasks plan) xs d s ++ extra.
Proof.
  intros * Member d s. apply (proj1 (schedules_exact _ (slots_positive xs) plan)) in Member.
  exact (issued_prefix (total xs) _ [] xs plan d s Member (replay_positions plan)).
Qed.

Theorem schedule_realized : forall A xs plan k d s t v, In plan (schedules (slots xs)) ->
  staged A (replay_tasks plan) xs k d s = Some (Returned t v) ->
  issue_log (replay_tasks plan) xs d s = plan.
Proof.
  intros * Member Done. destruct (issued_plan _ _ Member d s) as [extra Eq].
  pose proof (staged_action_count _ _ _ _ _ _ _ _ Done) as Steps.
  pose proof (schedule_length _ _ (slots_positive xs)
    (proj1 (schedules_exact _ (slots_positive xs) _) Member)) as Size.
  rewrite Eq,length_app,amount_slots in Size. assert (Empty : extra = []) by
    (apply length_zero_iff_nil;lia). now rewrite Empty,app_nil_r in Eq.
Qed.

Theorem all_routes_success : forall A xs (k : list rv -> exec A) d s t v, Forall (reads_only d s) xs ->
  serial xs k d s = Some (Returned t v) ->
  forall plan, In plan (schedules (slots xs)) ->
    issue_log (replay_tasks plan) xs d s = plan /\
    staged A (replay_tasks plan) xs k d s = Some (Returned t v).
Proof.
  intros * Good Done plan Member.
  assert (Run : staged A (replay_tasks plan) xs k d s = Some (Returned t v))
    by (rewrite (staged_exact _ _ _ _ _ Good);assumption).
  split;[exact (schedule_realized A _ _ _ _ _ _ _ Member Run)|assumption].
Qed.

Theorem successful_routes_exact : forall A xs (k : list rv -> exec A) d s t v,
  Forall (reads_only d s) xs -> serial xs k d s = Some (Returned t v) ->
  forall plan, In plan (schedules (slots xs)) <->
    exists pick, issue_log pick xs d s = plan.
Proof.
  intros * Good Done plan. split.
  - intro Member. exists (replay_tasks plan).
    exact (proj1 (all_routes_success _ _ _ _ _ _ _ Good Done _ Member)).
  - intros [pick <-]. apply (proj2 (schedules_exact _ (slots_positive xs) _)).
    assert (Step : staged A pick xs k d s = Some (Returned t v))
      by (rewrite (staged_exact _ _ _ _ _ Good);assumption).
    exact (issued_success _ _ _ _ _ _ _ _ _ _ Step).
Qed.

Theorem early_route_prefix : forall xs plan d s, In plan (schedules (slots xs)) ->
  issue_log (replay_tasks plan) xs d s <> plan ->
  length (issue_log (replay_tasks plan) xs d s) < total xs.
Proof.
  intros * Member Early. destruct (issued_plan _ _ Member d s) as [extra Eq].
  pose proof (schedule_length _ _ (slots_positive xs)
    (proj1 (schedules_exact _ (slots_positive xs) _) Member)) as Size.
  rewrite Eq,length_app,amount_slots in Size.
  destruct extra;[rewrite app_nil_r in Eq;congruence|cbn [length] in Size;lia].
Qed.
