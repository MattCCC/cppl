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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition replay_tasks (plan : list nat) : decide_task :=
  fun history _ _ _ => nth (length history) plan 0.

Definition runs_plan (pick : decide_task) (offset : nat) (plan : list nat) :=
  forall j i, nth_error plan j = Some i ->
    forall history s x xs, length history = offset + j -> pick history s x xs = i.

Lemma replay_positions : forall plan, runs_plan (replay_tasks plan) 0 plan.
Proof.
  intros plan j i Hit history s x xs Size.
  unfold replay_tasks. rewrite Size. apply nth_error_nth. exact Hit.
Qed.

Lemma runs_tail : forall pick n i ps, runs_plan pick n (i::ps) -> runs_plan pick (S n) ps.
Proof.
  intros * Run j index Hit history s x xs Size.
  exact (Run (S j) _ Hit history s x xs ltac:(lia)).
Qed.

Lemma runs_prefix : forall pick n plan extra,
  runs_plan pick n (plan ++ extra) -> runs_plan pick n plan.
Proof.
  intros * Run j index Hit. apply (Run j index).
  rewrite nth_error_app1;[assumption|apply nth_error_Some;congruence].
Qed.

Theorem replay_issued : forall pick other fuel history xs d s,
  runs_plan other (length history) (issued pick fuel history xs d s) ->
  issued pick fuel history xs d s = issued other fuel history xs d s /\
  forall A k, discharge A pick fuel history xs k d s = discharge A other fuel history xs k d s.
Proof.
  intros pick other fuel. induction fuel as [|fuel IH];intros history [|x tail] d s Follow;
    try solve [split;reflexivity].
  cbn [issued] in *. destruct (focus_task (pick history s x tail) x tail) as [[ls a] rs] eqn:Pick.
  assert (Pick' : focus_task (other history s x tail) x tail = (ls,a,rs)).
  { rewrite (Follow 0 (length ls) eq_refl history s x tail ltac:(lia)).
    apply task_select. exact (proj1 (task_split _ _ _ _ _ _ Pick)). }
  rewrite Pick'.
  assert (Both : forall A k, discharge A pick (S fuel) history (x::tail) k d s =
    discharge A other (S fuel) history (x::tail) k d s).
  { intros A k. rewrite (dispatch _ _ _ _ _ _ _ _ _ _ _ Pick),
      (dispatch _ _ _ _ _ _ _ _ _ _ _ Pick').
    unfold chain. destruct (act (current a) d s) as [[t r|t e| |]|];try reflexivity.
    exact (proj2 (IH (r::history) (after_stage ls a rs r) d t (runs_tail _ _ _ _ Follow))
      A (after_result A ls a r k)). }
  split;[|assumption].
  destruct (act (current a) d s) as [[t r|t e| |]|];try reflexivity.
  f_equal. exact (proj1 (IH _ _ _ _ (runs_tail _ _ _ _ Follow))).
Qed.

Theorem any_completion : forall pick xs d s suffix,
  let other := replay_tasks (issue_log pick xs d s ++ suffix) in
  issue_log pick xs d s = issue_log other xs d s /\
  forall A k, staged A pick xs k d s = staged A other xs k d s.
Proof.
  intros pick xs d s suffix other.
  exact (replay_issued pick other (total xs) [] xs d s
    (runs_prefix _ 0 _ suffix (replay_positions _))).
Qed.

Theorem scheduled_replay : forall pick xs d s, exists plan,
  In plan (schedules (slots xs)) /\
  issue_log pick xs d s = issue_log (replay_tasks plan) xs d s /\
  forall A k, staged A pick xs k d s = staged A (replay_tasks plan) xs k d s.
Proof.
  intros. destruct (issue_prefix pick xs d s) as [suffix Inside].
  exists (issue_log pick xs d s ++ suffix). split;[assumption|apply any_completion].
Qed.

Theorem staged_observation : forall A xs k d s answer,
  (exists pick, staged A pick xs k d s = answer) <->
  exists plan, In plan (schedules (slots xs)) /\ staged A (replay_tasks plan) xs k d s = answer.
Proof.
  intros. split.
  - intros [pick <-]. destruct (scheduled_replay pick xs d s) as (p & Member & _ & Run).
    exists p. split;[assumption|symmetry;apply Run].
  - intros (p & _ & Done). now exists (replay_tasks p).
Qed.

Theorem staged_property : forall A xs k d s (P : option (outcome state A) -> Prop),
  (forall pick, P (staged A pick xs k d s)) <->
  forall plan, In plan (schedules (slots xs)) -> P (staged A (replay_tasks plan) xs k d s).
Proof.
  intros. split;[intros All p _;apply All|].
  intros All pick. destruct (scheduled_replay pick xs d s) as (p & Member & _ & Run).
  rewrite Run. now apply All.
Qed.

Theorem attempt_schedule : forall xs d s,
  (forall pick, issue_log pick xs d s <> []) <-> xs <> [].
Proof.
  intros xs d s. destruct xs as [|x xs].
  - split;[intros All _;exact (All (replay_tasks []) eq_refl)|contradiction].
  - split;[discriminate|]. intros _ pick. unfold issue_log.
    destruct (total (x::xs)) as [|fuel] eqn:Size.
    + apply task_complete in Size. discriminate.
    + cbn [issued]. destruct (focus_task (pick [] s x xs) x xs) as [[ls u] rs]. discriminate.
Qed.
