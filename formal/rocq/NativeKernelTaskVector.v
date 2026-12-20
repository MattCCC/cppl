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
From CppL Require Import NativeKernelTaskRealization.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Predict the completed parameter vector at one depth and state.
   The prediction is used only when every reachable action is an
   inspection. A missing vector then identifies an invalid action. *)
Definition inspect_task d s a :=
  match act (packed a) d s with
  | Some (Returned _ v) => Some v
  | _ => None
  end.

Fixpoint task_vector d s xs : option (list rv) :=
  match xs with
  | [] => Some []
  | a::rest =>
    match inspect_task d s a, task_vector d s rest with
    | Some v, Some vs => Some (v::vs)
    | _,_ => None
    end
  end.

Lemma inspect_task_ok : forall d s a, reads_only d s a -> forall v,
  inspect_task d s a = Some v <-> act (packed a) d s = Some (Returned s v).
Proof.
  intros * Good v. unfold inspect_task. destruct (stage_pack _ _ _ Good) as [[r Eq]|Bad];
    [rewrite Eq|rewrite Bad];split;congruence.
Qed.

Lemma inspect_task_bad : forall d s a, reads_only d s a ->
  inspect_task d s a = None <-> act (packed a) d s = Some Undefined.
Proof.
  intros * Good. unfold inspect_task. destruct (stage_pack _ _ _ Good) as [[r Eq]|Bad];
    [rewrite Eq|rewrite Bad];split;congruence.
Qed.

Theorem task_vector_spec : forall d s xs vs,
  task_vector d s xs = Some vs <->
  Forall2 (fun a v => inspect_task d s a = Some v) xs vs.
Proof.
  intros d s xs. induction xs as [|a xs IH];intros vs.
  - split;[intro Eq;injection Eq as <-;constructor|intro Both;inversion Both;reflexivity].
  - cbn [task_vector]. split.
    + destruct (inspect_task d s a) as [v|] eqn:Here;[|discriminate].
      destruct (task_vector d s xs) as [rs|] eqn:Rest;[|discriminate].
      intro Eq. injection Eq as <-. constructor;[assumption|apply IH;reflexivity].
    + intros Both. inversion Both as [|? v ? rs First Tail];subst.
      apply IH in Tail. now rewrite First,Tail.
Qed.

Theorem task_vector_length : forall d s xs vs,
  task_vector d s xs = Some vs -> length xs = length vs.
Proof.
  intros * Done. apply task_vector_spec in Done. induction Done;cbn;congruence.
Qed.

Theorem task_vector_failure : forall d s xs, task_vector d s xs = None <->
  exists a, In a xs /\ inspect_task d s a = None.
Proof.
  intros d s xs. induction xs as [|a xs IH].
  - split;[discriminate|intros (u & Bad & _);contradiction].
  - cbn [task_vector]. destruct (inspect_task d s a) as [v|] eqn:Here.
    + split.
      * destruct (task_vector d s xs) eqn:Rest;[discriminate|]. intros _.
        destruct (proj1 IH eq_refl) as (u & Inside & Bad). exists u. split;[now right|assumption].
      * intros (u & [<-|Inside] & Bad);[congruence|].
        assert (Rest : task_vector d s xs = None) by (apply IH;now exists u). now rewrite Rest.
    + split;[intros _;exists a;split;[now left|assumption]|reflexivity].
Qed.

Theorem vector_invalid : forall d s xs, Forall (reads_only d s) xs ->
  (task_vector d s xs = None <-> exists a, In a xs /\ act (packed a) d s = Some Undefined).
Proof.
  intros * Good. rewrite task_vector_failure. rewrite Forall_forall in Good.
  split;intros (a & Member & Bad);exists a;split;try assumption;
    [now apply (proj1 (inspect_task_bad _ _ _ (Good _ Member)))|
     now apply (proj2 (inspect_task_bad _ _ _ (Good _ Member)))].
Qed.

Theorem vector_serial : forall A d s xs, Forall (reads_only d s) xs ->
  forall k : list rv -> exec A, serial xs k d s =
    match task_vector d s xs with Some vs => k vs d s | None => Some Undefined end.
Proof.
  intros * Good. induction Good as [|a xs First Rest IH];intros k;[reflexivity|].
  change (chain (act (packed a)) (fun v => serial xs (fun vs => k (v::vs))) d s =
    match task_vector d s (a::xs) with Some vs => k vs d s | None => Some Undefined end).
  cbn [task_vector]. unfold inspect_task at 1. unfold chain.
  destruct (stage_pack _ _ _ First) as [[v Step]|Bad];[rewrite Step|now rewrite Bad].
  rewrite IH. now destruct (task_vector d s xs).
Qed.

Theorem vector_staged : forall A d s xs, Forall (reads_only d s) xs ->
  forall pick (k : list rv -> exec A), staged A pick xs k d s =
    match task_vector d s xs with Some vs => k vs d s | None => Some Undefined end.
Proof.
  intros * Good pick k. rewrite (staged_exact _ _ _ _ _ Good). now apply vector_serial.
Qed.

Theorem staging_invalid : forall d s xs, Forall (reads_only d s) xs ->
  (task_vector d s xs = None <->
    forall A pick k, staged A pick xs k d s = Some Undefined).
Proof.
  intros * Good. split.
  - intros Missing A pick k. now rewrite (vector_staged _ _ _ _ Good),Missing.
  - intros All. specialize (All (list rv) (replay_tasks []) (@ret (list rv))).
    rewrite (vector_staged _ _ _ _ Good) in All.
    destruct (task_vector d s xs);[discriminate|reflexivity].
Qed.

Theorem vector_realization : forall d s xs vs, Forall (reads_only d s) xs ->
  task_vector d s xs = Some vs -> forall plan,
  In plan (schedules (slots xs)) <-> exists pick, issue_log pick xs d s = plan.
Proof.
  intros * Good Present. apply (successful_routes_exact (list rv) xs (@ret (list rv)) d s s vs Good).
  rewrite (vector_serial _ _ _ _ Good),Present. reflexivity.
Qed.
