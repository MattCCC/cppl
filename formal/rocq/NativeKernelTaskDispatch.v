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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition after_stage ls a rs r :=
  match later a with
  | [] => finish_at ls rs
  | f::fs => replace_at ls (resume f fs r) rs
  end.

Definition after_result A ls a r (k : list rv -> exec A) :=
  match later a with
  | [] => fun vs => k (put_result (length (ls : list task)) r vs)
  | _ => k
  end.

Theorem dispatch : forall A (pick : decide_task) fuel history x tail d s ls a rs,
  focus_task (pick history s x tail) x tail = (ls,a,rs) ->
  forall k, discharge A pick (S fuel) history (x::tail) k d s =
    chain (act (current a))
      (fun r => discharge A pick fuel (r::history) (after_stage ls a rs r)
        (after_result A ls a r k)) d s.
Proof.
  intros * Pick k. cbn [discharge]. rewrite Pick. unfold chain.
  destruct (act (current a) d s) as [[t r|t e| |]|];try reflexivity.
  unfold after_stage,after_result. now destruct (later a).
Qed.

Lemma after_budget : forall ls a rs r,
  total (ls ++ a::rs) = S (total (after_stage ls a rs r)).
Proof.
  intros ls [u [|f fs]] rs r.
  - apply task_finish.
  - apply task_advance.
Qed.

Lemma after_slots : forall ls a rs r,
  advance_slot (length ls) (slots (ls ++ a::rs)) = slots (after_stage ls a rs r).
Proof.
  intros ls [u [|f fs]] rs r.
  - apply finish_slots.
  - apply resume_slots.
Qed.

Theorem stage_budget : forall i x xs ls a rs, focus_task i x xs = (ls,a,rs) ->
  forall r, total (x::xs) = S (total (after_stage ls a rs r)).
Proof. intros * Pick r. rewrite (proj1 (task_split _ _ _ _ _ _ Pick)). apply after_budget. Qed.

Theorem stage_slots : forall i x xs ls a rs, focus_task i x xs = (ls,a,rs) ->
  forall r, advance_slot (length ls) (slots (x::xs)) = slots (after_stage ls a rs r).
Proof. intros * Pick r. rewrite (proj1 (task_split _ _ _ _ _ _ Pick)). apply after_slots. Qed.

(* Include the faulting action. At this stage no assumption of purity,
   termination or persistence is imposed on the task actions. *)
Fixpoint issued (pick : decide_task) (fuel : nat) history xs d s : list nat :=
  match fuel,xs with
  | S more,x::tail =>
    let '(ls,a,rs) := focus_task (pick history s x tail) x tail in
    length ls ::
    match act (current a) d s with
    | Some (Returned t r) => issued pick more (r::history) (after_stage ls a rs r) d t
    | _ => []
    end
  | _,_ => []
  end.

Definition issue_log pick xs d s := issued pick (total xs) [] xs d s.

Theorem issued_bounded : forall pick fuel history xs d s,
  length (issued pick fuel history xs d s) <= fuel.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|x tail] d s;
    try solve [cbn [issued length];lia].
  cbn [issued]. destruct (focus_task (pick history s x tail) x tail) as [[ls a] rs].
  cbn [length]. apply le_n_S. destruct (act (current a) d s) as [[t r|t e| |]|];try apply IH;cbn;lia.
Qed.

Theorem issued_legal : forall pick fuel history xs d s,
  exists ns, consume (slots xs) (issued pick fuel history xs d s) = Some ns.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|x tail] d s;
    try solve [eexists;reflexivity].
  cbn [issued]. destruct (focus_task (pick history s x tail) x tail) as [[ls a] rs] eqn:Pick.
  cbn [consume]. rewrite (proj2 (Nat.ltb_lt _ _) (selected_budget _ _ _ _ _ _ Pick)).
  destruct (act (current a) d s) as [[t r|t e| |]|];try solve [eexists;reflexivity].
  rewrite (stage_slots _ _ _ _ _ _ Pick r). apply IH.
Qed.

Theorem issue_prefix : forall pick xs d s,
  exists extra, In (issue_log pick xs d s ++ extra) (schedules (slots xs)).
Proof.
  intros. destruct (proj1 (schedule_extendable _ _ (slots_positive xs))
    (issued_legal pick (total xs) [] xs d s)) as [extra Run].
  exists extra. apply (proj2 (schedules_exact _ (slots_positive xs) _)). exact Run.
Qed.

Theorem issued_success : forall A pick fuel history xs k d s t v,
  discharge A pick fuel history xs k d s = Some (Returned t v) ->
  schedule (slots xs) (issued pick fuel history xs d s).
Proof.
  intros A pick fuel. induction fuel as [|fuel IH];intros history [|x tail] k d s t v Done;
    try reflexivity;try discriminate.
  cbn [issued]. destruct (focus_task (pick history s x tail) x tail) as [[ls a] rs] eqn:Pick.
  rewrite (dispatch A _ _ _ _ _ _ _ _ _ _ Pick) in Done.
  apply schedule_cons. split;[exact (selected_budget _ _ _ _ _ _ Pick)|].
  unfold chain in Done. destruct (act (current a) d s) as [[w r|w e| |]|];try discriminate.
  rewrite (stage_slots _ _ _ _ _ _ Pick r). exact (IH _ _ _ _ _ _ _ Done).
Qed.

Theorem staged_action_count : forall A pick xs k d s t v,
  staged A pick xs k d s = Some (Returned t v) -> length (issue_log pick xs d s) = total xs.
Proof.
  intros * Done. unfold issue_log.
  rewrite (schedule_length _ _ (slots_positive xs) (issued_success _ _ _ _ _ _ _ _ _ _ Done)).
  apply amount_slots.
Qed.
