(* Classify a failure without treating refusal of space as a failed
   replay. Only a disagreement with the recorded reply is a fault. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
Import ListNotations.
Local Open Scope nat_scope.

Inductive caller_fault :=
| EmptyScope | WrongLocal (actual : nat)
| AbsentRoot | WrongGeneration (actual : nat) | InvalidSubobject
| WrongReply (actual : option exception_kind).

Definition caller_issue s op :=
  match op with
  | EnterScope _ => None
  | LeaveScope a =>
      match memory s with
      | [] => Some EmptyScope
      | (b,_)::_ => if Nat.eqb a b then None else Some (WrongLocal b)
      end
  | ChangeObject _ p v =>
      match lookup (root p) (memory s) with
      | None => Some AbsentRoot
      | Some c =>
          if current p c then
            match path_set (path p) v (contents c) with
            | None => Some InvalidSubobject
            | Some _ => None
            end
          else Some (WrongGeneration (generation c))
      end
  | RequestSpace E ds reply =>
      let actual := serve E (next s) 0 ds in
      if same_reply actual reply then None else Some (WrongReply actual)
  end.

Theorem caller_issue_exact : forall s op,
  caller_issue s op = None <-> exists t, caller_step s op = Some t.
Proof.
  intros s [v|a|b p v|E ds reply]; unfold caller_issue,caller_step.
  - split;[eauto|reflexivity].
  - unfold release. destruct (memory s) as [|[key c] rest];[|destruct (Nat.eqb a key)];
      split; try discriminate; try reflexivity; try (intros [t Bad]; discriminate); eauto.
  - unfold assign. destruct (lookup (root p) (memory s)) as [c|];
      [destruct (current p c);[destruct (path_set (path p) v (contents c))|]|];
      cbn [option_map]; split; try discriminate; try reflexivity;
      try (intros [t Bad]; discriminate); eauto.
  - destruct (same_reply (serve E (next s) 0 ds) reply); split;
      try discriminate; try reflexivity; try (intros [t Bad]; discriminate); eauto.
Qed.

Theorem step_failed_iff : forall s op, caller_step s op = None <->
  exists reason, caller_issue s op = Some reason.
Proof.
  intros. pose proof (caller_issue_exact s op) as Exact.
  destruct (caller_step s op) as [u|],(caller_issue s op) as [r|].
  - exfalso. assert (Bad : Some r = None) by (apply Exact; now exists u). discriminate.
  - split; [discriminate|intros [i Bad]; discriminate].
  - split; [now exists r|reflexivity].
  - destruct (proj1 Exact eq_refl) as [v Bad]. discriminate.
Qed.

Theorem leave_fault : forall s a reason, caller_issue s (LeaveScope a) = Some reason <->
  (memory s = [] /\ reason = EmptyScope) \/
  (exists b c tail, memory s = (b,c)::tail /\ a <> b /\ reason = WrongLocal b).
Proof.
  intros. unfold caller_issue. destruct (memory s) as [|[b c] tail].
  - split; [intro Eq;left;split;congruence|].
    intros [[_ ->]|(k & v & rest & Bad & _)]; [reflexivity|discriminate].
  - destruct (Nat.eqb a b) eqn:Test.
    + apply Nat.eqb_eq in Test. split; [discriminate|].
      intros [[Bad _]|(k & v & rest & Eq & Ne & _)]; congruence.
    + apply Nat.eqb_neq in Test. split.
      * intro Eq. right. exists b,c,tail. repeat split; congruence.
      * intros [[Bad _]|(k & v & rest & Eq & Ne & ->)]; congruence.
Qed.

Theorem refused_is_consistent : forall s E ds e,
  caller_issue s (RequestSpace E ds (Some e)) = None <->
  serve E (next s) 0 ds = Some e.
Proof.
  intros. rewrite caller_issue_exact. split.
  - intros [t Step]. apply request_exact in Step. exact (proj1 Step).
  - intro Reply. exists (State (memory s) (S (next s))). apply request_exact. now split.
Qed.

Theorem reply_disagreement : forall s E ds reply actual,
  caller_issue s (RequestSpace E ds reply) = Some (WrongReply actual) <->
  serve E (next s) 0 ds = actual /\ actual <> reply.
Proof.
  intros. unfold caller_issue,same_reply.
  destruct (reply_decision (serve E (next s) 0 ds) reply); split; intuition congruence.
Qed.

Theorem absent_root_exact : forall s b p w,
  caller_issue s (ChangeObject b p w) = Some AbsentRoot <->
  lookup (root p) (memory s) = None.
Proof.
  intros. unfold caller_issue. destruct (lookup (root p) (memory s)) as [c|];
    [|split;reflexivity]. destruct (current p c); [destruct (path_set (path p) w (contents c))|];
    split; discriminate.
Qed.

Theorem wrong_generation_exact : forall s b p w g,
  caller_issue s (ChangeObject b p w) = Some (WrongGeneration g) <->
  exists c, lookup (root p) (memory s) = Some c /\ current p c = false /\ generation c = g.
Proof.
  intros. unfold caller_issue. destruct (lookup (root p) (memory s)) as [c|].
  - destruct (current p c) eqn:Now.
    + destruct (path_set (path p) w (contents c)); split; try discriminate;
        intros (x & Eq & Bad & _); congruence.
    + split; [intro Eq;exists c;repeat split;congruence|].
      intros (x & Eq & _ & Gen). congruence.
  - split; [discriminate|]. intros (x & Bad & _). discriminate.
Qed.

Theorem invalid_subobject_exact : forall s b p w,
  caller_issue s (ChangeObject b p w) = Some InvalidSubobject <->
  exists c, lookup (root p) (memory s) = Some c /\ current p c = true /\
    path_set (path p) w (contents c) = None.
Proof.
  intros. unfold caller_issue. destruct (lookup (root p) (memory s)) as [c|].
  - destruct (current p c) eqn:Now.
    + destruct (path_set (path p) w (contents c)) eqn:At.
      * split; [discriminate|]. intros (x & Eq & _ & Bad). congruence.
      * split; [intro;now exists c|reflexivity].
    + split; [discriminate|]. intros (x & Eq & Bad & _). congruence.
  - split; [discriminate|]. intros (x & Bad & _). discriminate.
Qed.
