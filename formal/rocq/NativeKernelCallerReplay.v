(* The witness language characterizes the full caller history relation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint replay_caller s program :=
  match program with
  | [] => Some s
  | op :: rest =>
      match caller_step s op with
      | None => None
      | Some t => replay_caller t rest
      end
  end.

Definition check_history s program t :=
  match replay_caller s program with
  | None => false
  | Some u => same_caller u t
  end.

Lemma check_history_exact : forall s program t,
  check_history s program t = true <-> replay_caller s program = Some t.
Proof.
  intros. unfold check_history. destruct (replay_caller s program).
  - rewrite same_caller_exact. split; congruence.
  - split; discriminate.
Qed.

Lemma replay_caller_split : forall s prefix suffix t,
  replay_caller s (prefix ++ suffix) = Some t <->
  exists u, replay_caller s prefix = Some u /\ replay_caller u suffix = Some t.
Proof.
  intros s prefix. revert s. induction prefix as [|op rest IH]; intros s suffix t.
  - cbn [app replay_caller]. split;[now exists s|].
    intros (u & Eq & Run). now injection Eq as <-.
  - cbn [app replay_caller]. destruct (caller_step s op) as [u|]; [apply IH|].
    split; [discriminate|]. intros (u & Bad & _). discriminate.
Qed.

Lemma replay_caller_one : forall s op t,
  replay_caller s [op] = Some t <-> caller_step s op = Some t.
Proof. intros. cbn [replay_caller]. destruct (caller_step s op); reflexivity. Qed.

Theorem replay_caller_follow : forall u program v, replay_caller u program = Some v ->
  forall s, history s u -> history s v.
Proof.
  intros u program. revert u. induction program as [|op rest IH]; intros u v Run s Past.
  - injection Run as <-. exact Past.
  - cbn [replay_caller] in Run. destruct (caller_step u op) as [t|] eqn:One; [|discriminate].
    apply (IH _ _ Run). exact (More _ _ _ Past (step_is_edit _ _ _ One)).
Qed.

Theorem replay_caller_exact : forall s t,
  history s t <-> exists program, replay_caller s program = Some t.
Proof.
  intros s t. split.
  - intros Run. induction Run as [s|s u t Past [prefix Read] One].
    + now exists [].
    + apply encode_edit in One as [op Step]. exists (prefix ++ [op]).
      apply replay_caller_split. exists u. split; [exact Read|now apply replay_caller_one].
  - intros [program Read]. exact (replay_caller_follow _ _ _ Read _ (Idle s)).
Qed.

Theorem checked_history_iff : forall s t,
  history s t <-> exists program, check_history s program t = true.
Proof.
  intros. rewrite replay_caller_exact. split; intros [program Run]; exists program;
    now apply check_history_exact.
Qed.

Theorem replay_history_unique : forall s program u v,
  check_history s program u = true -> check_history s program v = true -> u = v.
Proof. intros * A B. apply check_history_exact in A,B. congruence. Qed.

Theorem replay_caller_progress : forall s program t, live s ->
  check_history s program t = true -> advances_store s t.
Proof.
  intros * Live Checked. apply history_progress; [|exact Live].
  apply checked_history_iff. now exists program.
Qed.

Theorem replay_caller_expired : forall s program t p, live s -> expired s p ->
  check_history s program t = true ->
  fetch (memory t) p = None /\ forall b v, assign b (memory t) p v = None.
Proof.
  intros * Live Dead Checked. apply (no_revived_borrow s); [exact Live| |exact Dead].
  apply checked_history_iff. now exists program.
Qed.

Theorem replay_caller_cut : forall s prefix suffix t,
  check_history s (prefix ++ suffix) t = true ->
  exists! u, check_history s prefix u = true /\ check_history u suffix t = true.
Proof.
  intros * Run. apply check_history_exact, replay_caller_split in Run as (u & Before & After).
  exists u. split.
  - now rewrite !check_history_exact.
  - intros v [Other _]. apply check_history_exact in Other. congruence.
Qed.
