(* The exact first unsuccessful edit, with the state immediately before it. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerFault.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint diagnose_caller s program : option (nat * state * caller_fault) :=
  match program with
  | [] => None
  | op :: rest =>
      match caller_step s op with
      | None => option_map (fun reason => (0,s,reason)) (caller_issue s op)
      | Some u =>
          option_map (fun report => let '(i,t,reason) := report in (S i,t,reason))
            (diagnose_caller u rest)
      end
  end.

Definition first_issue s program i t reason :=
  exists prefix op suffix, program = prefix ++ op :: suffix /\
    length prefix = i /\ replay_caller s prefix = Some t /\
    caller_issue t op = Some reason.

Lemma issue_rejects : forall s op reason,
  caller_issue s op = Some reason -> caller_step s op = None.
Proof. intros. apply step_failed_iff. now exists reason. Qed.

Theorem diagnose_clean : forall s program, diagnose_caller s program = None <->
  exists t, replay_caller s program = Some t.
Proof.
  intros s program. revert s. induction program as [|op rest IH]; intro s.
  - split;[now exists s|reflexivity].
  - cbn [diagnose_caller replay_caller]. destruct (caller_step s op) as [u|] eqn:Step.
    + rewrite <- (IH u). destruct (diagnose_caller u rest) as [[[i t] reason]|];
        cbn [option_map]; split; congruence.
    + apply step_failed_iff in Step as [reason Hit]. rewrite Hit.
      split; [discriminate|intros [t Bad];discriminate].
Qed.

Theorem diagnose_sound : forall s program i t reason,
  diagnose_caller s program = Some (i,t,reason) ->
  first_issue s program i t reason.
Proof.
  intros s program. revert s. induction program as [|op rest IH]; intros s i t reason Found.
  - discriminate.
  - cbn [diagnose_caller] in Found. destruct (caller_step s op) as [u|] eqn:Step.
    + destruct (diagnose_caller u rest) as [[[j v] why]|] eqn:More; [|discriminate].
      injection Found as <- <- <-.
      destruct (IH _ _ _ _ More) as (prefix & bad & suffix & -> & <- & Before & At).
      exists (op::prefix),bad,suffix. cbn [app length replay_caller]. rewrite Step. auto.
    + destruct (caller_issue s op) as [why|] eqn:At; [|discriminate].
      injection Found as <- <- <-. exists [],op,rest. auto.
Qed.

Theorem diagnose_prefix : forall prefix s t op reason,
  replay_caller s prefix = Some t -> caller_issue t op = Some reason ->
  forall suffix, diagnose_caller s (prefix ++ op::suffix) = Some (length prefix,t,reason).
Proof.
  induction prefix as [|x xs IH]; intros * Before At suffix.
  - injection Before as <-. cbn [app diagnose_caller]. rewrite (issue_rejects _ _ _ At),At.
    reflexivity.
  - cbn [replay_caller] in Before. cbn [app diagnose_caller].
    destruct (caller_step s x) as [u|] eqn:Step; [|discriminate].
    rewrite (IH _ _ _ _ Before At suffix). reflexivity.
Qed.

Theorem diagnose_exact : forall s program i t reason,
  diagnose_caller s program = Some (i,t,reason) <-> first_issue s program i t reason.
Proof.
  split; [apply diagnose_sound|]. intros (prefix & op & suffix & -> & <- & Before & At).
  exact (diagnose_prefix _ _ _ _ _ Before At _).
Qed.

Theorem diagnose_position : forall s program i t reason,
  diagnose_caller s program = Some (i,t,reason) ->
  i < length program /\ check_history s (firstn i program) t = true /\
  exists op, nth_error program i = Some op /\ caller_issue t op = Some reason.
Proof.
  intros * Report. apply diagnose_exact in Report as (prefix & op & suffix & -> & <- & Run & At).
  rewrite length_app. cbn [length]. split;[lia|].
  rewrite firstn_app,Nat.sub_diag,firstn_all,firstn_O,app_nil_r,check_history_exact.
  split; [exact Run|]. exists op. rewrite nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.

Theorem diagnosed_cutoff : forall s program i t reason,
  diagnose_caller s program = Some (i,t,reason) ->
  forall k, (exists u, replay_caller s (firstn k program) = Some u) <-> k <= i.
Proof.
  intros * Report k.
  apply diagnose_exact in Report as (prefix & op & suffix & -> & <- & Run & At).
  rewrite firstn_app. destruct (le_dec k (length prefix)) as [Le|Gt].
  - replace (k - length prefix) with 0 by lia.
    rewrite firstn_O,app_nil_r. split;[auto|]. intro.
    rewrite <- (firstn_skipn k prefix) in Run.
    apply replay_caller_split in Run as [u [Good _]]. now exists u.
  - rewrite firstn_all2 by lia.
    destruct (k - length prefix) as [|n] eqn:Size; [lia|].
    split; [|lia]. intros [u Hit]. apply replay_caller_split in Hit as (v & Same & Rest).
    rewrite Run in Same. injection Same as <-. cbn [firstn replay_caller] in Rest.
    rewrite (issue_rejects _ _ _ At) in Rest. discriminate.
Qed.
