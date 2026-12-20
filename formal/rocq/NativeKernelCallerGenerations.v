(* The generation of a surviving cell is determined by the number of
   structural writes to that root, independently of other scopes. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect.
Import ListNotations.
Local Open Scope nat_scope.

Definition rewrites_root a op :=
  match op with
  | ChangeObject b p _ => b && Nat.eqb a (root p)
  | _ => false
  end.

Definition revisions a ops := length (filter (rewrites_root a) ops).

Lemma caller_step_live : forall s op t, live s -> caller_step s op = Some t -> live t.
Proof.
  intros * Live Run. exact (proj1 (proj2 (edit_progress _ _ (step_is_edit _ _ _ Run) Live))).
Qed.

Lemma release_elsewhere : forall s t key a,
  release key s = Some t -> a <> key -> lookup a (memory t) = lookup a (memory s).
Proof.
  intros [M n] t key a. unfold release. cbn [memory next].
  destruct M as [|[b c] rest];[discriminate|].
  destruct (Nat.eqb key b) eqn:Test; [|discriminate]. apply Nat.eqb_eq in Test. subst b.
  intros Eq Ne. injection Eq as <-. cbn [lookup memory].
  apply Nat.eqb_neq in Ne. now rewrite Ne.
Qed.

Lemma change_elsewhere : forall s t b p v a, caller_step s (ChangeObject b p v) = Some t ->
  a <> root p -> lookup a (memory t) = lookup a (memory s).
Proof.
  intros * Step Ne. unfold caller_step,assign in Step.
  destruct (lookup (root p) (memory s)) as [c|] eqn:At; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_set (path p) v (contents c)); [|discriminate].
  injection Step as <-. cbn [memory]. exact (update_other _ _ _ _ _ At Ne).
Qed.

Theorem root_after_step : forall s op t a c,
  live s -> caller_step s op = Some t -> lookup a (memory s) = Some c ->
  op <> LeaveScope a ->
  exists d, lookup a (memory t) = Some d /\
    generation d = generation c + (if rewrites_root a op then 1 else 0).
Proof.
  intros s [v|key|b p v|E ds reply] t a c Live Run At NotDropped.
  - injection Run as <-. exists c. cbn [memory lookup rewrites_root].
    assert (Ne : a <> next s) by (pose proof (stacked_below _ _ Live _ _ At);lia).
    apply Nat.eqb_neq in Ne. rewrite Ne. split;[exact At|lia].
  - exists c. rewrite (release_elsewhere s t key a Run) by congruence.
    cbn [rewrites_root]. split;[exact At|lia].
  - cbn [rewrites_root]. destruct (Nat.eqb a (root p)) eqn:Same.
    + apply Nat.eqb_eq in Same. subst a.
      apply (change_exact _ _ _ _ _ 0) in Run.
      destruct (write_progress _ _ _ _ _ _ Live Run) as (_ & x & y & Old & New & Gen).
      rewrite At in Old. injection Old as <-. exists y. split; [exact New|].
      destruct b; cbn [andb] in *; lia.
    + apply Nat.eqb_neq in Same. exists c. rewrite (change_elsewhere _ _ _ _ _ _ Run Same).
      split; [exact At|]. destruct b;cbn [andb];lia.
  - apply request_exact in Run as [_ ->]. exists c. cbn [memory rewrites_root]. split;[exact At|lia].
Qed.

Theorem root_survives : forall s ops t a c,
  live s -> replay_caller s ops = Some t -> lookup a (memory s) = Some c ->
  ~ In (LeaveScope a) ops ->
  exists d, lookup a (memory t) = Some d /\ generation d = generation c + revisions a ops.
Proof.
  intros s ops. revert s. induction ops as [|op rest IH]; intros s t a c Live Run At NoEnd.
  - injection Run as <-. exists c. split; [exact At|]. unfold revisions. cbn. lia.
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step; [|discriminate].
    assert (NotNow : op <> LeaveScope a) by (intro Eq;apply NoEnd;now left).
    assert (NotLater : ~ In (LeaveScope a) rest) by (intro InRest;apply NoEnd;now right).
    destruct (root_after_step _ _ _ _ _ Live Step At NotNow) as (d & Next & Gen).
    destruct (IH u t a d (caller_step_live _ _ _ Live Step) Run Next NotLater)
      as (e & End & Total).
    exists e. split; [exact End|]. unfold revisions in *. cbn [filter].
    destruct (rewrites_root a op); cbn [length];lia.
Qed.

Theorem root_gone : forall s ops t a, live s ->
  replay_caller s ops = Some t -> In (LeaveScope a) ops -> lookup a (memory t) = None.
Proof.
  intros * Live Run End. apply in_split in End as (prefix & suffix & ->).
  exact (released_root_absent _ _ _ _ _ Live Run).
Qed.

Theorem root_gone_exact : forall s ops t a c,
  live s -> replay_caller s ops = Some t -> lookup a (memory s) = Some c ->
  (lookup a (memory t) = None <-> In (LeaveScope a) ops).
Proof.
  intros * Live Run At. split; [|apply (root_gone _ _ _ _ Live Run)].
  intros Gone. induction ops as [|op rest IH] in s,c,Live,Run,At |- *.
  - injection Run as <-. congruence.
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step; [|discriminate].
    assert (Case : op = LeaveScope a \/ op <> LeaveScope a).
    { destruct op as [v|key|b p v|E ds reply]; try (right;discriminate).
      destruct (Nat.eq_dec key a); [left|right];congruence. }
    destruct Case as [Now|NotNow];[now left|right].
    destruct (root_after_step _ _ _ _ _ Live Step At NotNow) as (d & Next & _).
    exact (IH u d (caller_step_live _ _ _ Live Step) Run Next).
Qed.

Theorem root_generation_exact : forall s ops t a c d,
  live s -> replay_caller s ops = Some t ->
  lookup a (memory s) = Some c -> lookup a (memory t) = Some d ->
  generation d = generation c + revisions a ops.
Proof.
  intros * Live Run At End. assert (Open : ~ In (LeaveScope a) ops).
  { intro Hit. pose proof (root_gone _ _ _ _ Live Run Hit). congruence. }
  destruct (root_survives _ _ _ _ _ Live Run At Open) as (e & Result & Gen).
  rewrite End in Result. now injection Result as <-.
Qed.
