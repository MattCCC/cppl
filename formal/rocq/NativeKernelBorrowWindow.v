(* The earliest invalidating command determines the lifetime of a
   borrow at every prefix of a successful run. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint first_loss p ops : option nat :=
  match ops with
  | [] => None
  | op :: rest => if invalidates p op then Some 0 else option_map S (first_loss p rest)
  end.

Theorem first_loss_none : forall p ops,
  first_loss p ops = None <-> loses_borrow p ops = false.
Proof.
  intros p ops. unfold loses_borrow. induction ops as [|op rest IH];[split;reflexivity|].
  cbn [first_loss existsb]. destruct (invalidates p op); [split;discriminate|].
  cbn [orb]. rewrite <- IH. destruct (first_loss p rest);cbn [option_map];split;congruence.
Qed.

Theorem first_loss_exact : forall p ops i, first_loss p ops = Some i <->
  exists prefix op suffix, ops = prefix ++ op::suffix /\ length prefix = i /\
    loses_borrow p prefix = false /\ invalidates p op = true.
Proof.
  intros p ops i. split.
  - revert i. induction ops as [|op rest IH];intros i Found; [discriminate|].
    cbn [first_loss] in Found. destruct (invalidates p op) eqn:Now.
    + injection Found as <-. exists [],op,rest. auto.
    + destruct (first_loss p rest) as [j|] eqn:Later; [|discriminate].
      injection Found as <-.
      destruct (IH j eq_refl) as (prefix & x & suffix & -> & <- & Before & At).
      exists (op::prefix),x,suffix. cbn [app length]. split;[reflexivity|].
      split; [reflexivity|]. split; [|exact At].
      unfold loses_borrow. cbn [existsb]. rewrite Now. exact Before.
  - intros (prefix & op & suffix & -> & <- & Before & At).
    induction prefix as [|x rest IH].
    + cbn [app first_loss]. now rewrite At.
    + unfold loses_borrow in Before. cbn [existsb] in Before.
      apply orb_false_iff in Before as [Here Later]. cbn [app first_loss length].
      now rewrite Here,(IH Later).
Qed.

Theorem first_loss_at : forall p ops i, first_loss p ops = Some i ->
  i < length ops /\ exists op, nth_error ops i = Some op /\ invalidates p op = true.
Proof.
  intros * Found. apply first_loss_exact in Found as (prefix & op & suffix & -> & <- & _ & Hit).
  rewrite length_app. cbn [length]. split;[lia|]. exists op.
  rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Theorem first_loss_cut : forall p ops i, first_loss p ops = Some i ->
  forall k, loses_borrow p (firstn k ops) = true <-> i < k.
Proof.
  intros * Found k. apply first_loss_exact in Found as (prefix & op & suffix & -> & <- & Before & At).
  rewrite firstn_app. destruct (le_dec k (length prefix)) as [Le|Gt].
  - replace (k - length prefix) with 0 by lia. rewrite firstn_O,app_nil_r.
    split; [|lia]. intro Lost. pose proof (expiry_persistent _ _ (skipn k prefix) Lost) as Full.
    rewrite firstn_skipn,Before in Full. discriminate.
  - rewrite firstn_all2 by lia. destruct (k - length prefix) as [|n] eqn:Size;[lia|].
    split;[lia|]. intro. unfold loses_borrow in *. rewrite existsb_app,Before.
    cbn [firstn existsb]. now rewrite At.
Qed.

Theorem replay_prefix_state : forall s ops t, replay_caller s ops = Some t ->
  forall k, exists! u, replay_caller s (firstn k ops) = Some u.
Proof.
  intros * Run k. rewrite <- (firstn_skipn k ops) in Run.
  apply replay_caller_split in Run as (u & Before & _).
  exists u. split;[exact Before|]. intros v Other. congruence.
Qed.

Theorem borrow_window : forall s ops t p c i,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true -> first_loss p ops = Some i ->
  forall k, exists u, replay_caller s (firstn k ops) = Some u /\
    (expired u p <-> i < k) /\
    ((exists d, lookup (root p) (memory u) = Some d /\ current p d = true) <-> k <= i).
Proof.
  intros * Live Run At Now Found k.
  destruct (replay_prefix_state _ _ _ Run k) as [u [Before _]]. exists u.
  split; [exact Before|]. split.
  - rewrite (expiry_exact _ _ _ _ _ Live Before At Now). exact (first_loss_cut _ _ _ Found k).
  - rewrite <- (current_after_replay _ _ _ _ _ Live Before At Now),<- not_true_iff_false,
      (first_loss_cut _ _ _ Found k). lia.
Qed.

Theorem borrow_retained : forall s ops t p c,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true -> first_loss p ops = None ->
  forall k u, replay_caller s (firstn k ops) = Some u ->
    exists d, lookup (root p) (memory u) = Some d /\ current p d = true.
Proof.
  intros * Live Run At Now Kept k u Before.
  apply (proj1 (current_after_replay _ _ _ _ _ Live Before At Now)).
  apply first_loss_none in Kept. rewrite <- not_true_iff_false. intro Lost.
  pose proof (expiry_persistent _ _ (skipn k ops) Lost) as Full.
  rewrite firstn_skipn,Kept in Full. discriminate.
Qed.

Theorem stale_write_stops : forall s ops t p c b w suffix,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true -> loses_borrow p ops = true ->
  replay_caller s (ops ++ ChangeObject b p w :: suffix) = None.
Proof.
  intros * Live Run At Now Lost.
  destruct (replay_caller s (ops ++ ChangeObject b p w :: suffix)) as [u|] eqn:All; [|reflexivity].
  apply replay_caller_split in All as (v & Same & Later). rewrite Run in Same.
  injection Same as <-. cbn [replay_caller caller_step] in Later.
  rewrite (proj2 (invalidated_access _ _ _ _ _ Live Run At Now Lost) b w) in Later.
  discriminate.
Qed.
