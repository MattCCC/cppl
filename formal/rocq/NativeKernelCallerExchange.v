(* Two writes commute when their paths are disjoint and neither
   invalidates the version expected by the other. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelBorrowFrame NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
Import ListNotations.
Local Open Scope nat_scope.

Definition modified_cell c (b : bool) w :=
  Cell (if b then S (generation c) else generation c) w.

Definition overwrite_state s a c :=
  State (update a c (memory s)) (next s).

Lemma modified_current : forall q c b w, moves_version b q = false ->
  current q (modified_cell c b w) = current q c.
Proof.
  intros * Safe. unfold moves_version in Safe. unfold current,modified_cell.
  destruct (version q),b;try discriminate;reflexivity.
Qed.

Lemma overwrite_exchange : forall s a c d x b y,
  overwrite_state (overwrite_state s a (modified_cell c d x)) a
    (modified_cell (modified_cell c d x) b y) =
  overwrite_state s a (modified_cell (modified_cell c b x) d y).
Proof.
  intros. unfold overwrite_state. cbn [memory next]. rewrite update_update.
  now destruct b,d.
Qed.

Theorem exchange_different_roots : forall s b p u t d q v last,
  root q <> root p ->
  caller_step s (ChangeObject b p u) = Some t ->
  caller_step t (ChangeObject d q v) = Some last ->
  exists other, caller_step s (ChangeObject d q v) = Some other /\
    caller_step other (ChangeObject b p u) = Some last.
Proof.
  intros * Ne First Second.
  apply change_parts in Second as (y & right & GetY & CurY & SetY & End).
  rewrite (change_elsewhere _ _ _ _ _ _ First Ne) in GetY.
  apply change_parts in First as (x & left & GetX & CurX & SetX & ->).
  exists (overwrite_state s (root q) (modified_cell y d right)). split.
  - apply change_parts. exists y,right. repeat split;assumption.
  - apply change_parts. exists x,left. unfold overwrite_state,modified_cell.
    cbn [memory next]. rewrite (update_other _ _ _ _ _ GetY) by congruence.
    split;[exact GetX|]. split;[exact CurX|]. split;[exact SetX|].
    rewrite End. cbn [memory next]. now rewrite (update_commutes (root q) (root p) _ _ _ Ne).
Qed.

Theorem exchange_same_root : forall s b p u t d q v last,
  root q = root p -> divergent (path p) (path q) = true ->
  moves_version b q = false -> moves_version d p = false ->
  caller_step s (ChangeObject b p u) = Some t ->
  caller_step t (ChangeObject d q v) = Some last ->
  exists other, caller_step s (ChangeObject d q v) = Some other /\
    caller_step other (ChangeObject b p u) = Some last.
Proof.
  intros * Same Apart B D First Second.
  apply change_parts in First as (x & left & Get & Cur & SetL & ->).
  apply change_parts in Second as (y & joined & Read & Now & SetR & End).
  rewrite Same in Read,End. cbn [memory next] in Read,End.
  rewrite (update_same _ _ _ _ Get) in Read. injection Read as <-.
  change (current q (modified_cell x b left) = true) in Now.
  rewrite (modified_current q x b left B) in Now.
  cbn [contents] in SetR.
  destruct (path_exchange _ _ _ _ _ _ _ Apart SetL SetR) as (right & FirstR & LastL).
  exists (overwrite_state s (root q) (modified_cell x d right)). split.
  - apply change_parts. exists x,right. rewrite Same. repeat split;assumption.
  - apply change_parts. exists (modified_cell x d right),joined.
    rewrite (modified_current _ _ _ _ D). unfold overwrite_state. cbn [memory next].
    rewrite Same,(update_same _ _ _ _ Get).
    split;[reflexivity|]. split;[exact Cur|]. split;[exact LastL|].
    rewrite End,!update_update. now destruct b,d.
Qed.

Definition independent_edits a b :=
  match a,b with
  | ChangeObject structural p _,ChangeObject other q _ =>
      misses_place structural p q && misses_place other q p
  | _,_ => false
  end.

Theorem independent_symmetry : forall a b, independent_edits a b = independent_edits b a.
Proof. intros [] [];try reflexivity;apply andb_comm. Qed.

Theorem exchange_edits : forall s a t b last,
  independent_edits a b = true ->
  caller_step s a = Some t -> caller_step t b = Some last ->
  exists other, caller_step s b = Some other /\ caller_step other a = Some last.
Proof.
  intros s [x|k|b p u|E ds reply] t [y|j|d q v|F es other] last Apart First Second;try discriminate.
  unfold independent_edits,misses_place in Apart.
  destruct (Nat.eqb (root q) (root p)) eqn:Test.
  - rewrite Nat.eqb_sym,Test in Apart. apply Nat.eqb_eq in Test.
    rewrite !andb_true_iff,!negb_true_iff in Apart.
    destruct Apart as [[B Diff] [D _]].
    exact (exchange_same_root _ _ _ _ _ _ _ _ _ Test Diff B D First Second).
  - apply Nat.eqb_neq in Test.
    exact (exchange_different_roots _ _ _ _ _ _ _ _ _ Test First Second).
Qed.
