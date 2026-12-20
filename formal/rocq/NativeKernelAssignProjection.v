(* Separate overlap of paths from expiry of a versioned place.
   Even a disjoint structural write may invalidate a reference. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
Import ListNotations.
Local Open Scope nat_scope.

Definition moves_version b q :=
  match version q with None => false | Some _ => b end.

Definition misses_place b p q :=
  if Nat.eqb (root q) (root p) then
    negb (moves_version b q) && divergent (path p) (path q)
  else true.

Definition refreshed p (b : bool) :=
  Place (root p) (if b then option_map S (version p) else version p) (path p).

Theorem change_parts : forall s b p w t, caller_step s (ChangeObject b p w) = Some t <->
  exists c changed, lookup (root p) (memory s) = Some c /\ current p c = true /\
    path_set (path p) w (contents c) = Some changed /\
    t = State (update (root p) (Cell (if b then S (generation c) else generation c) changed)
      (memory s)) (next s).
Proof.
  intros. unfold caller_step,assign. split.
  - destruct (lookup (root p) (memory s)) as [c|] eqn:At; [|discriminate].
    destruct (current p c) eqn:Cur; [|discriminate].
    destruct (path_set (path p) w (contents c)) as [changed|] eqn:SetAt; [|discriminate].
    intros Eq. injection Eq as <-. now exists c,changed.
  - intros (c & changed & -> & -> & -> & ->). reflexivity.
Qed.

Theorem change_refresh : forall s b p w t, caller_step s (ChangeObject b p w) = Some t ->
  fetch (memory t) (refreshed p b) = Some (path_written (path p) w).
Proof.
  intros * Run. apply change_parts in Run as (c & changed & At & Cur & SetAt & ->).
  unfold fetch,refreshed. cbn [root memory path]. rewrite (update_same _ _ _ _ At).
  unfold current in *. cbn [version generation contents].
  destruct b, (version p) as [g|]; cbn [option_map Nat.eqb] in *;
    try rewrite Cur; exact (path_readback _ _ _ _ SetAt).
Qed.

Theorem change_invalidates_self : forall s p w t g, version p = Some g ->
  caller_step s (ChangeObject true p w) = Some t -> fetch (memory t) p = None.
Proof.
  intros * Stamped Run. apply change_parts in Run as (c & changed & At & Cur & _ & ->).
  unfold fetch. cbn [memory]. rewrite (update_same _ _ _ _ At).
  unfold current in *. rewrite Stamped in *. cbn [generation].
  apply Nat.eqb_eq in Cur. assert (Diff : (g =? S (generation c)) = false) by (apply Nat.eqb_neq;lia).
  now rewrite Diff.
Qed.

Theorem change_readback : forall s b p w t, caller_step s (ChangeObject b p w) = Some t ->
  fetch (memory t) p =
    if moves_version b p then None else Some (path_written (path p) w).
Proof.
  intros s b [a [g|] ps] w t Run; destruct b; try exact (change_refresh _ _ _ _ _ Run).
  exact (change_invalidates_self s (Place a (Some g) ps) w t g eq_refl Run).
Qed.

Theorem change_sibling : forall s b p w t, caller_step s (ChangeObject b p w) = Some t ->
  forall q, root q = root p ->
    moves_version b q = false /\ divergent (path p) (path q) = true ->
    fetch (memory t) q = fetch (memory s) q.
Proof.
  intros * Run q Same [Stamp Apart].
  apply change_parts in Run as (c & changed & At & Cur & SetAt & ->).
  unfold fetch. cbn [memory]. rewrite Same,(update_same _ _ _ _ At),At.
  unfold current. cbn [generation contents]. rewrite (path_write_frame _ _ _ _ SetAt _ Apart).
  unfold moves_version in Stamp. destruct (version q),b; try discriminate; reflexivity.
Qed.

Theorem change_misses : forall s b p w t, caller_step s (ChangeObject b p w) = Some t ->
  forall q, misses_place b p q = true -> fetch (memory t) q = fetch (memory s) q.
Proof.
  intros * Run q Miss. unfold misses_place in Miss.
  destruct (Nat.eqb (root q) (root p)) eqn:Same.
  - apply Nat.eqb_eq in Same. rewrite andb_true_iff,negb_true_iff in Miss.
    exact (change_sibling _ _ _ _ _ Run _ Same Miss).
  - apply Nat.eqb_neq in Same. unfold fetch. now rewrite (change_elsewhere _ _ _ _ _ _ Run Same).
Qed.

Theorem changed_read_cause : forall s b p w t q,
  caller_step s (ChangeObject b p w) = Some t ->
  fetch (memory t) q <> fetch (memory s) q ->
  root q = root p /\ (moves_version b q = true \/ divergent (path p) (path q) = false).
Proof.
  intros * Run Ne. assert (Hit : misses_place b p q = false).
  { rewrite <- not_true_iff_false. intro Miss. exact (Ne (change_misses _ _ _ _ _ Run _ Miss)). }
  unfold misses_place in Hit. destruct (Nat.eqb (root q) (root p)) eqn:Same;[|discriminate].
  apply Nat.eqb_eq in Same. now rewrite andb_false_iff,negb_false_iff in Hit.
Qed.
