From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent.
From CppL Require Import NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep.
From CppL Require Import NativeKernelWalkMinimum.
Import ListNotations.
Local Open Scope Z_scope.

Definition destination_pc (after : option Z) : Z :=
  match after with Some _ => 104 | None => 212 end.
Definition at_successor (r : bank) after := r 15 = match after with Some a => a | None => 0 end.

Definition reaches m pc (r : bank) zf after limit :=
  exists n t flag, (0<n<=limit)%nat /\
    ticks m n (AtInstruction pc r zf) = Some (AtInstruction (destination_pc after) t flag) /\
    at_successor t after /\ cursor_keeps r t.

Definition escapes m p after limit :=
  forall (r : bank) zf, r 1 = p -> reaches m 192 r zf after limit.
Definition follows m p after limit :=
  forall (r : bank) zf, r 15 = p -> reaches m 163 r zf after limit.

Theorem reaches_more : forall m pc r zf after a b, reaches m pc r zf after a ->
  (a<=b)%nat -> reaches m pc r zf after b.
Proof.
  intros * (n & t & flag & Bound & H) Le. exists n,t,flag. split;[lia|exact H].
Qed.

Theorem reaches_prepend : forall m pc r zf k ip u g after bound,
  walk_steps m k (AtInstruction pc r zf) = Some (AtInstruction ip u g) ->
  cursor_keeps r u -> reaches m ip u g after bound -> reaches m pc r zf after (k+bound).
Proof.
  intros * Step K (n & t & flag & N & Run & Target & Keep).
  exists (k+n)%nat,t,flag. split;[lia|].
  exact (conj (ticks_chain _ _ _ _ _ _ Step Run) (conj Target (cursor_transitive _ _ _ K Keep))).
Qed.

Theorem escape_root : forall m p, node_parent m p = 0 -> escapes m p None 3.
Proof.
  intros * Zero r zf Start. rewrite <- Start in Zero.
  exists 3%nat,(parent_regs m r),true. split;[lia|].
  exact (conj (ticks_extend _ _ _ _ (no_parent m r zf Zero)) (conj Zero (cursor_parent m r))).
Qed.

Theorem escape_left : forall m child parent, node_parent m child = parent -> parent <> 0 ->
  child <> node_right m parent -> escapes m child (Some parent) 7.
Proof.
  intros * P N Left r zf Start. rewrite <- Start in P,Left.
  assert (NZ : node_parent m (r 1) <> 0) by now rewrite P.
  assert (Ne : r 1 <> node_right m (node_parent m (r 1))) by now rewrite P.
  exists 7%nat,(climb_regs m r),false. split;[lia|].
  exact (conj (ticks_extend _ _ _ _ (climb_from_left m r zf NZ Ne)) (conj P (cursor_climb m r))).
Qed.

Theorem escape_right : forall m child parent after limit,
  node_parent m child = parent -> parent <> 0 -> child = node_right m parent ->
  escapes m parent after limit -> escapes m child after (6+limit).
Proof.
  intros * P N Right Exit r zf Start. rewrite <- Start in P,Right.
  assert (NZ : node_parent m (r 1) <> 0) by now rewrite P.
  assert (Eq : r 1 = node_right m (node_parent m (r 1))) by now rewrite P.
  exact (reaches_prepend _ _ _ _ _ _ _ _ _ _ (climb_from_right m r zf NZ Eq)
    (cursor_climb m r) (Exit (climb_regs m r) true P)).
Qed.

Theorem follow_climb : forall m p after limit,
  node_right m p = 0 -> escapes m p after limit -> follows m p after (4+limit).
Proof.
  intros * Zero Exit r zf Start. rewrite <- Start in Zero.
  exact (reaches_prepend _ _ _ _ _ _ _ _ _ _ (no_sibling m r zf Zero)
    (cursor_sibling m r) (Exit (sibling_regs m r) true Start)).
Qed.
