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
From CppL Require Import NativeKernelWalkDescent NativeKernelWalkClimb.
From CppL Require Import NativeKernelWalkStop.
Import ListNotations.
Local Open Scope Z_scope.

Definition at_boundary st :=
  match st with AtInstruction pc _ _ => boundary pc | BeforeCall _ _ _ => false end.

Fixpoint seek m (fuel : nat) st : option walk_state :=
  if at_boundary st then Some st else
  match fuel with
  | O => None
  | S k => match walk_tick m st with
           | Some u => seek m k u
           | None => None
           end
  end.

Theorem seek_hit : forall m fuel st, at_boundary st = true -> seek m fuel st = Some st.
Proof. intros m [] st E;cbn [seek];now rewrite E. Qed.

Theorem seek_sound : forall m fuel st last, seek m fuel st = Some last ->
  at_boundary last = true /\ exists n, (n <= fuel)%nat /\ ticks m n st = Some last.
Proof.
  intros m fuel. induction fuel as [|k IH];intros st last H;
    cbn [seek] in H;destruct (at_boundary st) eqn:B.
  - injection H as <-. split;[exact B|]. exists O. split;[lia|reflexivity].
  - discriminate H.
  - injection H as <-. split;[exact B|]. exists O. split;[lia|reflexivity].
  - destruct (walk_tick m st) as [u|] eqn:E;[|discriminate H].
    destruct (IH _ _ H) as [End [n [Bound T]]]. split;[exact End|].
    exists (S n). split;[lia|]. cbn [ticks]. rewrite E. exact T.
Qed.

Theorem seek_complete : forall m n st pc r zf,
  ticks m n st = Some (AtInstruction pc r zf) -> boundary pc = true ->
  forall fuel, (n<=fuel)%nat -> seek m fuel st = Some (AtInstruction pc r zf).
Proof.
  intros m n. induction n as [|n IH];intros st pc r zf Run B fuel Bound.
  - cbn [ticks] in Run. injection Run as ->. apply seek_hit. exact B.
  - destruct fuel as [|fuel];[lia|]. cbn [seek]. destruct (at_boundary st) eqn:Here.
    + destruct st as [ip u g|sym ret t];[|discriminate Here].
      exfalso. exact (boundary_once _ _ _ _ _ _ _ _ Here B Run).
    + cbn [ticks] in Run. destruct (walk_tick m st) as [mid|];[|discriminate Run].
      exact (IH _ _ _ _ Run B fuel ltac:(lia)).
Qed.

Theorem seek_exact : forall m fuel st pc r zf,
  seek m fuel st = Some (AtInstruction pc r zf) <->
  boundary pc = true /\ exists n, (n <= fuel)%nat /\ ticks m n st = Some (AtInstruction pc r zf).
Proof.
  intros. split;[exact (seek_sound _ _ _ _)|].
  intros [B [n [Le Run]]]. exact (seek_complete _ _ _ _ _ _ Run B _ Le).
Qed.

Theorem seek_stable : forall m a b st last, seek m a st = Some last ->
  (a<=b)%nat -> seek m b st = Some last.
Proof.
  intros * E Le. destruct (seek_sound _ _ _ _ E) as [B [n [Bound T]]].
  destruct last;[|discriminate B]. exact (seek_complete _ _ _ _ _ _ T B b ltac:(lia)).
Qed.

Theorem reaches_seek : forall m pc r zf after limit,
  reaches m pc r zf after limit ->
  exists t g, seek m limit (AtInstruction pc r zf) =
    Some (AtInstruction (destination_pc after) t g) /\ at_successor t after /\ cursor_keeps r t.
Proof.
  intros * (n & t & g & [_ Bound] & Run & H).
  exists t,g. exact (conj (seek_complete _ _ _ _ _ _ Run (exit_is_boundary after) _ Bound) H).
Qed.
