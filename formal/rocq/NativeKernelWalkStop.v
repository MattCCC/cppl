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
Import ListNotations.
Local Open Scope Z_scope.

Definition boundary pc := (pc =? 104) || (pc =? 212).

Theorem boundary_pc : forall pc, boundary pc = true <-> pc = 104 \/ pc = 212.
Proof. unfold boundary. intros. now rewrite orb_true_iff,!Z.eqb_eq. Qed.

Theorem exit_is_boundary : forall after, boundary (destination_pc after) = true.
Proof. intros [];reflexivity. Qed.

Theorem constant_stops : forall m r zf, walk_tick m (AtInstruction 212 r zf) = None.
Proof. reflexivity. Qed.

Theorem insert_ticks : forall m r zf,
  ticks m 4 (AtInstruction 104 r zf) = Some (BeforeCall InsertSymbol 117 (insert_regs r)).
Proof. intros. exact (ticks_extend _ _ _ _ (insert_entry m r zf)). Qed.

Theorem boundary_once : forall m pc r zf ip u g n, boundary pc = true -> boundary ip = true ->
  ticks m (S n) (AtInstruction pc r zf) <> Some (AtInstruction ip u g).
Proof.
  intros * P Q E. apply boundary_pc in P as [->| ->].
  - destruct n as [|[|[|[|n]]]].
    + change (Some (AtInstruction 107 (put r 7 (r 12)) zf) = Some (AtInstruction ip u g)) in E.
      injection E as <- _ _. discriminate Q.
    + change (Some (AtInstruction 109 (put (put r 7 (r 12)) 6 0) true) = Some (AtInstruction ip u g)) in E.
      injection E as <- _ _. discriminate Q.
    + change (Some (AtInstruction 112 (insert_regs r) true) = Some (AtInstruction ip u g)) in E.
      injection E as <- _ _. discriminate Q.
    + rewrite insert_ticks in E. discriminate E.
    + change (S (S (S (S (S n))))) with (4+S n)%nat in E.
      rewrite (tick_stops _ _ _ _ _ _ n (insert_ticks m r zf)) in E. discriminate E.
  - cbn [ticks] in E. rewrite constant_stops in E. discriminate E.
Qed.

Theorem boundary_earliest : forall m st pc r zf ip u g n k,
  ticks m n st = Some (AtInstruction pc r zf) -> boundary pc = true ->
  ticks m k st = Some (AtInstruction ip u g) -> boundary ip = true -> (k<=n)%nat.
Proof.
  intros * A P B Q. destruct (Nat.le_gt_cases k n) as [Le|Gt];[exact Le|].
  replace k with (n+S (k-n-1))%nat in B by lia. rewrite ticks_add,A in B.
  exfalso. exact (boundary_once _ _ _ _ _ _ _ _ P Q B).
Qed.

Theorem boundary_unique : forall m st pc r zf ip u g n k,
  ticks m n st = Some (AtInstruction pc r zf) -> boundary pc = true ->
  ticks m k st = Some (AtInstruction ip u g) -> boundary ip = true ->
  n=k /\ pc=ip /\ r=u /\ zf=g.
Proof.
  intros * A P B Q.
  assert (Len : n=k) by (apply Nat.le_antisymm;
      [exact (boundary_earliest _ _ _ _ _ _ _ _ _ _ B Q A P)|
       exact (boundary_earliest _ _ _ _ _ _ _ _ _ _ A P B Q)]).
  subst k. rewrite A in B. injection B as -> -> ->. auto.
Qed.
