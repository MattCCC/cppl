From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxMachine NativeCxxHeap NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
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
From CppL Require Import NativeKernelWalkChain.
From CppL Require Import NativeKernelWalkInorder.
From CppL Require Import NativeKernelWalkStop NativeKernelWalkSeek NativeKernelWalkRows.
From CppL Require Import NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkScanExact.
Import ListNotations.
Local Open Scope Z_scope.

(* A deterministic successor ending at the constant block cannot
   visit a physical node twice. No allocation injectivity hypothesis
   is needed for this property of a completed linked layout. *)
Theorem successor_functional : forall m p a b limit,
  follows m p a limit -> follows m p b limit -> a = b.
Proof.
  intros * A B.
  destruct (next_cursor_ready _ _ _ _ A (fun _ => p) eq_refl) as (r & z & E & Hit & _).
  destruct (next_cursor_ready _ _ _ _ B (fun _ => p) eq_refl) as (t & f & F & Got & _).
  rewrite E in F. injection F as Pc Eq Flag. subst t.
  destruct a,b;try discriminate Pc;[|reflexivity].
  unfold at_successor in Hit,Got. now rewrite <- Hit,<- Got.
Qed.

Theorem successive_suffix : forall m limit xs ys p,
  successive m limit (p::xs) None -> successive m limit (p::ys) None -> xs = ys.
Proof.
  intros m limit xs. induction xs as [|x xs IH];intros [|y ys] p [A X] [B Y];
    pose proof (successor_functional _ _ _ _ _ A B) as Eq.
  - reflexivity.
  - discriminate Eq.
  - discriminate Eq.
  - injection Eq as <-. f_equal. exact (IH _ _ X Y).
Qed.

Theorem successive_distinct : forall m limit xs,
  successive m limit xs None -> NoDup xs.
Proof.
  intros m limit xs. induction xs as [|p tail IH];intro H;[constructor|].
  pose proof (proj2 H) as T. constructor;[|exact (IH T)].
  intros Member. apply in_split in Member as (before & after & Eq). subst tail.
  pose proof (proj2 (proj1 (successive_append _ _ _ _ _) T)) as S.
  pose proof (successive_suffix _ _ _ _ _ H S) as Same.
  pose proof (f_equal (@length Z) Same) as L. rewrite app_length in L. cbn [length] in L. lia.
Qed.

Theorem linked_distinct : forall m place t, linked_tree m place 0 t -> NoDup (tree_order place t).
Proof.
  intros * T. exact (successive_distinct _ _ _ (ordered_traversal _ _ _ T)).
Qed.

Theorem linked_cells_distinct : forall m place t, linked_tree m place 0 t -> NoDup (cells t).
Proof. intros * T. exact (NoDup_map_inv _ _ (linked_distinct _ _ _ T)). Qed.

Theorem scan_unique_addresses : forall m place t (r : bank) limit fuel xs, linked_tree m place 0 t ->
  r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  scan_table m limit fuel r = Some xs -> NoDup xs.
Proof.
  intros * T P Bound E. exact (scan_no_duplicates _ _ _ _ _ _ _ T P Bound (linked_distinct _ _ _ T) E).
Qed.
