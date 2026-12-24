(* rotate_left and rotate_right of ordered_table.hpp on the table machine.

   Purpose: the contracts NativeUnrTableGoals states of the two rotations
   (code_111, code_112), the transliteration of
   NativeKernelOrderedTableRotate.rotate_left_spec and
   NativeKernelOrderedTableRotateRight.rotate_right_spec: the same trees and
   the same pure rotations, stepped on the table machine. Where the heap
   corpus keeps the locals of the function in the heap and so needs `below`,
   here they are automatic objects, and the storage is framed by `touches`
   alone.

   Premises: those of the goals and no other: the owner is a member of an
   object in a cell (`holder`, `apart`), the tree lies in storage with its
   cells apart from that cell, and the heights of the three subtrees are
   below 2^30.

   Place under M7: row `library-primitives`, OrderedTable; called by
   rebalance (NativeUnrTableRebalance). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableHeights.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Storage that differs from an earlier one only in the cells X: a cell
   outside X is as it was, and a tree whose cells are outside X lies there
   still. `nodes X` proves that a tree lies in a storage written with `put`:
   a node written by the function by its cell, a subtree it did not touch by
   the frame X. *)
Ltac touched := let c := fresh "c" in let Hc := fresh "Hc" in
  intros c Hc; cbn [In tops] in Hc; cbn [blocks memory]; repeat (rewrite lookup_put_other by lia); reflexivity.
Ltac nodes X :=
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; nodes X
  | |- exists _, _ => eexists; looks
  | |- nodes_in _ _ Leaf => exact I
  | |- nodes_in _ _ (Branch _ _ _ _ _ _) => cbn [nodes_in]; nodes X
  | |- nodes_in _ _ _ => eapply (nodes_touch _ _ _ _ X); [eassumption | touched | outside_tac]
  end.
Ltac heights := cbn [depth] in *; unfold refreshed; cbn [depth]; lia.
(* refresh(n) of the node n with the row (k, v), the subtrees l and r, the
   parent p and the height hh, where the storage differs from the first one
   in the cells X; the store it leaves is written out. *)
Ltac refreshes k v l r p hh X :=
  lazymatch goal with
  | |- reach ?E _ (TRunning (TCall ?batch ?T 109%positive [HLoc (Slot (at_cell ?a))] _) _ _) _ =>
      eapply reach_called; [apply enters_109
        | eapply (refresh_wide E batch T _ a _ k v l r p hh); cbn [blocks memory];
          [looks | nodes X | nodes X | heights | heights]
        | let ns := fresh "ns" in let h' := fresh "h'" in let r' := fresh "r'" in
          let Kept := fresh "Kept" in let Nx := fresh "Nx" in let Mem := fresh "Mem" in
          intros ns h' r' (-> & -> & Kept & Nx & Mem); settle Kept Nx Mem ]
  end.

(* What is left to show when a rotation is over. *)
Ltac rotated X :=
  returns; split; [reflexivity|]; split; [reflexivity|]; split; [repeat split; cbn [autos next]; lia|];
  split; [reflexivity|]; cbn [blocks memory];
  split; [rewrite !map_fst_put; reflexivity|]; split; [touched|]; split; [looks|];
  cbn [hrotate_left hrotate_right]; nodes X.

(* ------------------------------------------------------------------------ *)
(* rotate_left(root). *)
Theorem rotate_left_goal_holds : rotate_left_goal.
Proof.
  intros E batch T [Cl [Au n] [M0 m] op q] cq gq cc pre post f p A x kx vx hx B y ky vy hy C M t Lq Ap N ND DA DB DC k K.
  subst M t. cbn [blocks memory] in *.
  destruct N as [[gx Lx] [NA [[gy Ly] [NB NC]]]]. nodup_split.
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br].
  - unfold code_111. begin. walk.
    refreshes kx vx A Leaf (Some y) hx [cq; x; y]. walk.
    refreshes ky vy (Branch A x kx vx (refreshed A Leaf) Leaf) C p hy [cq; x; y]. walk.
    rotated [cq; x; y].
  - destruct NB as [[gb Lb] [Nbl Nbr]]. nodup_split.
    assert (Dbx : b <> x) by nd. assert (Dby : b <> y) by nd. assert (Dbq : b <> cq) by nd.
    unfold code_111. begin. walk.
    refreshes kx vx A (Branch bl b kb vb hb br) (Some y) hx [cq; x; y; b]. walk.
    refreshes ky vy (Branch A x kx vx (refreshed A (Branch bl b kb vb hb br)) (Branch bl b kb vb hb br)) C p hy
      [cq; x; y; b].
    walk.
    rotated [cq; x; y; b].
Qed.

(* rotate_right(root). *)
Theorem rotate_right_goal_holds : rotate_right_goal.
Proof.
  intros E batch T [Cl [Au n] [M0 m] op q] cq gq cc pre post f p A x kx vx hx B y ky vy hy C M t Lq Ap N ND DA DB DC k K.
  subst M t. cbn [blocks memory] in *.
  destruct N as [[gy Ly] [[[gx Lx] [NA NB]] NC]]. nodup_split.
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br].
  - unfold code_112. begin. walk.
    refreshes ky vy Leaf C (Some x) hy [cq; y; x]. walk.
    refreshes kx vx A (Branch Leaf y ky vy (refreshed Leaf C) C) p hx [cq; y; x]. walk.
    rotated [cq; y; x].
  - destruct NB as [[gb Lb] [Nbl Nbr]]. nodup_split.
    assert (Dbx : b <> x) by nd. assert (Dby : b <> y) by nd. assert (Dbq : b <> cq) by nd.
    unfold code_112. begin. walk.
    refreshes ky vy (Branch bl b kb vb hb br) C (Some x) hy [cq; y; x; b]. walk.
    refreshes kx vx A (Branch (Branch bl b kb vb hb br) y ky vy (refreshed (Branch bl b kb vb hb br) C) C) p hx
      [cq; y; x; b].
    walk.
    rotated [cq; y; x; b].
Qed.
