(* The end of an owner of a tree on the table machine.

   Purpose: the contract NativeUnrTableGoals states of the command `TDelete`
   on the owner of a tree (`delete_goal`), the transliteration of
   NativeKernelOrderedTable.delete_tree_at: the members of a node end last
   first (height, parent, right, left, row), each subtree by the induction,
   then the cell is given back; the storage left is the corpus's `dropped`.

   Premises: those of the goal and no other: the tree lies in storage, its
   cells are distinct, and the end of every key and mapped value frees
   nothing (`inert`).

   Place under M7: row `library-primitives`, OrderedTable; used where a node
   ends (NativeUnrTableRemove) and where a copy that was refused gives its
   nodes back (NativeUnrTableClone). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals.
Import ListNotations.
Local Open Scope list_scope.

Theorem delete_goal_holds : delete_goal.
Proof.
  intros E t. induction t as [|l IHl a kk v hh r IHr]; intros parent k K [C A [B m] op q] R N U In H.
  - apply reach_delete_null. exact H.
  - cbn [nodes_in blocks memory] in N. destruct N as [[g La] [Nl Nr]]. cbn [cells] in U.
    pose proof (NoDup_remove_1 _ _ _ U) as U'. pose proof (NoDup_remove_2 _ _ _ U) as Na. rewrite in_app_iff in Na.
    pose proof (nodup_app_left _ _ U') as Ul. pose proof (nodup_app_right _ _ U') as Ur.
    cbn [rows] in In. apply Forall_app in In. destruct In as [Inl Inr].
    inversion Inr as [|row rest [Ik Iv] Inr']; subst. cbn [fst snd] in Ik, Iv.
    cbn [owner_of]. eapply reach_delete_node; [exact La|].
    cbn [parts map snd rev app delete_all].
    apply reach_delete_int. apply reach_delete_pointer.
    eapply (IHr (Some a)); [exact Nr | exact Ur | exact Inr' |].
    cbn [client autos blocks memory next operation asked].
    eapply (IHl (Some a)); [| exact Ul | exact Inl |].
    { cbn [blocks memory]. eapply nodes_in_frame; [|exact Nl]. intros c I. apply lookup_dropped_other.
      exact (nodup_app_apart _ _ _ U' I). }
    cbn [client autos blocks memory next operation asked].
    apply reach_delete_object. cbn [parts map snd rev app delete_all].
    apply Iv. apply Ik.
    eapply reach_drop; [|exact H].
    unfold NativeUnrTableMachine.dropped. cbn [blocks memory next client autos operation asked].
    erewrite remove_cell_drop; [reflexivity|].
    rewrite lookup_dropped_other by (intros I; apply Na; left; exact I).
    rewrite lookup_dropped_other by (intros I; apply Na; right; exact I). exact La.
Qed.
