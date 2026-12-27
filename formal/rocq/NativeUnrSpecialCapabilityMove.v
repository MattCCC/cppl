(* The error of an unexpected can be the new alternative in a
   proposition copy. This exercises the member text, including
   destruction of the moved-from temporary. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames
  NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialMove.
Import ListNotations.
Local Open Scope list_scope.


Local Definition alt := VObj C_Proposition [(F_node,VAlt 0 (VUnexpected VUnit))].
Local Definition fields := acceptance_members alt None false.
Local Definition source := VObj C_Acceptance fields.
Local Definition h := HStore (State [(1,Cell 0 emptied)] 2) (State [(2, Cell 0 source)] 3)
  (State [] 0) 0 0.
Local Definition l := Raw (at_cell 1).
Local Definition m := Auto (at_cell 2).
Local Definition start := TRunning (member_run false 32%positive [HLoc l; HLoc m] TReturn) [] h.
Local Definition finish := TStopped (Returned (HStore
  (State [(1, Cell 1 source)] 2) (State [(2, Cell 0 source)] 5) (State [] 0) 0 0) (HLoc l)).

Lemma unexpected_data : copying source = CopyOk /\ movable source = true /\ alike emptied source.
Proof. vm_compute. repeat split. Qed.

Theorem copy_unexpected : exists es, truns plain_platform kernel_special start es [] finish.
Proof.
  enough (R : exists es ns, truns plain_platform kernel_special start es ns finish /\ ns = [])
    by (destruct R as (es & ns & Run & ->); exists es; exact Run).
  unfold start, member_run. rewrite code_32_eq.
  eexists _, _. split; [do 33 (eapply TNext; [reflexivity|]); apply TRest|reflexivity].
Qed.
