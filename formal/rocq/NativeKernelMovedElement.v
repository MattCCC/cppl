From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelFutureParameter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition source_vec := VVec int32 [forty].
Definition move_start := State [(1,Cell 0 source_vec);(2,Cell 0 forty)] 3.
Definition after_move := [(1,Cell 0 (VVec int32 []));(2,Cell 0 forty)].
Definition element := extend 0 (at_cell 1) (PIdx 0).
Definition borrowed : named_parameter := ("element",(int32,element)).
Definition separate : named_parameter := ("separate",(int32,at_cell 2)).
Definition source := RMove (at_cell 1).
Definition moving := into plain_platform (fun _ => None) (RVec int32) source.

Example before_access : fetch (memory move_start) element = Some forty.
Proof. reflexivity. Qed.

Example moved_access : fetch after_move element = None.
Proof. reflexivity. Qed.

Example move_prediction : after_argument (memory move_start) source = Some after_move.
Proof. reflexivity. Qed.

Example moved_source : forall d,
  moving d move_start = Some (Returned (State after_move 3) source_vec).
Proof. reflexivity. Qed.

Example disjoint_move :
  move_safe move_start source [separate] [] [] [separate] = true.
Proof. reflexivity. Qed.

Example delayed_borrow :
  move_safe move_start source [borrowed] [] [] [borrowed] = false.
Proof. reflexivity. Qed.

Example kept_borrow :
  move_safe move_start source [borrowed;separate] [] [borrowed] [separate] = true.
Proof. reflexivity. Qed.

Definition no_deref (_ : environment) := NativeCxxMachine.ret (RVal VUnit).

Definition initial_binding :=
  ordinary_slot plain_platform (fun _ => None) [borrowed] [] "v" (RVec int32) moving [] no_deref.
Definition delayed_binding :=
  shifted_slot plain_platform (fun _ => None) [borrowed] [] "v" (RVec int32) moving [] no_deref
    [] [borrowed].

Example prior_unused : forall d, initial_binding d move_start =
  Some (Returned (State after_move 4) (RVal VUnit)).
Proof. reflexivity. Qed.

Example delayed_invalid : forall d, delayed_binding d move_start = Some Undefined.
Proof. reflexivity. Qed.

Example deferred_guard_needed : forall d, initial_binding d move_start <> delayed_binding d move_start.
Proof. intros. rewrite prior_unused, delayed_invalid. discriminate. Qed.

Example prior_read_invalid : forall d,
  ordinary_slot plain_platform (fun _ => None) [borrowed] [] "v" (RVec int32) moving []
    (fun _ => chain (load element) (fun x => NativeCxxMachine.ret (RVal x)))
    d move_start = Some Undefined.
Proof. reflexivity. Qed.
