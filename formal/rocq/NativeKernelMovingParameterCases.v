From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelMovedElement
  NativeKernelFutureParameter NativeKernelValueCutCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Cases.
Variable N : names.
Definition vec_object := Param (TyName "std::vector" [TyName "int" []]) "vec".
Definition int_ref := Param (TyRef (TyName "int" [])) "item".

Definition attempt_before cut q :=
  attempt_move N (fun _ => None) plain_platform free_scope cut
    [int_ref] [RLoc q] [vec_object] [source] [] no_deref move_start.

Definition shift_move cut q :=
  checked_moves N (fun _ => None) plain_platform free_scope cut original_choices
    [int_ref;vec_object] [RLoc q;source] [] no_deref.

Example scalar_rule_misses :
  try_cut N (fun _ => None) plain_platform free_scope put_first
    [int_ref] [RLoc (at_cell 2)] [vec_object] [source] [] no_deref move_start = None.
Proof. reflexivity. Qed.

Example new_rule_accepts : exists m, attempt_before put_first (at_cell 2) = Some m.
Proof. eexists. reflexivity. Qed.

Example changed_source_kept : forall d,
  shift_move put_first (at_cell 2) d move_start =
    Some (Returned (State after_move 4) (RVal VUnit)).
Proof. reflexivity. Qed.

Example new_rule_rejects : attempt_before put_first element = None.
Proof. reflexivity. Qed.

Example earlier_position_valid : exists m, attempt_before put_last element = Some m.
Proof. eexists. reflexivity. Qed.

Example preserved_after_rejection : forall d,
  shift_move put_first element d move_start =
    Some (Returned (State after_move 4) (RVal VUnit)).
Proof. reflexivity. Qed.

Example invalid_after_move : forall cut d,
  checked_moves N (fun _ => None) plain_platform free_scope cut original_choices
    [vec_object;int_ref] [source;RLoc element] [] no_deref d move_start = Some Undefined.
Proof. intros. rewrite checked_moves_exact. reflexivity. Qed.
End Cases.
