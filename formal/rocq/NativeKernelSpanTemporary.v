From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization NativeKernelSpanConversion NativeKernelSpanCrossing NativeKernelFutureParameter NativeKernelMovedElement NativeCxxParser.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition span_caller := State [(1,Cell 0 forty)] 3.
Definition span_cleared := State [(1,Cell 0 forty)] 5.
Definition backing := Place 3 (Some 0) [].
Definition first_element := extend 0 backing (PIdx 0).
Definition span_value := VSpan backing 0 1.

Definition with_temporary (cut : cut_choice) k :=
  let parts := proj1_sig (cut [forward_ref] span_caller) in
  reordered_span plain_platform (fun _ => None) [forward_ref] [] "view"
    (RVal source_vec) [] k (fst parts) (snd parts).

Definition observe_view (env : environment) : exec rv :=
  match assoc "view" env with
  | Some (BObj RSpan p) => chain (load p) (fun v => NativeCxxMachine.ret (RVal v))
  | _ => undefined
  end.

Definition read_inside (env : environment) : exec rv :=
  chain (observe_view env) (fun r =>
    match r with
    | RVal (VSpan p O _) => chain (load (extend 0 p (PIdx 0))) (fun v => NativeCxxMachine.ret (RVal v))
    | _ => undefined
    end).

Theorem temporary_any : forall cut k d,
  with_temporary cut k d span_caller =
    ordinary_span plain_platform (fun _ => None) [forward_ref] [] "view" (RVal source_vec)
      [] k d span_caller.
Proof.
  intros. unfold with_temporary. apply span_exchange.
  - exact (proj2_sig (cut [forward_ref] span_caller)).
  - apply fits_bound. reflexivity.
  - apply test_plan_exact. reflexivity.
Qed.

Example temporary_view : forall cut d,
  with_temporary cut observe_view d span_caller = Some (Returned span_cleared (RVal span_value)).
Proof. intros. rewrite temporary_any. reflexivity. Qed.

Example temporary_read : forall cut d,
  with_temporary cut read_inside d span_caller = Some (Returned span_cleared (RVal forty)).
Proof. intros. rewrite temporary_any. reflexivity. Qed.

Example temporary_throw : forall cut d,
  with_temporary cut (fun _ => raise AllocationFailure) d span_caller =
    Some (Raised span_cleared AllocationFailure).
Proof. intros. rewrite temporary_any. reflexivity. Qed.

Example expired_element : forall d, load first_element d span_cleared = Some Undefined.
Proof. reflexivity. Qed.

Example expired_parameter : forall d, load (at_cell 4) d span_cleared = Some Undefined.
Proof. reflexivity. Qed.

Example borrow_xvalue : forall d,
  into plain_platform (fun _ => None) RSpan source d move_start =
    Some (Returned move_start (VSpan (Place 1 (Some 0) []) 0 1)).
Proof. reflexivity. Qed.

Example borrow_keeps_element : forall d,
  chain (into plain_platform (fun _ => None) RSpan source)
    (fun _ => load element) d move_start = Some (Returned move_start forty).
Proof. reflexivity. Qed.
