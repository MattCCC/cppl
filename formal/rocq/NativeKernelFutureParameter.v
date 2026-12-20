From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeCxxParser.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The address of a future parameter is not a live input. Delaying
   the binding until after allocation would turn Undefined into success. *)
Definition int32 := RInt (KI 32).
Definition forty := VInt (KI 32) 40.
Definition starting := State [] 1.
Definition forward_ref : named_parameter := ("ref",(int32,at_cell 1)).
Definition read_ref (env : environment) : exec rv :=
  match assoc "ref" env with
  | Some (BRef _ p) => chain (load p) (fun v => NativeCxxMachine.ret (RVal v))
  | _ => undefined
  end.

Section Forward.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).

Definition forward_original :=
  ordinary_slot E layout [forward_ref] [] "value" int32
    (into E layout int32 (RVal forty)) [] read_ref.

Definition forward_unchecked :=
  shifted_slot E layout [forward_ref] [] "value" int32
    (into E layout int32 (RVal forty)) [] read_ref [] [forward_ref].

Example forward_invalid : forall d, forward_original d starting = Some Undefined.
Proof. reflexivity. Qed.

Example forward_new_cell : forall d,
  forward_unchecked d starting = Some (Returned (State [] 2) (RVal forty)).
Proof. reflexivity. Qed.

Example future_guard_needed : forall d, forward_original d starting <> forward_unchecked d starting.
Proof. intros. rewrite forward_invalid, forward_new_cell. discriminate. Qed.

Example forward_rejected :
  transferable starting int32 (RVal forty) [forward_ref] [] = false.
Proof. reflexivity. Qed.

Example expired_again :
  transferable (State [] 2) int32 (RVal forty) [forward_ref] [] = false.
Proof. reflexivity. Qed.

Definition resident := State [(1,Cell 0 forty)] 2.

Example existing_alias :
  transferable resident int32 (RMove (at_cell 1)) [forward_ref] [forward_ref] = true.
Proof. reflexivity. Qed.

Example existing_read : forall d,
  shifted_slot E layout [forward_ref] [forward_ref] "value" int32
    (into E layout int32 (RMove (at_cell 1))) [] read_ref [] [forward_ref;forward_ref] d resident =
  Some (Returned (State [(1,Cell 0 forty)] 3) (RVal forty)).
Proof. reflexivity. Qed.

Example stale_clock :
  transferable (State [(1,Cell 0 forty)] 1) int32 (RVal forty) [forward_ref] [] = false.
Proof. reflexivity. Qed.

Example nonscalar_move :
  safe_argument (State [(1,Cell 0 (VStr "source"))] 2) (RMove (at_cell 1)) = false.
Proof. reflexivity. Qed.
End Forward.
