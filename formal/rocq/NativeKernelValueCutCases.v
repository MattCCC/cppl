From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelFutureParameter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition free_scope := Scope [] "" "" [].
Definition first_reference := Param (TyRef (TyName "int" [])) "ref".
Definition last_value := Param (TyName "int" []) "value".
Definition text_param := Param (TyName "std::string" []) "str".
Definition int_signature := [first_reference;last_value].
Definition forward_args := [RLoc (at_cell 1); RVal forty].
Definition original_choices : segment_policy := fun _ _ => left_to_right.

Section Examples.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.

Example selected_index : automatic_index N free_scope int_signature = 1.
Proof. reflexivity. Qed.

Example absent_attempt : forall pick,
  attempt N layout E free_scope pick int_signature forward_args [] read_ref starting = None.
Proof. reflexivity. Qed.

Example absent_fallback : forall d,
  dynamic_params N layout E (automatic_choice N put_first original_choices)
    free_scope int_signature forward_args [] read_ref d starting = Some Undefined.
Proof. intros. rewrite dynamic_exact. reflexivity. Qed.

Example resident_reordering :
  attempt N layout E free_scope put_first int_signature forward_args [] read_ref resident =
    Some (forward_unchecked E layout).
Proof. reflexivity. Qed.

Example resident_result : forall d,
  dynamic_params N layout E (automatic_choice N put_first original_choices)
    free_scope int_signature forward_args [] read_ref d resident =
    Some (Returned (State [(1,Cell 0 forty)] 3) (RVal forty)).
Proof. reflexivity. Qed.

Example too_few : forall pick,
  attempt N layout E free_scope pick int_signature [RLoc (at_cell 1)] [] read_ref resident = None.
Proof. reflexivity. Qed.

Example temporary_first : forall pick,
  attempt N layout E free_scope pick int_signature [RVal forty; RVal forty] [] read_ref resident = None.
Proof. reflexivity. Qed.

Definition objects := [(1,Cell 0 forty);(2,Cell 0 (VStr "0123456789abcdef"))].
Definition copy_args := [RLoc (at_cell 1);RLoc (at_cell 2)].
Definition crossing_copy pick refuse :=
  dynamic_params N layout (example_platform refuse) (automatic_choice N pick original_choices)
    free_scope [first_reference;text_param] copy_args [] read_ref.

Example copy_admitted : forall pick refuse, exists m,
  attempt N layout (example_platform refuse) free_scope pick
    [first_reference;text_param] copy_args [] read_ref (State objects 3) = Some m.
Proof. intros. eexists. reflexivity. Qed.

Example crossing_copy_failure : forall pick d,
  crossing_copy pick true d (State objects 3) = Some (Raised (State objects 4) AllocationFailure).
Proof. intros. unfold crossing_copy. rewrite dynamic_exact. reflexivity. Qed.

Example crossing_copy_success : forall pick d,
  crossing_copy pick false d (State objects 3) = Some (Returned (State objects 5) (RVal forty)).
Proof. intros. unfold crossing_copy. rewrite dynamic_exact. reflexivity. Qed.
End Examples.
