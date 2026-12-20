From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups NativeKernelDividedDispatch NativeKernelDisjointPairs NativeKernelAdjacentReferences NativeKernelPairWidths NativeKernelPairInventory NativeKernelPackedParameters
  NativeKernelFutureParameter NativeKernelValueCutCases NativeKernelSubscriptAllocation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section TwoCopies.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).

Definition two_copies :=
  [first_reference;text_param;
   Param (TyName "std::string" []) "second";Param (TyRef (TyName "int" [])) "other"].

Definition two_sources := [RLoc (at_cell 1);RLoc (at_cell 2);RLoc (at_cell 2);RLoc (at_cell 1)].

Definition refuse_copy n :=
  allocation_policy plain_platform (fun op _ _ => Nat.eqb op n).

Definition two_groups cut E k :=
  divided N layout E (packs N true cut original_choices) free_scope two_copies two_sources [] k.

Example two_positions : pack_widths N free_scope true two_copies = [2;2].
Proof. reflexivity. Qed.

Example first_copy_stops : forall d,
  two_groups put_first (refuse_copy 3) read_ref d (State objects 3) =
    Some (Raised (State objects 4) AllocationFailure).
Proof. reflexivity. Qed.

Example second_copy_unwinds : forall d,
  two_groups put_first (refuse_copy 5) read_ref d (State objects 3) =
    Some (Raised (State objects 6) AllocationFailure).
Proof. reflexivity. Qed.

Example both_copies_read : forall d,
  two_groups put_first plain_platform read_ref d (State objects 3) =
    Some (Returned (State objects 7) (RVal forty)).
Proof. reflexivity. Qed.

Example body_unwinds_both : forall d,
  two_groups put_last plain_platform (fun _ => raise AllocationFailure) d (State objects 3) =
    Some (Raised (State objects 7) AllocationFailure).
Proof. reflexivity. Qed.

Theorem second_stop_any_order : forall d cut,
  two_groups cut (refuse_copy 5) read_ref d (State objects 3) =
    Some (Raised (State objects 6) AllocationFailure).
Proof. intros. unfold two_groups. rewrite divided_exact. reflexivity. Qed.

Theorem copies_agree : forall E k d s cut alternative,
  two_groups cut E k d s = two_groups alternative E k d s.
Proof. intros. unfold two_groups. now rewrite !divided_exact. Qed.

Example short_group : forall d,
  divided N layout plain_platform (packs N true put_first original_choices)
    free_scope two_copies copy_args [] read_ref d (State objects 3) = Some Undefined.
Proof. reflexivity. Qed.
End TwoCopies.
