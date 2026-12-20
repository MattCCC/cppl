From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Conversion.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma still_list_copy : forall o,
  still_memory (chain (of_option o) (copy E)).
Proof. intros. apply still_chain; [apply still_optional|apply still_copy]. Qed.

Local Ltac initialized_case :=
  lazymatch goal with
  | |- still_memory (of_option _) => apply still_optional
  | |- still_memory (chain (of_option _) _) => apply still_list_copy
  | |- still_memory (chain (load _) _) =>
      apply still_chain; [apply still_load|intros w; destruct w;
        first [apply still_undefined | apply still_copy |
          apply still_chain; [apply still_acquire|intros; apply still_ret]]]
  end.

(* Both range constructors, braced vectors, and coercion including
   its rejection branch are checked without a type-validity premise. *)
Theorem still_initialize : forall ty v, still_memory (initialize E layout ty v).
Proof.
  intros ty v. unfold initialize. destruct ty; try initialized_case.
  all: destruct v; try initialized_case.
  all: match goal with |- context [VInit ?xs] => destruct xs as [|a xs] end;
    try initialized_case.
  all: destruct a; try initialized_case.
  all: match goal with |- context [VIter _ ?n] => destruct n end; try initialized_case.
  all: destruct xs as [|b xs]; try initialized_case.
  all: destruct b; try initialized_case.
  all: destruct xs; initialized_case.
Qed.

Lemma still_obtain_value : forall v, still_memory (obtain E (RVal v)).
Proof. intros. apply still_ret. Qed.

Lemma still_obtain_copy : forall p, still_memory (obtain E (RLoc p)).
Proof.
  intros. cbn [obtain]. apply still_chain; [apply still_load|apply still_copy].
Qed.

Theorem still_into_value : forall ty v, ty <> RSpan ->
  still_memory (into E layout ty (RVal v)).
Proof.
  intros. rewrite into_plain by assumption.
  apply still_chain; [apply still_obtain_value|apply still_initialize].
Qed.

Theorem still_into_copy : forall ty p, ty <> RSpan ->
  still_memory (into E layout ty (RLoc p)).
Proof.
  intros. rewrite into_plain by assumption.
  apply still_chain; [apply still_obtain_copy|apply still_initialize].
Qed.
End Conversion.
