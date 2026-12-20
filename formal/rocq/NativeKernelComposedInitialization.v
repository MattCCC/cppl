From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Groups.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.

(* The evidence concerns execution at the given depth and store.
   No functional extensionality, termination or successful return is
   needed to compose initializers. *)
Record initialization := InitParams {
  enter : binder_type;
  enter_exact : forall sc ps args env k d s,
    enter sc ps args env k d s = bind_params N layout E sc ps args env k d s
}.

Definition source_params : initialization :=
  InitParams (@bind_params N layout E rv) (fun _ _ _ _ _ _ _ => eq_refl).
Definition move_params pick fallback : initialization :=
  InitParams (fun sc => checked_moves N layout E sc pick fallback)
    (fun sc => checked_moves_exact N layout E sc pick fallback).
Definition divided_params pick : initialization :=
  InitParams (divided N layout E pick) (divided_exact N layout E pick).

Definition first_group (n : nat) (part rest : initialization) : binder_type :=
  fun sc ps args env k =>
    let m := common_prefix n ps args in
    enter part sc (firstn m ps) (firstn m args) env (fun e =>
      enter rest sc (skipn m ps) (skipn m args) e k).

Lemma first_group_exact : forall n part rest sc ps args env k d s,
  first_group n part rest sc ps args env k d s =
    bind_params N layout E sc ps args env k d s.
Proof.
  intros. unfold first_group. rewrite enter_exact.
  rewrite <- (bind_prefix N layout E sc n ps args env k d s).
  apply parameters_pointwise. intros. apply enter_exact.
Qed.

Definition concatenate n part rest :=
  InitParams (first_group n part rest) (first_group_exact n part rest).

Fixpoint assemble_groups (parts : list (nat * initialization)) (last : initialization) :=
  match parts with
  | [] => last
  | (n,part)::more => concatenate n part (assemble_groups more last)
  end.

Definition choose_group
    (select : scope -> list param -> list rv -> environment -> nat -> state -> initialization) :=
  InitParams
    (fun sc ps args env k d s =>
       enter (select sc ps args env d s) sc ps args env k d s)
    (fun sc ps args env k d s =>
       enter_exact (select sc ps args env d s) sc ps args env k d s).

Theorem group_append : forall parts more last,
  assemble_groups (parts ++ more) last =
    assemble_groups parts (assemble_groups more last).
Proof.
  induction parts as [|[n part] parts IH]; intros more last; [reflexivity|].
  cbn [assemble_groups app]. now rewrite IH.
Qed.

Theorem group_exchange : forall a b sc ps args env k d s,
  enter a sc ps args env k d s = enter b sc ps args env k d s.
Proof. intros. now rewrite !enter_exact. Qed.

Theorem group_function : forall global T call f args plan d s,
  with_binder N global layout E T call f args (enter plan) d s =
    run_function N global layout E T call f args d s.
Proof. intros. apply binder_preserves. intros. apply enter_exact. Qed.
End Groups.
