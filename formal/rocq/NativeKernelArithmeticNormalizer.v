(* Selected binary integer and floating orders on the same
   recursive path. None retains the original integer dispatch. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelNormalizerComposite NativeKernelNormalizerFrames NativeKernelNormalizerWrapper
  NativeKernelFloatAllOrders NativeKernelPrimitive NativeKernelNumericResults NativeCxxOperandSelection
  NativeKernelDivisionOrders NativeKernelFitsOrders NativeKernelScheduledNormalizer NativeKernelIntegerOrders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition integer_plan := ((nat -> selection) * (nat -> selection) * (nat -> selection))%type.

Definition mixed_integer (numeric : option integer_plan) j :=
  match numeric with
  | None => kernel
  | Some (cmp, div, fit) => numeric_orders (cmp j) (div j) (fit j)
  end.

Definition mixed_normalize out ins numeric := normalize_call
  (fun E => live_normalizer E (mixed_integer numeric) (float_orders out ins)).

Lemma original_integer : forall out ins,
  mixed_normalize out ins None = selected_normalize out ins.
Proof. reflexivity. Qed.

Theorem mixed_api : forall out ins numeric,
  normalization_api (mixed_normalize out ins numeric).
Proof.
  intros out ins numeric. apply normalize_with_depth.
  - intros j. destruct numeric as [[[cmp div] fit]|].
    + apply numeric_orders_ok.
    + exact normalize_primitive_refines_proof.
  - apply scheduled_floats.
Qed.
