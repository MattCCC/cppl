From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeKernelFloatSelections NativeKernelFloatPredicateOrder NativeKernelFloatRelationOrder NativeKernelFloatMonotoneOrder NativeKernelFloatComparisonOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Theorem chosen_float_at : forall pick refuse a b k F M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (float_table (table_group pick) refuse a b) M n
    (fitting_row (float_row k [TFloat F])) only_allocation.
Proof.
  intros pick refuse a b k F M n B A1 A2 K.
  destruct (Nat.lt_ge_cases k 17); [apply selected_arithmetic; assumption|].
  destruct (Nat.lt_ge_cases k 26); [apply selected_predicates; try assumption; lia|].
  destruct (Nat.lt_ge_cases k 37); [apply selected_relations; try assumption; lia|].
  destruct (Nat.lt_ge_cases k 50); [apply selected_monotonicity; try assumption; lia|].
  apply selected_comparisons; assumption.
Qed.
