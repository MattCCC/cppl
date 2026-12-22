From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedPredicates NativeKernelNestedQuotient
  NativeKernelNestedMono0 NativeKernelNestedMono1 NativeKernelNestedMono2
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder NativeKernelNestedTables NativeKernelFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Theorem nested_conversion : forall pick refuse a b c k F w s M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> gives M (RLoc c) (V_int w s) -> fits_index k -> fits_width w ->
  pure (nested_from pick refuse a b (RLoc c)) M n
    (fitting_row (float_row k [TFloat F; TInt w s])) only_allocation.
Proof.
  intros pick refuse a b c k F w s M n B A1 A2 A3 K W. references. pose proof (prec_range F). numerals. enter_builder. inline_terms. inline_props.
  named_consts. unfold pure. run_nested.
  all: try (cbn [spent]; run_nested).
  all: try (known_row; row_close).
  all: leave; rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I].
Qed.
