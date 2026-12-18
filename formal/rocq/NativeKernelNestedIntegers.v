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
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder NativeKernelNestedTables NativeKernelNestedIntSwitch
  NativeKernelNestedSigned NativeKernelNestedUnsigned.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Theorem nested_integer_rows : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (nested_int pick refuse a b) M n (fitting_row (int_row k ts)) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|T ts]; [|cbn [every] in W; destruct W as [WT W]].
  2: destruct T as [w [|]|i us|U x|F]; destruct ts as [|T' ts].
  2: apply nested_signed; assumption.
  3: apply nested_unsigned; assumption.
  all: enter_nested_int; inline_props; named_consts; unfold pure; integer_steps.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: leave; enumerate k 10 ltac:(split; [reflexivity | exact Logic.I])
    ltac:(split; [reflexivity | exact Logic.I]).
Qed.
