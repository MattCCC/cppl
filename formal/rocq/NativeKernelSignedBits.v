From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome NativeKernelSignedMath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.
Local Opaque signed_execution.

Lemma sign_extension : forall x, int_range x <-> Z.shiftr x 31 = 0 \/ Z.shiftr x 31 = -1.
Proof.
  intro x. rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648.
  pose proof (Z.div_mod x 2147483648 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2147483648 ltac:(lia)).
  unfold int_range. lia.
Qed.

Lemma signed_land_range : forall x y, int_range x -> int_range y -> int_range (Z.land x y).
Proof.
  intros * X Y. apply sign_extension in X,Y. apply sign_extension. rewrite Z.shiftr_land.
  destruct X as [X|X],Y as [Y|Y]; rewrite X,Y; first [left; reflexivity|right; reflexivity].
Qed.

Lemma signed_lor_range : forall x y, int_range x -> int_range y -> int_range (Z.lor x y).
Proof.
  intros * X Y. apply sign_extension in X,Y. apply sign_extension. rewrite Z.shiftr_lor.
  destruct X as [X|X],Y as [Y|Y]; rewrite X,Y; first [left; reflexivity|right; reflexivity].
Qed.

Lemma signed_lxor_range : forall x y, int_range x -> int_range y -> int_range (Z.lxor x y).
Proof.
  intros * X Y. apply sign_extension in X,Y. apply sign_extension. rewrite Z.shiftr_lxor.
  destruct X as [X|X],Y as [Y|Y]; rewrite X,Y; first [left; reflexivity|right; reflexivity].
Qed.

Section Results.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variable reverse member no_throw : bool.
Variable d : nat.
Variable s : state.

Local Abbreviation run := (fun op x y => signed_execution N global layout E T call reverse member no_throw op x y d s).

Theorem signed_and : forall x y, int_range x -> int_range y ->
  run BAnd x y = int_result s (Z.land x y).
Proof.
  intros * X Y. exact (expression_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expression_and X Y
    (signed_land_range x y X Y)).
Qed.

Theorem signed_or : forall x y, int_range x -> int_range y ->
  run BOr x y = int_result s (Z.lor x y).
Proof.
  intros * X Y. exact (expression_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expression_or X Y
    (signed_lor_range x y X Y)).
Qed.

Theorem signed_xor : forall x y, int_range x -> int_range y ->
  run BXor x y = int_result s (Z.lxor x y).
Proof.
  intros * X Y. exact (expression_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ expression_xor X Y
    (signed_lxor_range x y X Y)).
Qed.
End Results.
