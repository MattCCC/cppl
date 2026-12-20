From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.
Local Opaque signed_execution.

Lemma centered_32_range : forall x, int_range (centered 32 x).
Proof.
  intro x. unfold centered,int_range.
  change (2^32) with 4294967296. change (2^(32-1)) with 2147483648.
  pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)). destruct (Z.ltb_spec (x mod 4294967296) 2147483648); lia.
Qed.

Lemma signed_conversion_range : forall x, int_range (convert (KI 32) x).
Proof.
  intro x. unfold convert. destruct (in_kind (KI 32) x) eqn:Test.
  - now apply signed_width.
  - apply centered_32_range.
Qed.

Lemma signed_right_range : forall x n, int_range x -> 0 <= n -> int_range (Z.shiftr x n).
Proof.
  intros * X Count. rewrite Z.shiftr_div_pow2 by exact Count.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Count).
  unfold int_range in *. split; [apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound]; lia.
Qed.

Lemma signed_count : forall n, shift_count (KI 32) n = true <-> 0 <= n < 32.
Proof. intro n. cbn [shift_count]. now rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt. Qed.

Definition shift_op (leftward : bool) := if leftward then BShl else BShr.
Definition shift_value (leftward : bool) x n :=
  if leftward then convert (KI 32) (Z.shiftl x n) else Z.shiftr x n.

Lemma shift_behavior : forall leftward x n,
  int_arith (shift_op leftward) x n =
    if shift_count (KI 32) n then Some (KI 32,shift_value leftward x n) else None.
Proof. intros []; reflexivity. Qed.

Lemma shift_range : forall leftward x n, int_range x -> 0 <= n ->
  int_range (shift_value leftward x n).
Proof. intros [] x n X Count; [apply signed_conversion_range|now apply signed_right_range]. Qed.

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

Theorem shift_fault : forall leftward x n, int_range x -> int_range n ->
  (run (shift_op leftward) x n = Some Undefined <-> n < 0 \/ 32 <= n).
Proof.
  intros * X Count.
  assert (Go : via_arith (shift_op leftward) = true) by (destruct leftward; reflexivity).
  rewrite (signed_undefined _ _ _ _ _ _ _ x n Go X Count), shift_behavior.
  pose proof (signed_count n). destruct (shift_count (KI 32) n); split;
    intros; try discriminate; try reflexivity; intuition lia.
Qed.

Theorem shift_exact : forall leftward x n, int_range x -> 0 <= n < 32 ->
  run (shift_op leftward) x n = int_result s (shift_value leftward x n).
Proof.
  intros * X Count. assert (R : int_range n) by (unfold int_range; lia).
  assert (Go : via_arith (shift_op leftward) = true) by (destruct leftward; reflexivity).
  refine (signed_exact _ _ _ _ _ _ _ _ _ _ Go X R (shift_range _ _ _ X (proj1 Count)) _ _ _ _ _ _).
  rewrite shift_behavior,(proj2 (signed_count n) Count). reflexivity.
Qed.

Theorem arithmetic_shift : forall x n, int_range x -> 0 <= n < 32 ->
  run BShr x n = int_result s (x / 2^n).
Proof.
  intros * X Count. pose proof (shift_exact false x n X Count) as H.
  unfold shift_value in H. rewrite Z.shiftr_div_pow2 in H by lia. exact H.
Qed.

Theorem left_shift : forall x n, int_range x -> 0 <= n < 32 ->
  run BShl x n = int_result s (convert (KI 32) (x * 2^n)).
Proof.
  intros * X Count. pose proof (shift_exact true x n X Count) as H.
  unfold shift_value in H. rewrite Z.shiftl_mul_pow2 in H by lia. exact H.
Qed.

Theorem shift_without_wrap : forall x n, int_range x -> 0 <= n < 32 -> int_range (x * 2^n) ->
  run BShl x n = int_result s (x * 2^n).
Proof.
  intros * X Count R. pose proof (left_shift x n X Count) as H.
  now rewrite (signed_ready _ R) in H.
Qed.
End Results.
