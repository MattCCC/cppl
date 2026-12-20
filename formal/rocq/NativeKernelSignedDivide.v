From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome NativeKernelTypes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.

Definition valid_division x y := y <> 0 /\ (x <> -2147483648 \/ y <> -1).

Lemma remainder_bounded : forall x y, int_range y -> y <> 0 -> int_range (Z.rem x y).
Proof.
  intros * Y Nonzero. pose proof (Z.rem_bound_abs x y Nonzero).
  unfold int_range in *. lia.
Qed.

Lemma quotient_bounded : forall x y, int_range x -> 2 <= Z.abs y -> int_range (Z.quot x y).
Proof.
  intros * X Wide. rewrite signed_quotient by lia. unfold int_range in *.
  assert (Less : Z.abs x / Z.abs y < 2147483648).
  { apply Z.div_lt_upper_bound; lia. }
  assert (Nonneg : 0 <= Z.abs x / Z.abs y) by (apply Z.div_pos; lia).
  destruct (xorb _ _); lia.
Qed.

Lemma quotient_fits : forall x y, int_range x -> y <> 0 ->
  (int_range (Z.quot x y) <-> x <> -2147483648 \/ y <> -1).
Proof.
  intros * X Nonzero.
  destruct (Z.eq_dec y 1) as [->|A].
  - rewrite Z.quot_1_r. intuition congruence.
  - destruct (Z.eq_dec y (-1)) as [->|B].
    + pose proof (Z.quot_opp_r x 1 ltac:(lia)) as Opp.
      change (Z.quot x (-1) = - (Z.quot x 1)) in Opp. rewrite Opp,Z.quot_1_r. unfold int_range in *. lia.
    + split; [intros; now right|intros; apply quotient_bounded; [assumption|lia]].
Qed.

Theorem divide_refusal : forall x y, int_range x -> int_range y ->
  (int_arith BDiv x y = None <-> ~ valid_division x y).
Proof.
  intros * X Y. unfold int_arith. cbn [arith].
  change (both (KI 32) (KI 32)) with (Some (KI 32)). cbn beta iota zeta.
  rewrite (signed_ready x X),(signed_ready y Y). unfold valid_division.
  destruct (Z.eqb_spec y 0) as [Zero|Nonzero]; [intuition|].
  cbn [represent]. rewrite <- (quotient_fits x y X Nonzero).
  unfold int_range. rewrite <- signed_width. destruct (in_kind _ _); intuition congruence.
Qed.

Theorem divide_result : forall x y, int_range x -> int_range y -> valid_division x y ->
  int_arith BDiv x y = Some (KI 32,Z.quot x y).
Proof.
  intros * X Y [Nonzero Possible]. unfold int_arith. cbn [arith].
  change (both (KI 32) (KI 32)) with (Some (KI 32)). cbn beta iota zeta.
  rewrite (signed_ready x X),(signed_ready y Y).
  rewrite (proj2 (Z.eqb_neq _ _) Nonzero). apply represent_in_kind.
  apply signed_width. now apply (proj2 (quotient_fits _ _ X Nonzero)).
Qed.

Lemma remainder_after_division : forall x y, int_range x -> int_range y ->
  int_arith BRem x y =
  match int_arith BDiv x y with None => None | Some _ => Some (KI 32,Z.rem x y) end.
Proof.
  intros * X Y. unfold int_arith. cbn [arith].
  change (both (KI 32) (KI 32)) with (Some (KI 32)). cbn beta iota zeta.
  rewrite (signed_ready x X),(signed_ready y Y). destruct (Z.eqb_spec y 0); [reflexivity|].
  destruct (represent (KI 32) (Z.quot x y)); [|reflexivity].
  apply represent_in_kind. apply signed_width. now apply remainder_bounded.
Qed.
