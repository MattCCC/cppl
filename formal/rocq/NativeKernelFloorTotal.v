From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear
  NativeKernelModulusClock NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness
  NativeKernelSignedDivisionTotal.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


#[local] Remove Hints divide_spec remainder_spec : kernel_specs.
#[local] Hint Resolve divide_total remainder_total : kernel_specs.

Lemma floor_divide_total : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  fits_wide (Z.quot x y) -> fits_wide (x / y) ->
  pure (kernel refuse (here "Builder::floor_divide" 0) [a; b]) M n (yields (V_wide (x / y))) nothing.
Proof.
  intros refuse a b x y M n B A C X Y Y0 Q D. pose proof (floor_of_quot x y Y0) as Fl.
  pose proof (Z.rem_bound_abs x y Y0) as Bd.
  destruct (Z.eqb_spec (Z.rem x y) 0), (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn [orb Bool.eqb] in Fl; rewrite Fl in *.
  all: numerals. all: enter. all: repeat bind. all: shapes. all: run. all: leave. all: try reflexivity. all: try (exfalso; lia).
  all: exfalso; match goal with Hx : xorb _ _ = _ |- _ => revert Hx end.
  all: destruct (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn; intros; first [discriminate | lia].
Qed.

Theorem floor_normal : forall E x y M j,
  below j M -> fits_wide x -> fits_wide y -> (2 <= y)%Z ->
  exists h, j <= h /\
    ends (kernel E floor_id [RVal (V_wide x);RVal (V_wide y)]) (State M j)
      (Returned (State M h) (RVal (V_wide (x / y)%Z))).
Proof.
  intros * B X Y D. pose proof (quotient_small x y X D).
  destruct (floor_divide_total E (RVal (V_wide x)) (RVal (V_wide y)) x y M j B
    eq_refl eq_refl X Y ltac:(lia) ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia))
    as [o [End Post]].
  destruct o as [[N h] r|t e| |];try contradiction.
  - destruct Post as [Eq [Le Value]]. unfold yields in Value. cbn in Eq. subst.
    exists h;auto.
  - destruct Post as [_ [_ Bad]]. contradiction.
Qed.
