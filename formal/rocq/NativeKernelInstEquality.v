From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder NativeKernelTermInstOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma ordered_instantiate_equality : forall refuse pick j a b c T x y u k M m,
  below m M -> gives M a (enc_of_prop (PEq T x y)) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits (PEq T x y) -> term_fits u -> fits_index k ->
  walk_size (PEq T x y) + term_size u < j ->
  pure (walks refuse pick j (substitution_function "instantiate" 1) [a; b; c]) M m
    (computes (checked_pinst index_bound u k (PEq T x y)) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k (PEq T x y))).
Proof.
  intros refuse pick [|j] a b b' T x y u k M m B A1 A2 A3 HP U K0 Z; [lia|].
  enter_walk. known_bounds. repeat bind. unfold checked_pinst.
  known_bounds; walk_steps.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
