From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder NativeKernelTermInstOrder NativeKernelInstEquality.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma ordered_instantiate_proposition : forall refuse pick j a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  walk_size P + term_size u < j ->
  pure (walks refuse pick j (substitution_function "instantiate" 1) [a; b; c]) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).
Proof.
  intros refuse pick j. induction j as [|j IH]; intros a b b' P u k M m B A1 A2 A3 HP U K0 Z; [lia|].
  destruct P as [T x y | T P | T P | P Q | P Q | P Q |].
  1: eapply ordered_instantiate_equality; eassumption.
  all: enter_walk; known_bounds; repeat bind; unfold checked_pinst in *.
  all: known_bounds; walk_steps.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
#[export] Hint Resolve ordered_instantiate_proposition | 1 : kernel_specs.
