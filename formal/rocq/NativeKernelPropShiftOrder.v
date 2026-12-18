From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder NativeKernelTermShiftOrder NativeKernelShiftEquality.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma ordered_shift_proposition : forall refuse pick j a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  walk_size P < j ->
  pure (walks refuse pick j (substitution_function "shift" 1) [a; b; c]) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).
Proof.
  intros refuse pick j. induction j as [|j IH]; intros a b b' P n c M m B A1 A2 A3 HP N C Z; [lia|].
  destruct (Nat.eq_dec n 0) as [-> | N0].
  { enter_walk. known_bounds. repeat bind. walk_steps.
    all: first [exfalso; lia | solve [overflowed] | leave; eexists; split; [reflexivity | split; [reflexivity | assumption]]]. }
  destruct P as [U x y | U P | U P | P Q | P Q | P Q |].
  1: eapply ordered_shift_equality; eassumption.
  all: enter_walk; known_bounds; repeat bind.
  Optimize Proof. Optimize Heap.
  all: known_bounds; walk_steps.
  Optimize Proof. Optimize Heap.
  all: try (exfalso; lia).
  all: rewrite ?checked_pshift_walk in * by assumption.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
#[export] Hint Resolve ordered_shift_proposition | 1 : kernel_specs.
