From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder NativeKernelTermShiftOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* A recursive shift can read the subject and convert both plain indices
   independently. Consume their results once in the continuation. *)
Ltac shift_steps :=
  repeat (repeat (lazymatch goal with
    | |- wp (selected _ [_; _; Operand _ (chain (NativeCxxMachine.ret (RLoc _)) _) _] _) _ _ _ =>
        independent_arguments
    | _ => walk_step_once end); try (split_if; try (exfalso; congruence))).

Ltac shift_exit :=
  first [solve [overflowed] | solve [cbn [memory next]; split; [reflexivity|overflowed]] | leave_tree].

Lemma ordered_shift_equality : forall refuse pick j a b c U x y n k M m,
  below m M -> gives M a (enc_of_prop (PEq U x y)) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits (PEq U x y) -> fits_index n -> fits_index k ->
  walk_size (PEq U x y) < j ->
  pure (walks refuse pick j (substitution_function "shift" 1) [a; b; c]) M m
    (computes (checked_pshift index_bound n k (PEq U x y)) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k (PEq U x y))).
Proof.
  intros refuse pick [|j] a b b' U x y n c M m B A1 A2 A3 HP N C Z; [lia|].
  destruct (Nat.eq_dec n 0) as [-> | N0].
  { enter_walk. known_bounds. repeat bind.
    walk_steps. all: first [exfalso; lia | solve [overflowed] | leave; eexists; split; [reflexivity | split; [reflexivity | assumption]]]. }
  enter_walk. known_bounds. repeat bind.
  all: known_bounds; shift_steps.
  Optimize Proof. Optimize Heap.
  all: try (exfalso; lia).
  all: rewrite ?checked_pshift_walk in * by assumption.
  all: shift_exit.
Qed.
