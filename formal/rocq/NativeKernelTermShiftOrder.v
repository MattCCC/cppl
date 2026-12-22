From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma ordered_shift : forall refuse pick j a b c t n k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M c (V_index k) ->
  term_fits t -> fits_index n -> fits_index k ->
  term_size t < j ->
  pure (walks refuse pick j (substitution_function "shift" 0) [a; b; c]) M m
    (computes (checked_shift index_bound n k t) enc_of_term term_fits) (overflows (checked_shift index_bound n k t)).
Proof.
  intros refuse pick j. induction j as [|j IH]; intros a b b' t n c M m B A1 A2 A3 T N C Z; [lia|].
  enter_walk. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
  all: known_bounds; walk_steps.
  all: cbn [spent]; walk_steps.
  all: try solve [overflowed].
  all: try (assert (n = 0) as -> by lia; solve [leave; eexists; split; [apply checked_shift_none | split; [reflexivity | assumption]]]).
  all: try solve [leave_tree].
  (* A variable. *)
  1-4: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); try (exfalso; lia).
  1-2: leave; eexists; split; [reflexivity | split; [reflexivity | assumption]].
  1-2: known_bounds; rewrite Z.mod_small by lia; leave; eexists; split; [rewrite O; reflexivity | split; [reflexivity | assumption]].
  1: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); [exfalso; lia | overflowed].
  all: traverse_arguments (checked_shift index_bound n c).
  all: walk_collected.
Qed.
#[export] Hint Resolve ordered_shift | 1 : kernel_specs.

Lemma ordered_cutoff : forall refuse pick j a b t n M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) ->
  term_fits t -> fits_index n -> term_size t < j ->
  pure (walks refuse pick j (here "shift" 0) [a; b; RVal (VInt (KI 32) 0)]) M m
    (computes (checked_shift index_bound n 0 t) enc_of_term term_fits)
    (overflows (checked_shift index_bound n 0 t)).
Proof.
  intros refuse pick [|j] a b t n M m B A1 A2 T N L; [lia|].
  pose proof (ordered_shift refuse pick (S j) a b (RVal (V_index 0)) t n 0 M m B A1 A2
    eq_refl T N ltac:(numerals; lia) L) as Run.
  exact Run.
Qed.
#[export] Hint Resolve ordered_cutoff | 1 : kernel_specs.
