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

Lemma ordered_instantiate : forall refuse pick j a b c t u k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  term_fits t -> term_fits u -> fits_index k ->
  term_size t + term_size u < j ->
  pure (walks refuse pick j (substitution_function "instantiate" 0) [a; b; c]) M m
    (computes (checked_inst index_bound u k t) enc_of_term term_fits) (overflows (checked_inst index_bound u k t)).
Proof.
  intros refuse pick j. induction j as [|j IH]; intros a b b' t u k M m B A1 A2 A3 T U K0 Z; [lia|].
  enter_walk. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u' | D u' x | Fl b0 | o U' ts].
  all: known_bounds; walk_steps.
  all: cbn [spent]; walk_steps.
  all: try solve [overflowed].
  all: try solve [leave_tree].
  (* A variable: the bound one, one of an outer binder, one of an inner one. *)
  all: try (rewrite checked_inst_var; destruct (Nat.eqb_spec i k); try (exfalso; lia)).
  all: try solve [subst; leave; first [eassumption | eexists; split; [eassumption | split; [reflexivity | assumption]]]].
  all: try (destruct (Nat.ltb_spec k i); try (exfalso; lia)).
  all: try lazymatch goal with |- context [spent (Operand _ _ _)] => cbn [spent]; walk_steps end.
  all: try solve [rewrite checked_inst_var; destruct (Nat.eqb_spec i k); try (exfalso; lia); destruct (Nat.ltb_spec k i); try (exfalso; lia);
    first [overflowed | leave; eexists; split; [reflexivity | split; [rewrite enc_term_var; repeat f_equal; lia | fits_tac]]]].
  all: traverse_arguments (checked_inst index_bound u k).
  all: walk_collected.
Qed.
#[export] Hint Resolve ordered_instantiate | 1 : kernel_specs.
