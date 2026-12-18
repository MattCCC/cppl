From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder
  NativeKernelTermShiftOrder NativeKernelPropShiftOrder NativeKernelTermInstOrder NativeKernelPropInstOrder NativeKernelWalkInputs NativeKernelWalkEntry
  Semantics Typing Checker NativeKernelTypes NativeTermIdentity NativeKernelPropositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The induction and existential constructors write their indices as
   signed int literals. Conversion precedes the first recursive call. *)
Lemma literal_zero : forall E pick a,
  walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (VInt (KI 32) 1);RVal (VInt (KI 32) 0)] =
  walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (V_index 1);RVal (V_index 0)].
Proof. intros. reflexivity. Qed.

Lemma literal_shift_zero : forall E pick a P M n,
  below n M -> gives M a (enc_of_prop P) -> prop_fits P ->
  pure (walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (VInt (KI 32) 1);RVal (VInt (KI 32) 0)]) M n
    (computes (checked_pshift index_bound 1 0 P) enc_of_prop prop_fits)
    (overflows (checked_pshift index_bound 1 0 P)).
Proof.
  intros. rewrite literal_zero. eapply input_shift_proposition;
    first [eassumption | reflexivity | numerals; lia].
Qed.

Lemma literal_one : forall E pick a,
  walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (VInt (KI 32) 1);RVal (VInt (KI 32) 1)] =
  walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (V_index 1);RVal (V_index 1)].
Proof. intros. reflexivity. Qed.

Lemma literal_shift_one : forall E pick a P M n,
  below n M -> gives M a (enc_of_prop P) -> prop_fits P ->
  pure (walk_entry E pick (substitution_function "shift" 1)
    [a;RVal (VInt (KI 32) 1);RVal (VInt (KI 32) 1)]) M n
    (computes (checked_pshift index_bound 1 1 P) enc_of_prop prop_fits)
    (overflows (checked_pshift index_bound 1 1 P)).
Proof.
  intros. rewrite literal_one. eapply input_shift_proposition;
    first [eassumption | reflexivity | numerals; lia].
Qed.
