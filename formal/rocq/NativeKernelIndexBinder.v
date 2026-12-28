From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Lemma converted_binder : forall order refuse a i M m,
  below m M -> gives M a (V_index i) -> fits_index i ->
  pure (ordered_add order refuse a (RVal (VInt (KU 32) 1))) M m
    (computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index)
    (overflows (checked_index_add index_bound i 1)).
Proof.
  intros. eapply (index_client order refuse a _ i 1 (KU 32) (KU 32)); eauto; [reflexivity|unfold fits_index; lia].
Qed.

#[local] Hint Resolve index_client index_next_binder converted_binder : kernel_specs.

Theorem ordered_proposition_shift : forall order refuse a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  pure (ordered_substitution order refuse (substitution_function "shift" 1) a b c) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).
Proof.
  intros order refuse a b b' P n c M m B A1 A2 A3 HP N C.
  order_enter order refuse (substitution_function "shift" 1) a b b'. known_bounds. repeat bind.
  destruct (Nat.eq_dec n 0) as [-> | N0].
  { order_run. all: first [exfalso; lia | solve [overflowed] | leave; eexists; split; [reflexivity | split; [reflexivity | assumption]]]. }
  destruct P as [U x y | U P | U P | P Q | P Q | P Q |].
  all: known_bounds; order_run.
  all: try (rewrite Z.mod_small by (unfold fits_index in *; numerals; lia); order_run).
  all: try (exfalso; lia).
  all: rewrite ?checked_pshift_walk in * by assumption.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.

Theorem ordered_proposition_instantiate : forall order refuse a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  pure (ordered_substitution order refuse (substitution_function "instantiate" 1) a b c) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).
Proof.
  intros order refuse a b b' P u k M m B A1 A2 A3 HP U K0.
  order_enter order refuse (substitution_function "instantiate" 1) a b b'. known_bounds. repeat bind. unfold checked_pinst in *.
  destruct P as [T x y | T P | T P | P Q | P Q | P Q |].
  all: known_bounds; order_run.
  all: try (rewrite Z.mod_small by (unfold fits_index in *; numerals; lia); order_run).
  all: unfold checked_pinst in *.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
