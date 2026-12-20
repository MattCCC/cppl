From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear
  NativeKernelModulusClock NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


#[local] Hint Extern 0 (inlined ?i) => change (inlined mod_id); constructor : inlined_functions.

Lemma lower_read : forall E p w s M j,
  below j M -> fetch M p = Some (enc_int w (sign_number s)) -> machine_width w ->
  wp (kernel E low_id [RLoc p])
    (fun t r => t = State M j /\ r = RVal (V_wide (min_int w s)))
    (fun _ _ => False) (State M j).
Proof.
  intros * B A W. pose proof (machine_powers w W) as P. pose proof (half_modulus w W) as H.
  unfold machine_width in W. unfold low_id. enter. repeat bind. shapes. destruct s;cbn [sign_number] in *;run.
  all: unfold min_int; rewrite ?Z.mul_1_l,?H in *; try (power_numeral; lia).
  all: try reflexivity. all: f_equal; f_equal; try (rewrite Z.mod_small; [lia | power_numeral; lia]); lia.
Qed.

Lemma upper_read : forall E p w s M j,
  below j M -> fetch M p = Some (enc_int w (sign_number s)) -> machine_width w ->
  wp (kernel E high_id [RLoc p])
    (fun t r => t = State M j /\ r = RVal (V_wide (max_int w s)))
    (fun _ _ => False) (State M j).
Proof.
  intros * B A W. pose proof (machine_powers w W) as P. pose proof (half_modulus w W) as H.
  unfold machine_width in W. unfold high_id. enter. repeat bind. shapes. destruct s;cbn [sign_number] in *;run.
  all: unfold max_int; rewrite ?Z.mul_1_l,?H in *; try (power_numeral; lia).
  all: try reflexivity. all: f_equal; f_equal; try (rewrite Z.mod_small; [lia | power_numeral; lia]); lia.
Qed.
