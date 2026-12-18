From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder
  NativeKernelTermShiftOrder NativeKernelPropShiftOrder NativeKernelTermInstOrder NativeKernelPropInstOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Each invocation has enough height for every recursive branch, including
   the traversal of the replacement at an instantiated variable. *)
Theorem selected_shift : forall refuse pick a b c t n k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M c (V_index k) ->
  term_fits t -> fits_index n -> fits_index k ->
  pure (walks refuse pick (S (term_size t)) (substitution_function "shift" 0) [a; b; c]) M m
    (computes (checked_shift index_bound n k t) enc_of_term term_fits) (overflows (checked_shift index_bound n k t)).
Proof. intros. eapply ordered_shift; first [eassumption | lia]. Qed.

Theorem selected_shift_proposition : forall refuse pick a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  pure (walks refuse pick (S (walk_size P)) (substitution_function "shift" 1) [a; b; c]) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).
Proof. intros. eapply ordered_shift_proposition; first [eassumption | lia]. Qed.

Theorem selected_instantiate : forall refuse pick a b c t u k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  term_fits t -> term_fits u -> fits_index k ->
  pure (walks refuse pick (S (term_size t + term_size u)) (substitution_function "instantiate" 0) [a; b; c]) M m
    (computes (checked_inst index_bound u k t) enc_of_term term_fits) (overflows (checked_inst index_bound u k t)).
Proof. intros. eapply ordered_instantiate; first [eassumption | lia]. Qed.

Theorem selected_instantiate_proposition : forall refuse pick a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  pure (walks refuse pick (S (walk_size P + term_size u)) (substitution_function "instantiate" 1) [a; b; c]) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).
Proof. intros. eapply ordered_instantiate_proposition; first [eassumption | lia]. Qed.
