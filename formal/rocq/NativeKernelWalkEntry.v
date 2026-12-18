From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder
  NativeKernelTermShiftOrder NativeKernelPropShiftOrder NativeKernelTermInstOrder NativeKernelPropInstOrder NativeKernelWalkInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The checker supplies two arguments. The captured declaration fixes
   the missing index for each overload. The recursive engine itself only
   takes explicit triples. *)
Lemma default_index : forall E i body, walk_for E i = Some body ->
  forall a b, alike E i [a;b] [a;b;RVal (V_index 0)].
Proof.
  intros E i body. unfold walk_for.
  repeat match goal with
  | |- context [if Pos.eqb i ?x then _ else _] =>
    destruct (Pos.eqb_spec i x) as [->|]; [literal_arguments|]
  end. discriminate.
Qed.

Lemma default_walk_source : forall E i body, walk_for E i = Some body ->
  forall a b, body (@among rv) (kernel E) a b (RVal (V_index 0)) = kernel_body E (kernel E) i [a;b].
Proof.
  intros E i body Found a b. rewrite (walk_source _ _ _ Found).
  symmetry. apply (default_index _ _ _ Found).
Qed.

Definition walk_entry E pick i args : exec rv :=
  match walk_for E i with
  | Some _ =>
      match args with
      | [a;b] => walk_with_inputs E pick i a b (RVal (V_index 0))
      | [a;b;c] => walk_with_inputs E pick i a b c
      | _ => undefined
      end
  | None => undefined
  end.

Example missing_walk_input : forall E pick i a, walk_entry E pick i [a] = undefined.
Proof. intros. unfold walk_entry. now destruct (walk_for E i). Qed.

Theorem input_shift : forall refuse pick a b c t n k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M c (V_index k) ->
  term_fits t -> fits_index n -> fits_index k ->
  pure (walk_entry refuse pick (substitution_function "shift" 0) [a; b; c]) M m
    (computes (checked_shift index_bound n k t) enc_of_term term_fits) (overflows (checked_shift index_bound n k t)).
Proof.
  intros E pick a b c t n k M m B A1 A2 A3 F G K.
  apply inputs_suffice. eapply ordered_shift; try eassumption.
  rewrite (given_nodes _ _ _ A1).
  pose proof (term_nodes t). lia.
Qed.

Theorem input_shift_default : forall refuse pick a b t n M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) ->
  term_fits t -> fits_index n ->
  pure (walk_entry refuse pick (substitution_function "shift" 0) [a; b]) M m
    (computes (checked_shift index_bound n 0 t) enc_of_term term_fits) (overflows (checked_shift index_bound n 0 t)).
Proof.
  intros. eapply (input_shift refuse pick a b (RVal (V_index 0))); first [eassumption | reflexivity | numerals; lia].
Qed.

Theorem input_shift_proposition : forall refuse pick a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  pure (walk_entry refuse pick (substitution_function "shift" 1) [a; b; c]) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).
Proof.
  intros E pick a b c P n k M m B A1 A2 A3 F G K.
  apply inputs_suffice. eapply ordered_shift_proposition; try eassumption.
  rewrite (given_nodes _ _ _ A1).
  pose proof (proposition_nodes P). lia.
Qed.

Theorem input_shift_proposition_default : forall refuse pick a b P n M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) ->
  prop_fits P -> fits_index n ->
  pure (walk_entry refuse pick (substitution_function "shift" 1) [a; b]) M m
    (computes (checked_pshift index_bound n 0 P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n 0 P)).
Proof.
  intros. eapply (input_shift_proposition refuse pick a b (RVal (V_index 0))); first [eassumption | reflexivity | numerals; lia].
Qed.

Theorem input_instantiate : forall refuse pick a b c t u k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  term_fits t -> term_fits u -> fits_index k ->
  pure (walk_entry refuse pick (substitution_function "instantiate" 0) [a; b; c]) M m
    (computes (checked_inst index_bound u k t) enc_of_term term_fits) (overflows (checked_inst index_bound u k t)).
Proof.
  intros E pick a b c t u k M m B A1 A2 A3 F G K.
  apply inputs_suffice. eapply ordered_instantiate; try eassumption.
  rewrite (given_nodes _ _ _ A1), (given_nodes _ _ _ A2).
  pose proof (term_nodes t). pose proof (term_nodes u). lia.
Qed.

Theorem input_instantiate_default : forall refuse pick a b t u M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) ->
  term_fits t -> term_fits u ->
  pure (walk_entry refuse pick (substitution_function "instantiate" 0) [a; b]) M m
    (computes (checked_inst index_bound u 0 t) enc_of_term term_fits) (overflows (checked_inst index_bound u 0 t)).
Proof.
  intros. eapply (input_instantiate refuse pick a b (RVal (V_index 0))); first [eassumption | reflexivity | numerals; lia].
Qed.

Theorem input_instantiate_proposition : forall refuse pick a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  pure (walk_entry refuse pick (substitution_function "instantiate" 1) [a; b; c]) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).
Proof.
  intros E pick a b c P u k M m B A1 A2 A3 F G K.
  apply inputs_suffice. eapply ordered_instantiate_proposition; try eassumption.
  rewrite (given_nodes _ _ _ A1), (given_nodes _ _ _ A2).
  pose proof (proposition_nodes P). pose proof (term_nodes u). lia.
Qed.

Theorem input_instantiate_proposition_default : forall refuse pick a b P u M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) ->
  prop_fits P -> term_fits u ->
  pure (walk_entry refuse pick (substitution_function "instantiate" 1) [a; b]) M m
    (computes (checked_pinst index_bound u 0 P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u 0 P)).
Proof.
  intros. eapply (input_instantiate_proposition refuse pick a b (RVal (V_index 0))); first [eassumption | reflexivity | numerals; lia].
Qed.
