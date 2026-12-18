From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelRecursiveFrame NativeKernelChildCases NativeKernelFrameCalls NativeKernelWalkEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Select the two proposition traversals at their direct calls in
   check_under. None recovers the unmodified calls in open_frame. *)
Definition walk_target E (order : option selection) i :=
  match order with
  | Some pick => walk_entry E pick i
  | None => kernel E i
  end.

Lemma target_shift : forall refuse order a b P n M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) ->
  prop_fits P -> fits_index n ->
  pure (walk_target refuse order (substitution_function "shift" 1) [a; b]) M m
    (computes (checked_pshift index_bound n 0 P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n 0 P)).
Proof.
  intros refuse [pick|]; [apply input_shift_proposition_default|apply shift_outermost_spec].
Qed.

Lemma target_instantiate : forall refuse order a b P u M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) ->
  prop_fits P -> term_fits u ->
  pure (walk_target refuse order (substitution_function "instantiate" 1) [a; b]) M m
    (computes (checked_pinst index_bound u 0 P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u 0 P)).
Proof.
  intros refuse [pick|]; [apply input_instantiate_proposition_default|apply instantiate_outermost_spec].
Qed.

Definition routed_calls (E : platform) (pick : selection) (child fp ip : list rv -> exec rv) :
    (list rv -> exec rv) -> (list rv -> exec rv) ->
    rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [frame_calls] in
          (frame_calls E pick child fp ip) in
        let sh := constr:(kernel E (substitution_function "shift" 1)) in
        let inst := constr:(kernel E (substitution_function "instantiate" 1)) in
        let grouped := eval pattern sh, inst in src in
        lazymatch grouped with
        | ?h _ _ => exact h
        end).

Definition routed_frame E pick child fp ip order (args : list rv) :=
  match args with
  | [a; b; c; d; e; f; g] =>
      routed_calls E pick child fp ip
        (walk_target E order (substitution_function "shift" 1))
        (walk_target E order (substitution_function "instantiate" 1)) a b c d e f g
  | _ => undefined
  end.

Lemma recover_open_frame : forall E pick child fp ip,
  routed_frame E pick child fp ip None = open_frame E pick child fp ip.
Proof.
  intros. unfold routed_frame, routed_calls, open_frame, walk_target. cbv beta. reflexivity.
Qed.

Ltac enter_routed_frame :=
  lazymatch goal with
  | |- wp (routed_frame ?E ?pick ?child ?fp ?ip ?order ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [routed_frame routed_calls]
      in (routed_frame E pick child fp ip order args) in
    let sh := constr:(substitution_function "shift" 1) in
    let inst := constr:(substitution_function "instantiate" 1) in
    lazymatch term with context [walk_target E order sh _] =>
      lazymatch term with context [walk_target E order inst _] => change (wp term Q X s) end
    end
  end.

Ltac routed_step :=
  lazymatch goal with
  | |- wp (walk_target _ _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eauto using target_shift, target_instantiate with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | _ => selected_step
  end.

Ltac routed_go :=
  repeat (repeat (first [routed_step | fstep]); try (split_if; try (exfalso; congruence))).
