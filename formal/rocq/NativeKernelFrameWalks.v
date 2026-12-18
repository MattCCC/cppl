From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelRecursiveFrame NativeKernelChildCases NativeKernelFrameCalls NativeKernelWalkEntry NativeKernelPremiseWalks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Select proposition traversals both at direct calls and inside the
   recursive premise constructors. None recovers the calls in open_frame. *)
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

Definition premise_body i :=
  if Pos.eqb i (goal_function "induction_base" 0) then Some induction_base_body else
  if Pos.eqb i (goal_function "induction_step" 0) then Some induction_step_body else
  if Pos.eqb i (goal_function "existential_premise" 0) then Some existential_premise_body else None.

Lemma premise_source : forall i body, premise_body i = Some body ->
  forall E a b, body E (@among rv) (kernel E) a b = kernel_body E (kernel E) i [a;b].
Proof.
  intros i body. unfold premise_body.
  repeat match goal with
  | |- context [if Pos.eqb i ?x then _ else _] =>
    destruct (Pos.eqb_spec i x) as [->|]; [intros H; injection H as <-; intros; reflexivity|]
  end. discriminate.
Qed.

Definition premise_target E (order : option selection) i :=
  match order with
  | Some pick => match premise_body i with
                 | Some body => construct_premise body E pick
                 | None => fun _ => undefined
                 end
  | None => kernel E i
  end.

Lemma target_induction_base : forall refuse order a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  pure (premise_target refuse order (goal_function "induction_base" 0) [a; b]) M n (states (pinst (Lit w s 0) 0 B)) substitution_fails.
Proof. intros refuse [pick|]; [apply ordered_induction_base|apply induction_base_spec]. Qed.

Lemma target_induction_step : forall refuse order a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  int_ok w = true /\ s = false \/ w = 0 /\ s = true ->
  pure (premise_target refuse order (goal_function "induction_step" 0) [a; b]) M n
    (states (if s then nat_ind_step B else ind_step w B)) substitution_fails.
Proof. intros refuse [pick|]; [apply ordered_induction_step|apply induction_step_spec]. Qed.

Lemma target_existential_premise : forall refuse order a b T B P M n,
  below n M -> gives M a (VObj C_Exists [(F_binder, enc_ty T); (F_body, box (enc_of_prop B))]) -> gives M b (enc_of_prop P) ->
  ty_fits T -> prop_fits B -> prop_fits P ->
  pure (premise_target refuse order (goal_function "existential_premise" 0) [a; b]) M n
    (states (PAll T (PImp B (pshift 1 0 P)))) substitution_fails.
Proof. intros refuse [pick|]; [apply ordered_existential_premise|apply existential_premise_spec]. Qed.

Definition routed_calls (E : platform) (pick : selection) (child fp ip : list rv -> exec rv) :
    (list rv -> exec rv) -> (list rv -> exec rv) ->
    (list rv -> exec rv) -> (list rv -> exec rv) -> (list rv -> exec rv) ->
    rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [frame_calls] in
          (frame_calls E pick child fp ip) in
        let sh := constr:(kernel E (substitution_function "shift" 1)) in
        let inst := constr:(kernel E (substitution_function "instantiate" 1)) in
        let base := constr:(kernel E (goal_function "induction_base" 0)) in
        let step := constr:(kernel E (goal_function "induction_step" 0)) in
        let premise := constr:(kernel E (goal_function "existential_premise" 0)) in
        let grouped := eval pattern sh, inst, base, step, premise in src in
        lazymatch grouped with
        | ?h _ _ _ _ _ => exact h
        end).

Definition routed_frame E pick child fp ip order (args : list rv) :=
  match args with
  | [a; b; c; d; e; f; g] =>
      routed_calls E pick child fp ip
        (walk_target E order (substitution_function "shift" 1))
        (walk_target E order (substitution_function "instantiate" 1))
        (premise_target E order (goal_function "induction_base" 0))
        (premise_target E order (goal_function "induction_step" 0))
        (premise_target E order (goal_function "existential_premise" 0)) a b c d e f g
  | _ => undefined
  end.

Lemma recover_open_frame : forall E pick child fp ip,
  routed_frame E pick child fp ip None = open_frame E pick child fp ip.
Proof.
  intros. unfold routed_frame, routed_calls, open_frame, walk_target, premise_target. cbv beta. reflexivity.
Qed.

Ltac enter_routed_frame :=
  lazymatch goal with
  | |- wp (routed_frame ?E ?pick ?child ?fp ?ip ?order ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [routed_frame routed_calls]
      in (routed_frame E pick child fp ip order args) in
    let sh := constr:(substitution_function "shift" 1) in
    let inst := constr:(substitution_function "instantiate" 1) in
    let base := constr:(goal_function "induction_base" 0) in
    let step := constr:(goal_function "induction_step" 0) in
    let premise := constr:(goal_function "existential_premise" 0) in
    lazymatch term with context [premise_target E order base _] => idtac end;
    lazymatch term with context [premise_target E order step _] => idtac end;
    lazymatch term with context [premise_target E order premise _] => idtac end;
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
  | |- wp (premise_target _ _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eauto using target_induction_base, target_induction_step, target_existential_premise with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | _ => selected_step
  end.

Ltac routed_go :=
  repeat (repeat (first [routed_step | fstep]); try (split_if; try (exfalso; congruence))).
