(* The two selectors are functions of the remaining depth. They can
   choose different orders for each operation and the literal fold
   it invokes. Integer operations retain their original semantics. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelNormalizerComposite NativeKernelNormalizerFrames NativeKernelNormalizerWrapper
  NativeKernelFloatAllOrders NativeKernelPrimitive NativeKernelNumericResults NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition float_orders (out ins : nat -> selection) j := floating_dispatch (out j) (ins j).
Definition selected_normalize out ins := normalize_call
  (fun E => live_normalizer E (fun _ => kernel) (float_orders out ins)).

Lemma scheduled_floats : forall out ins j, float_dispatch_ok (float_orders out ins j).
Proof.
  intros out ins j E a b o T ts. revert E a b.
  exact (dispatch_contract (out j) (ins j) o T ts).
Qed.

Theorem scheduled_normalization : forall out ins,
  normalization_api (selected_normalize out ins).
Proof.
  intros out ins. apply normalize_with_depth.
  - intros. exact normalize_primitive_refines_proof.
  - apply scheduled_floats.
Qed.

Definition normalized_result v :=
  RVal (VExp (RClass C_Term) (RClass C_CoreError) true v).

Section Outputs.
Variables (E : platform) (a b c : rv) (ds : list definition) (t : term)
  (L : core_limits) (M : heap) (n : nat).
Hypotheses (B : below n M) (Context : context_at M a ds)
  (Term : gives M b (enc_of_term t)) (Fits : term_fits t) (Limits : limits_at M c L).

Theorem normal_output : forall api s v,
  normalization_api api ->
  ends (api E [a;b;c]) (State M n) (Returned s (normalized_result v)) ->
  memory s = M /\ n <= next s /\
  v = enc_of_term (norm (signature_of ds) (body_of ds) (S (max_term_depth L)) t).
Proof using B Context Term Fits Limits.
  intros api s v Valid End.
  destruct (normal_answer _ _ _ _ _ _ (Valid E a b c ds t L M n B Context Term Fits Limits) End)
    as (Store & Time & [(u & Eq & _ & Value)|(e & Eq & _)]).
  - subst u. split; [exact Store|]. split; [exact Time|]. now injection Eq.
  - discriminate.
Qed.

Theorem scheduled_output_agrees : forall out ins p q s u v w,
  ends (selected_normalize out ins E [a;b;c]) (State M n) (Returned s (normalized_result v)) ->
  ends (selected_normalize p q E [a;b;c]) (State M n) (Returned u (normalized_result w)) ->
  v = w /\ memory s = memory u.
Proof using B Context Term Fits Limits.
  intros * Left Right.
  destruct (normal_output _ _ _ (scheduled_normalization out ins) Left) as [A [_ V]].
  destruct (normal_output _ _ _ (scheduled_normalization p q) Right) as [D [_ W]].
  now rewrite A, D, V, W.
Qed.
End Outputs.
