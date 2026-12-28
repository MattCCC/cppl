From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair.
From CppL Require NativeKernelDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition float_f1_body : helper (floats "f1" 0) 3 := ltac:(capture_helper).
Definition float_f2_body : helper (floats "f2" 0) 4 := ltac:(capture_helper).

(* The moved units in f1 and f2 use the platform's indexed order. No
   independently selected raw group is left to replace in either body. *)
Local Lemma direct_helper : forall i arity (h : helper i arity) pick E args M n P X,
  List.length args = arity ->
  helper_call h pick E args = grouped_body h (@among rv) E args ->
  pure (kernel E i args) M n P X -> pure (helper_call h pick E args) M n P X.
Proof.
  intros * Count Same [o [[b Done] Post]]. rewrite Same, as_captured by exact Count.
  exists o. split; [|exact Post]. exists (S b). intros [|d] Bound; [lia|].
  specialize (Done (S d) ltac:(lia)). unfold kernel in Done. cbn [kernel_at] in Done.
  pose proof (NativeKernelDepth.kernel_body_follows E (fun _ => True)
    (fun _ _ _ _ _ => I) (fun _ _ => I) (S d) (S d) (kernel_at E d) (kernel E) i args (le_n _)
    (fun j xs s => NativeKernelDepth.kernel_at_follows E (fun _ => True)
       (fun _ _ _ _ _ => I) (fun _ _ => I) (S d) (S d) (le_n _) d (S d) j xs (le_S _ _ (le_n d)) s)
    (State M n)) as F.
  rewrite Done in F. destruct o; [exact F|exact (proj1 F)|exact F|exact F].
Qed.

Lemma selected_float_f1 : forall pick refuse a b c o F x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> term_fits x ->
  pure (helper_call float_f1_body pick refuse [a; b; c]) M n (yields (enc_of_term (FloatFacts.f1 o F x))) only_allocation.
Proof.
  intros pick refuse a b c o F x M n B A1 A2 A3 X.
  apply direct_helper; [reflexivity|reflexivity|exact (float_f1_spec refuse a b c o F x M n B A1 A2 A3 X)].
Qed.

Lemma selected_float_f2 : forall pick refuse a b c d o F x y M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (helper_call float_f2_body pick refuse [a; b; c; d]) M n (yields (enc_of_term (FloatFacts.f2 o F x y))) only_allocation.
Proof.
  intros pick refuse a b c d o F x y M n B A1 A2 A3 A4 X Y.
  apply direct_helper; [reflexivity|reflexivity|exact (float_f2_spec refuse a b c d o F x y M n B A1 A2 A3 A4 X Y)].
Qed.
