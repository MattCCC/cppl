From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

(* The operand vector and annotation are read through the two
   reference parameters of the captured function. In particular
   every indexed read is justified by words, arity and the actual
   vector. Indexing elsewhere can insert into an OrderedTable. *)
Abbreviation literal_fold := ltac:(function_number "kernel/src/float_terms.cpp" "fold" 0) (only parsing).
Definition literal_fold_body : helper literal_fold 4 := ltac:(capture_helper).

Lemma captured_fold : forall E a b c d,
  grouped_body literal_fold_body (@among rv) E [a;b;c;d] =
    kernel_body E (kernel E) literal_fold [a;b;c;d].
Proof. intros. apply as_captured. reflexivity. Qed.

(* A subscript yields a place whose generation is learned when the
   vector is read. Keep both evaluation branches until that read. *)
Ltac literal_selection :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      first [apply selected_single;
               [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
            | apply insert_first | apply selected_branches]
  | _ => choose_helper
  end.
Ltac selected_terms :=
  repeat (repeat (first [literal_selection | term_step]); try (split_if; try excluded)).

Theorem selected_fold : forall pick refuse a b c d o T F vs xs M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M (RLoc b) (enc_ty T) -> ty_fits T ->
  gives M (RLoc c) (VVec (RInt (KU 64)) vs) -> words vs = Some xs -> gives M d (V_fmt F) -> foldable o T F xs ->
  pure (helper_call literal_fold_body pick refuse [a; RLoc b; RLoc c; d]) M n
    (term_result (nfprim o T (map (FLit F) xs))) only_allocation.
Proof.
  intros pick refuse a b c d o T F vs xs M n B A1 A2 Ty A3 Ws A4 [Cs Sh]. references.
  apply words_map in Ws. subst vs.
  destruct o; destruct T as [w s|i us|U k|G]; destruct xs as [|x [|y [|z xs]]]; simpl in Sh; try contradiction.
  all: repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  all: try subst G; operand_ranges.
  all: unfold nfprim; cbn [map flit_bits fold1 fold2 order2].
  all: enter_helper; inline_terms; inline (here "beyond_bound" 0); inline (here "fail" 0); unfold pure; selected_terms.
  all: cbn [spent]; selected_terms.
  all: folded_value.
Qed.
