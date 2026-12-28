From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelRoundingWords NativeKernelLiteralOrder NativeKernelRoundingPrimitives NativeKernelRoundingAdd NativeKernelRoundingSubtract
  NativeKernelRoundingMultiply NativeKernelRoundingDivide NativeKernelRoundingCast NativeKernelRoundingFromInt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

(* Route every rounded primitive in the literal fold through the same
   selected round_cell operand policy. Keep the enclosing policy independent. *)
Definition rounding_fold_code (E : platform) :
    grouping -> (list rv -> exec rv) -> (list rv -> exec rv) ->
    (list rv -> exec rv) -> (list rv -> exec rv) -> (list rv -> exec rv) ->
    rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d => kernel_body E (kernel E) literal_fold [a;b;c;d]) in
        let body := eval residual in src in
        let add := constr:(kernel E round_add_id) in
        let sub := constr:(kernel E round_sub_id) in
        let mul := constr:(kernel E round_mul_id) in
        let div := constr:(kernel E round_div_id) in
        let cast := constr:(kernel E round_cast_id) in
        let lifted := eval pattern (@among rv), add, sub, mul, div, cast in body in
        lazymatch lifted with ?f _ _ _ _ _ _ => exact f end).

Lemma original_rounding_fold : forall E a b c d,
  rounding_fold_code E (@among rv) (kernel E round_add_id) (kernel E round_sub_id)
    (kernel E round_mul_id) (kernel E round_div_id) (kernel E round_cast_id) a b c d =
  kernel_body E (kernel E) literal_fold [a;b;c;d].
Proof. intros. reflexivity. Qed.

Definition rounding_fold pick rounding E (args : list rv) :=
  match args with
  | [a;b;c;d] => rounding_fold_code E (table_group pick)
      (add_with_rounding rounding E) (sub_with_rounding rounding E)
      (mul_with_rounding rounding E) (div_with_rounding rounding E)
      (cast_with_rounding rounding E) a b c d
  | _ => undefined
  end.

Ltac enter_rounding_fold :=
  lazymatch goal with
  | |- pure (rounding_fold ?pick ?r ?E ?args) ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta [rounding_fold rounding_fold_code table_group]
        in (rounding_fold pick r E args) in
      lazymatch body with
      | context [selected pick _ _] =>
        lazymatch body with context [add_with_rounding r E] =>
        lazymatch body with context [sub_with_rounding r E] =>
        lazymatch body with context [mul_with_rounding r E] =>
        lazymatch body with context [div_with_rounding r E] =>
        lazymatch body with context [cast_with_rounding r E] =>
        change (pure body M n P X)
        end end end end end
      end
  end.

Ltac rounded_primitive_call :=
  lazymatch goal with
  | |- wp (int_with_rounding _ _ ?args) _ _ _ =>
      match args with context [V_wide ((?x + ?b) mod ?m - ?b)%Z] =>
        rewrite (Z.mod_small (x + b) m) by
          (try rewrite representable_twrap by assumption; unfold fits_wide in *; numerals; lia);
        rewrite Z.add_simpl_r
      end
  | _ => fail
  end + lazymatch goal with
  | |- wp (?op _ _ _) _ _ _ =>
      let sp := lazymatch op with
      | add_with_rounding => constr:(rounded_kadd_word)
      | sub_with_rounding => constr:(rounded_ksub_word)
      | mul_with_rounding => constr:(rounded_kmul_word)
      | div_with_rounding => constr:(rounded_kdiv_word)
      | cast_with_rounding => constr:(rounded_kconvert_word)
      | int_with_rounding => constr:(rounded_kof_int_word)
      end in
      eapply wp_pure;
      [solve [eapply sp; eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]
  end.

Ltac rounded_terms :=
  repeat (repeat (first [rounded_primitive_call | literal_selection | term_step | progress cbn [spent]]); try (split_if; try excluded)).

Theorem fold_with_rounding : forall pick rounding refuse a b c d o T F vs xs M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M (RLoc b) (enc_ty T) -> ty_fits T ->
  gives M (RLoc c) (VVec (RInt (KU 64)) vs) -> words vs = Some xs -> gives M d (V_fmt F) -> foldable o T F xs ->
  pure (rounding_fold pick rounding refuse [a; RLoc b; RLoc c; d]) M n
    (term_result (nfprim o T (map (FLit F) xs))) only_allocation.
Proof.
  intros pick rounding refuse a b c d o T F vs xs M n B A1 A2 Ty A3 Ws A4 [Cs Sh]. references.
  apply words_map in Ws. subst vs.
  destruct o; destruct T as [w s|i us|U k|G]; destruct xs as [|x [|y [|z xs]]]; simpl in Sh; try contradiction.
  all: repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  all: try subst G; operand_ranges.
  all: unfold nfprim; cbn [map flit_bits fold1 fold2 order2].
  all: enter_rounding_fold; inline_terms; inline (here "beyond_bound" 0); inline (here "fail" 0); unfold pure; rounded_terms.
  all: folded_value.
Qed.
