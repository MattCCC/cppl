(* Schedule the normalizer and the operation on literal bits
   independently. Keep the parameter copies, moves and all exits
   of the captured function. *)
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
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelFloatSchedule
  NativeKernelRoundingPrimitives NativeKernelRoundingFromInt NativeKernelRoundingFold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Definition rounded_normal_code (E : platform) :
    grouping -> (list rv -> exec rv) -> (list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c => kernel_body E (kernel E) primitive_float [a;b;c]) in
        let body := eval residual in src in
        let fold := constr:(kernel E literal_fold) in
        let from_int := constr:(kernel E round_int_id) in
        let lifted := eval pattern (@among rv), fold, from_int in body in
        lazymatch lifted with ?f _ _ _ => exact f end).

Definition rounded_normal outside inside rounding E :=
  rounded_normal_code E (table_group outside) (rounding_fold inside rounding E)
    (int_with_rounding rounding E).

Theorem rounded_normal_source : forall E a b c,
  rounded_normal_code E (@among rv) (kernel E literal_fold) (kernel E round_int_id) a b c =
    kernel_body E (kernel E) primitive_float [a;b;c].
Proof. intros. reflexivity. Qed.

Definition normalizes_rounded (outside inside rounding : selection) (o : fop) (T : ty) (ts : list term) : Prop := forall refuse a b g p N n,
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' (VVec (RClass C_Term) [])) N in
  wp (rounded_normal outside inside rounding refuse a b (RMove (at_cell p)))
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => (if annotation_refused refuse n b T then t = State N (S (S n)) else after t) /\
                only_allocation e) (State N n).

Ltac enter_rounded_normal :=
  lazymatch goal with
  | |- wp (rounded_normal ?out ?ins ?rounding ?E ?a ?b ?c) ?Q ?X ?s =>
      let body := eval lazy beta iota zeta delta [rounded_normal rounded_normal_code table_group] in
          (rounded_normal out ins rounding E a b c) in
      lazymatch body with
      | context [rounding_fold ins rounding E] =>
          lazymatch body with context [int_with_rounding rounding E] =>
          lazymatch body with context [selected out _ _] => change (wp body Q X s) end end
      end
  end.

Ltac rounded_fold_call :=
  lazymatch goal with
  | |- wp (rounding_fold _ _ _ _) _ _ _ =>
      eapply wp_pure;
      [eapply fold_with_rounding; solve [eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros]
  end.

Ltac rounded_term_step := first [rounded_fold_call | rounded_primitive_call | literal_selection | term_step | progress cbn [spent]].
Ltac rounded_run := repeat (repeat rounded_term_step; try (split_if; try excluded)).
Ltac rounded_parameters :=
  enter_rounded_normal; inline (here "fail" 0);
  repeat first [take_annotation | rounded_term_step].

Ltac rounded_normalize :=
  rounded_parameters; inline_terms; rounded_run;
  try solve [normalized_error | normalized_raised];
  repeat (unstick; rounded_run; try solve [normalized_error | normalized_raised]);
  normalized_good.

Ltac rounded_each T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad;
  destruct T as [w s|i us|U k|G]; abstract rounded_normalize.

Theorem negate_rounded : forall out ins rnd T t, normalizes_rounded out ins rnd FNeg T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.
