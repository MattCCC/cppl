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
  NativeKernelLiteralOrder NativeKernelFloatNormal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Abbreviation primitive_float := ltac:(function_number "kernel/src/float_terms.cpp"
  "normalize_float_primitive" 0) (only parsing).

Definition normalize_code (E : platform) :
    grouping -> (list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c => kernel_body E (kernel E) primitive_float [a;b;c]) in
        let body := eval residual in src in
        let fold := constr:(kernel E literal_fold) in
        let lifted := eval pattern (@among rv), fold in body in
        lazymatch lifted with ?f _ _ => exact f end).

Definition normalize_with outside inside E :=
  normalize_code E (table_group outside) (helper_call literal_fold_body inside E).

Theorem normalize_source : forall E a b c,
  normalize_code E (@among rv) (kernel E literal_fold) a b c =
    kernel_body E (kernel E) primitive_float [a;b;c].
Proof. reflexivity. Qed.

Definition normalizes_with (outside inside : selection) (o : fop) (T : ty) (ts : list term) : Prop := forall refuse a b g p N n,
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' (VVec (RClass C_Term) [])) N in
  wp (normalize_with outside inside refuse a b (RMove (at_cell p)))
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => (if annotation_refused refuse n b T then t = State N (S (S n)) else after t) /\
                only_allocation e) (State N n).

Ltac enter_normalizer :=
  lazymatch goal with
  | |- wp (normalize_with ?out ?ins ?E ?a ?b ?c) ?Q ?X ?s =>
      let body := eval lazy beta iota zeta delta [normalize_with normalize_code table_group] in
          (normalize_with out ins E a b c) in
      lazymatch body with
      | context [helper_call literal_fold_body ins E] =>
          lazymatch body with context [selected out _ _] => change (wp body Q X s) end
      end
  end.

Ltac selected_literal_call :=
  lazymatch goal with
  | |- wp (helper_call literal_fold_body _ _ _) _ _ _ =>
      eapply wp_pure;
      [eapply selected_fold; solve [eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros]
  end.

Ltac scheduled_term_step := first [selected_literal_call | literal_selection | term_step | progress cbn [spent]].
Ltac scheduled_run := repeat (repeat scheduled_term_step; try (split_if; try excluded)).
Ltac scheduled_parameters :=
  enter_normalizer; inline (here "fail" 0);
  repeat first [take_annotation | scheduled_term_step].

Ltac scheduled_normalize :=
  scheduled_parameters; inline_terms; scheduled_run;
  try solve [normalized_error | normalized_raised];
  repeat (unstick; scheduled_run; try solve [normalized_error | normalized_raised]);
  normalized_good.

Ltac scheduled_each T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad;
  destruct T as [w s|i us|U k|G]; abstract scheduled_normalize.

Theorem negate_with_orders : forall out ins T t, normalizes_with out ins FNeg T [t].
Proof. intros out ins T t. scheduled_each T. Qed.
