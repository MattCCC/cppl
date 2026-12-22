From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder NativeKernelFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Definition conversion_table :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    platform -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun E a b c => kernel_body E (kernel E) (floats "float_row_from" 0) [a; b; c]) in
        let body := eval residual in src in
        let grouped := eval pattern (@among rv) in body in
        lazymatch grouped with
        | ?h _ => exact h
        end).

Lemma original_conversion_table : forall E a b c,
  conversion_table (@among rv) E a b c =
    kernel_body E (kernel E) (floats "float_row_from" 0) [a; b; c].
Proof.
  intros E a b c.
  let t := eval unfold conversion_table in (conversion_table (@among rv) E a b c) in
  let t := eval cbv beta in t in exact (@eq_refl _ t).
Qed.

Theorem chosen_float_from : forall pick refuse a b c k F w s M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> gives M (RLoc c) (V_int w s) -> fits_index k -> fits_width w ->
  pure (conversion_table (table_group pick) refuse a b (RLoc c)) M n
    (fitting_row (float_row k [TFloat F; TInt w s])) only_allocation.
Proof.
  intros pick refuse a b c k F w s M n B A1 A2 A3 K W. references. pose proof (prec_range F). numerals. unfold conversion_table. cbv beta iota zeta delta [table_group]. inline_terms. inline_props.
  inline (floats "is1" 0). inline (floats "implies" 0).
  named_consts. unfold pure. selected_facts.
  all: cbn [spent]; selected_facts.
  all: try (known_row; row_close).
  all: leave; rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I].
Qed.
