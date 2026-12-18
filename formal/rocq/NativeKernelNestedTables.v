From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedPredicates NativeKernelNestedQuotient
  NativeKernelNestedMono0 NativeKernelNestedMono1 NativeKernelNestedMono2
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The same selection reaches the builder and every nested helper.
   Its decision at each group may depend on the current state. *)
Definition routes : list route := [
  branch link_all2; branch link_all3; branch link_fin;
  leaf float_implies_body; leaf float_all1_body; branch link_fle;
  branch link_flt; leaf float_f1_body; leaf float_f2_body;
  leaf float_is1_body; leaf float_is0_body; leaf int_implies_body;
  leaf int_is1_body; leaf int_is0_body; leaf int_all2_body;
  branch link_int_all3; branch link_quotient_product_fits; branch link_toward_zero;
  branch link_antitone; branch link_negation_keeps; branch link_nan_operand;
  branch link_finite_not_nan; branch link_mono].

Example all_routes :
  map fst routes = nested_ids /\ List.length (nodup Pos.eq_dec nested_ids) = 23.
Proof. vm_compute. split; reflexivity. Qed.

Ltac table_links source :=
  let t := eval unfold source in source in
  let linked := eval pattern kernel in t in
  lazymatch linked with ?f _ => exact f end.

Definition float_links : dispatch -> grouping -> platform -> rv -> rv -> exec rv :=
  ltac:(table_links float_table).
Definition conversion_links : dispatch -> grouping -> platform -> rv -> rv -> rv -> exec rv :=
  ltac:(table_links conversion_table).
Definition int_links : dispatch -> grouping -> platform -> rv -> rv -> exec rv :=
  ltac:(table_links integer_table).

Lemma same_tables :
  float_links kernel = float_table /\
  conversion_links kernel = conversion_table /\
  int_links kernel = integer_table.
Proof. repeat split; reflexivity. Qed.

Definition nested_at pick := float_links (resolve_helpers routes pick) (table_group pick).
Definition nested_from pick := conversion_links (resolve_helpers routes pick) (table_group pick).
Definition nested_int pick := int_links (resolve_helpers routes pick) (table_group pick).

Ltac enter_builder :=
  lazymatch goal with
  | |- pure ?fn ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta
      [nested_at nested_from nested_int float_links conversion_links int_links resolve_helpers
       routes leaf branch existsb nested_ids Pos.eqb orb table_group] in fn in
    lazymatch body with context [selected _ _ _] =>
      lazymatch body with context [helper_call _ _ _ _] => change (pure body M n P X) end
    end
  end.

Ltac builder_steps :=
  repeat (repeat (first [nested_call | enter_nested | selected_row_step | fact_step]);
          try (split_if; try excluded)).

Definition nested_rows (within : nat -> Prop) : Prop := forall pick refuse a b k F M n,
  within k -> below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (nested_at pick refuse a b) M n (fitting_row (float_row k [TFloat F])) only_allocation.

Ltac nested_rows_proof :=
  intros pick refuse a b k F M n In B A1 A2 K; cbv beta in In; numerals;
  enter_builder; inline (type_header "Type::floating" 0); inline_props;
  named_consts; unfold pure; builder_steps;
  first [solve [known_row; row_close] | no_row_at].
