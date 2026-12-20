(* The term and factor comparators call compare_lists only after
   equal prefixes. Extract the actual calls and keep all the earlier
   branches, including copies, allocation failures and unwinding. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder NativeKernelArithmetic NativeKernelDescriptions NativeKernelNumericResults
  NativeKernelComparison NativeKernelListOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.



Definition list_comparator (call : list rv -> exec rv) := forall a b ts us M n,
  below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) ->
  every term_fits ts -> every term_fits us -> fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (call [a;b]) M n (yields (VOrder (lcmp ts us))) only_allocation.

Definition term_comparator (call : list rv -> exec rv) := forall a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (call [a;b]) M n (yields (VOrder (tcmp t u))) only_allocation.

Definition factor_comparator (call : list rv -> exec rv) := forall k k' M n,
  below n M -> every term_fits k -> every term_fits k' -> fits_size (List.length k) -> fits_size (List.length k') ->
  pure (call [RVal (VObj C_FactorOrder []); RVal (enc_factors k); RVal (enc_factors k')]) M n
    (yields (VBool (flt k k'))) only_allocation.

Ltac extract_lists E src :=
  let body := eval residual in src in
  let sub := constr:(kernel E (arith_id "compare_lists")) in
  let lifted := eval pattern sub in body in
  lazymatch lifted with ?f _ => exact f end.

Definition term_order_code (E : platform) :
    (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b =>
          kernel_body E (kernel E) (arith_id "compare") [a;b]) in extract_lists E src).

Definition factor_order_code (E : platform) :
    (list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a b =>
          kernel_body E (kernel E) (arith_id "FactorOrder::operator()") [p;a;b]) in extract_lists E src).

Definition order_terms E call (args : list rv) :=
  match args with [a;b] => term_order_code E call a b | _ => undefined end.
Definition order_factors E call (args : list rv) :=
  match args with [p;a;b] => factor_order_code E call p a b | _ => undefined end.

Lemma original_terms : forall E a b,
  order_terms E (kernel E (arith_id "compare_lists")) [a;b] =
  kernel_body E (kernel E) (arith_id "compare") [a;b].
Proof. reflexivity. Qed.

Lemma original_factors : forall E p a b,
  order_factors E (kernel E (arith_id "compare_lists")) [p;a;b] =
  kernel_body E (kernel E) (arith_id "FactorOrder::operator()") [p;a;b].
Proof. reflexivity. Qed.

Ltac enter_order call :=
  lazymatch goal with
  | |- pure ?m ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta
        [order_terms order_factors term_order_code factor_order_code] in m in
      lazymatch body with context [call _] => change (pure body M n P X) end
  end.

Ltac take_comparison call contract :=
  lazymatch goal with
  | |- wp (call [_;_]) _ _ _ =>
      eapply wp_pure;
      [eapply contract; solve [eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros]
  end.

Ltac order_run call contract := run'; repeat (take_comparison call contract; run').

#[local] Hint Resolve describe_type_spec compare_types_spec : kernel_specs.
#[local] Hint Extern 2 (every _ _) => fits_tac : kernel_specs.
#[local] Hint Extern 3 (Z.lt _ _) => cbn [List.length map]; lia : kernel_specs.
(* The arguments of a projection or an element, a list of one or two terms. *)
#[local] Hint Extern 1 (gives _ _ (VVec _ (map enc_of_term ?ts))) =>
  is_evar ts;
  first [ let x := open_constr:(_ : term) in unify ts [x]; cbn [map]; gives_tac
        | let x := open_constr:(_ : term) in let y := open_constr:(_ : term) in unify ts [x; y]; cbn [map]; gives_tac ]
  : kernel_specs.
Theorem term_order_step : forall E call,
  list_comparator call -> term_comparator (order_terms E call).
Proof.
  intros refuse call Lists. unfold list_comparator in Lists.
  intros a b t u M n B A1 A2 Ht Hu. enter_order call. repeat bind. known_bounds.
    destruct t as [i | w s v | d ts | o w s ts | D i x | D x y | Fm bits | o Ty ts];
      destruct u as [i' | w' s' v' | d' us | o' w' s' us | D' i' x' | D' x' y' | Fm' bits' | o' Ty' us].
    all: known_bounds; repeat match goal with
         | o : op |- _ => lazymatch goal with _ : fits_byte (op_number o) |- _ => fail | _ => pose proof (byte_op o) end
         | o : fop |- _ => lazymatch goal with _ : fits_byte (fop_number o) |- _ => fail | _ => pose proof (byte_fop o) end
         | Fm : fmt |- _ => lazymatch goal with _ : fits_byte (fmt_number Fm) |- _ => fail | _ => pose proof (byte_fmt Fm) end
         | s : bool |- _ => lazymatch goal with _ : fits_byte (sign_number s) |- _ => fail | _ => pose proof (byte_sign s) end
         end.
    all: shapes; numerals; order_run call Lists.
    all: close_order.
Qed.

Theorem factor_order_step : forall E call,
  list_comparator call -> factor_comparator (order_factors E call).
Proof.
  intros refuse call Lists. unfold list_comparator in Lists.
  intros k k' M n B K K' L L'. unfold enc_factors in *. numerals. enter_order call.
  order_run call Lists.
  all: leave; unfold yields, flt; rewrite ?length_map in *; booleans.
Qed.

Lemma direct_list_order : forall pick E, list_comparator (helper_call list_compare_body pick E).
Proof. exact selected_list_compare. Qed.
