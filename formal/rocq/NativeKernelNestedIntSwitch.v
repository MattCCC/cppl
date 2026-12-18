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
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder NativeKernelNestedTables.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Specialize the dispatch once, before splitting the type list. *)
Definition resolved_int := Eval lazy beta iota zeta delta
  [nested_int int_links resolve_helpers routes leaf branch existsb nested_ids Pos.eqb orb table_group]
  in (fun pick E a b => nested_int pick E a b).

Lemma resolve_int_once : forall pick E a b, nested_int pick E a b = resolved_int pick E a b.
Proof. reflexivity. Qed.

Ltac enter_nested_int :=
  rewrite resolve_int_once; unfold resolved_int; cbv beta;
  repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

(* The signed and unsigned switches use different helpers. At a call
   boundary discharge the helper's contract before continuing. *)
Ltac integer_steps :=
  repeat (repeat lazymatch goal with
    | |- wp (assembled _ _ _ _) _ _ _ => nested_call
    | |- wp (helper_call _ _ _ _) _ _ _ => nested_call
    | _ => first [selected_row_step | fact_step]
    end; try (split_if; try excluded)).

Definition integer_branch (s : bool) := forall pick refuse a b k w M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty [TInt w s]) -> fits_index k ->
  fits_size (List.length [TInt w s]) -> ty_fits (TInt w s) ->
  pure (nested_int pick refuse a b) M n (fitting_row (int_row k [TInt w s])) only_allocation.

Ltac integer_branch_proof :=
  intros pick refuse a b k w M n B A Sh K S WT; numerals;
  pose proof WT as Ww; cbn [ty_fits] in Ww;
  lazymatch type of WT with ty_fits (TInt _ ?s) => pose proof (value_bounds w (sign_number s)) end;
  enter_nested_int; inline_props; named_consts; unfold pure; integer_steps;
  try solve [unfold fits_size in *; cbn [List.length] in *; lia];
  int_conditions;
  try solve [leave; rewrite int_row_unsupported by assumption; split; [reflexivity | exact Logic.I]];
  try solve [known_row; row_close];
  leave; enumerate k 10 ltac:(first [contradicted | split; [reflexivity | exact Logic.I] |
      cbn [int_row]; row_conditions; split; [reflexivity | exact Logic.I] | exfalso; lia])
    ltac:(split; [reflexivity | exact Logic.I]).
