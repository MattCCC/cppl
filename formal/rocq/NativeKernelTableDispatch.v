(* Follow the public float table dispatch, including unsupported
   types, arities and row indices, with both row builders replaced. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder NativeKernelFacts NativeKernelTableSelections NativeKernelConversionOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Definition float_dispatch (E : platform) :
    (list rv -> exec rv) -> (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b =>
          kernel_body E (kernel E) (floats "float_row" 0) [a; b]) in
        let body := eval residual in src in
        let unary := constr:(kernel E (floats "float_row_at" 0)) in
        let pair := constr:(kernel E (floats "float_row_from" 0)) in
        let grouped := eval pattern unary, pair in body in
        lazymatch grouped with
        | ?h _ _ => exact h
        end).

Lemma original_dispatch : forall E a b,
  float_dispatch E (kernel E (floats "float_row_at" 0)) (kernel E (floats "float_row_from" 0)) a b =
    kernel_body E (kernel E) (floats "float_row" 0) [a; b].
Proof.
  intros E a b.
  lazymatch goal with |- ?x = _ =>
    let t := eval unfold float_dispatch in x in
    let t := eval cbv beta in t in exact (@eq_refl _ t)
  end.
Qed.

Definition chosen_table pick E :=
  float_dispatch E
    (fun rs => match rs with [a; b] => float_table (table_group pick) E a b | _ => undefined end)
    (fun rs => match rs with [a; b; c] => conversion_table (table_group pick) E a b c | _ => undefined end).

Ltac call_selected_table :=
  lazymatch goal with
  | |- wp (float_table _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using chosen_float_at with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
  | |- wp (conversion_table _ _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using chosen_float_from with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
  end.

Ltac enter_dispatch :=
  lazymatch goal with
  | |- pure ?fn ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [chosen_table float_dispatch] in fn in
    lazymatch body with context [float_table _ _ _ _] =>
      lazymatch body with context [conversion_table _ _ _ _ _] => change (pure body M n P X) end end
  end;
  repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

Theorem chosen_float_row : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (chosen_table pick refuse a b) M n (fitting_row (float_row k ts)) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|[w s|i us|U x|F] [|[w' s'|i' us'|U' x'|F'] [|T'' ts]]]; cbn [every] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; widths;
    enter_dispatch; named_consts; unfold pure;
    repeat (repeat (first [call_selected_table | fact_step]); try (split_if; try excluded)).
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: leave; first
    [ split; [reflexivity | assumption]
    | rewrite float_row_not_float by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_long; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I]
    | known_row; split; [reflexivity | exact Logic.I]
    | exfalso; destruct F; cbn [fmt_number] in *; lia ].
Qed.
