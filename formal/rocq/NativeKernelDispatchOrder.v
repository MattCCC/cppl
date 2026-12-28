(* Choose orders in the dispatcher itself as well as both row builders. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeKernelTableDispatch
  NativeKernelFacts NativeKernelTableSelections NativeKernelConversionOrder NativeCxxOperandPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition grouped_dispatch : grouping -> platform ->
    (list rv -> exec rv) -> (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := eval unfold float_dispatch in float_dispatch in
        let grouped := eval pattern (@among rv) in src in
        lazymatch grouped with
        | ?h _ => exact h
        end).

Lemma original_dispatch_groups : grouped_dispatch (@among rv) = float_dispatch.
Proof. reflexivity. Qed.

Definition dispatcher_selection pick E :=
  grouped_dispatch (table_group pick) E
    (fun rs => match rs with [a; b] => float_table (table_group pick) E a b | _ => undefined end)
    (fun rs => match rs with [a; b; c] => conversion_table (table_group pick) E a b c | _ => undefined end).

Ltac enter_table_selection :=
  lazymatch goal with
  | |- pure ?fn ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [dispatcher_selection grouped_dispatch table_group] in fn in
    lazymatch body with context [selected _ _ _] =>
      lazymatch body with context [conversion_table _ _ _ _ _] => change (pure body M n P X) end end
  end;
  repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

(* The row index is now a read and a conversion.  Its two neighbours may
   return a format and a reference, so retain every order of these three. *)
Ltac dispatch_step :=
  lazymatch goal with
  | |- wp (selected _ [Operand _ (chain _ _) _; _; _] _) _ _ _ => apply selected_branches
  | _ => paired_step
  end.

Theorem selected_float_row : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (dispatcher_selection pick refuse a b) M n (fitting_row (float_row k ts)) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|[w s|i us|U x|F] [|[w' s'|i' us'|U' x'|F'] [|T'' ts]]]; cbn [every] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; widths;
    enter_table_selection; named_consts; unfold pure;
    repeat (repeat (first [call_selected_table | dispatch_step | progress cbn [spent]]); try (split_if; try excluded)).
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
