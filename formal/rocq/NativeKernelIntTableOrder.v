From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder NativeKernelIntFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Definition integer_table :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    platform -> rv -> rv -> exec rv :=
  ltac:(abstract_rows (ints "int_row" 0)).

Lemma original_integer_table : forall E a b,
  integer_table (@among rv) E a b =
    kernel_body E (kernel E) (ints "int_row" 0) [a; b].
Proof.
  intros E a b.
  let t := eval unfold integer_table in (integer_table (@among rv) E a b) in
  let t := eval cbv beta in t in exact (@eq_refl _ t).
Qed.

Ltac enter_integer_table :=
  lazymatch goal with
  | |- pure ?fn ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [integer_table table_group] in fn in
    lazymatch body with context [selected _ _ _] => change (pure body M n P X) end
  end;
  repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

Theorem chosen_int_row : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (integer_table (table_group pick) refuse a b) M n (fitting_row (int_row k ts)) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|T ts]; [|cbn [every] in W; destruct W as [WT W]].
  2: destruct T as [w [|]|i us|U x|F]; destruct ts as [|T' ts].
  all: try match goal with WT : ty_fits (TInt ?w ?s) |- _ =>
         pose proof WT as Ww; cbn [ty_fits] in Ww; pose proof (value_bounds w (sign_number s)) end.
  all: enter_integer_table; inline_props; named_consts; unfold pure; selected_facts.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: int_conditions.
  all: try solve [leave; rewrite int_row_unsupported by assumption; split; [reflexivity | exact Logic.I]].
  all: try solve [known_row; row_close].
  all: leave; enumerate k 10 ltac:(first [contradicted | split; [reflexivity | exact Logic.I] |
      cbn [int_row]; row_conditions; split; [reflexivity | exact Logic.I] | exfalso; lia])
    ltac:(split; [reflexivity | exact Logic.I]).
Qed.
