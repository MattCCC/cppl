(* kernel/src/float_facts.cpp: the rows at one float type. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

(* The rows with a number below 26, and the others. *)
Definition rows_at (within : nat -> Prop) : Prop := forall refuse a b k F M n,
  within k -> below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (kernel refuse (floats "float_row_at" 0) [a; b]) M n (fitting_row (float_row k [TFloat F])) only_allocation.
Ltac rows_proof :=
  intros refuse a b k F M n In B A1 A2 K; cbv beta in In; numerals; enter;
  inline (type_header "Type::floating" 0); inline_props;
  inline (floats "all1" 0); inline (floats "all2" 0); inline (floats "all3" 0); inline (floats "implies" 0);
  named_consts; unfold pure; fact_run.
(* A number without a row. *)
Ltac no_row_at :=
  leave; match goal with |- fitting_row (float_row ?k _) _ =>
    let L := fresh in destruct (Nat.lt_ge_cases k 51) as [L|L];
    [ enumerate k 51 ltac:(first [contradicted | split; [reflexivity | exact Logic.I]]) ltac:(exfalso; lia)
    | rewrite float_row_beyond by (unfold float_rows; lia); split; [reflexivity | exact Logic.I] ] end.
Lemma float_row_at_low : rows_at (fun k => k < 26).
Proof. rows_proof. all: first [solve [known_row; row_close] | no_row_at]. Qed.
Lemma float_row_at_high : rows_at (fun k => 26 <= k).
Proof. rows_proof. all: first [solve [known_row; row_close] | no_row_at]. Qed.
Lemma float_row_at_spec : forall refuse a b k F M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (kernel refuse (floats "float_row_at" 0) [a; b]) M n (fitting_row (float_row k [TFloat F])) only_allocation.
Proof.
  intros refuse a b k F M n B A1 A2 K.
  destruct (Nat.lt_ge_cases k 26) as [L|L]; [apply float_row_at_low | apply float_row_at_high]; assumption.
Qed.
#[export] Hint Resolve float_row_at_spec : kernel_specs.
