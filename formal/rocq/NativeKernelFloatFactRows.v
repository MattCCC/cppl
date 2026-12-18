(* kernel/src/float_facts.cpp: the rows at one float type. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity NativeKernelFloatFactCases
  NativeKernelFloatMonotoneRows NativeKernelFloatOrderRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

Lemma float_row_relations : rows_at (fun k => 26 <= k < 37).
Proof. rows_proof. all: first [solve [known_row; row_close] | no_row_at]. Qed.

Lemma float_row_at_high : rows_at (fun k => 26 <= k < 50).
Proof.
  intros refuse a b k F M n L B A1 A2 K.
  destruct (Nat.lt_ge_cases k 37); [apply float_row_relations | apply float_row_monotone]; try assumption; lia.
Qed.

Lemma float_row_at_spec : forall refuse a b k F M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (kernel refuse (floats "float_row_at" 0) [a; b]) M n (fitting_row (float_row k [TFloat F])) only_allocation.
Proof.
  intros refuse a b k F M n B A1 A2 K.
  destruct (Nat.lt_ge_cases k 26) as [L|L]; [apply float_row_at_low; assumption|].
  destruct (Nat.lt_ge_cases k 50); [apply float_row_at_high | apply float_row_at_comparisons]; auto.
Qed.
#[export] Hint Resolve float_row_at_spec : kernel_specs.
