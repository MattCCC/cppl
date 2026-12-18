(* kernel/src/float_facts.cpp: the first 26 rows. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity.
From CppL Require Export NativeKernelFloatBasicRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma float_row_predicates : rows_at (fun k => 17 <= k < 26).
Proof. rows_proof. all: first [solve [known_row; row_close] | no_row_at]. Qed.

Lemma float_row_at_low : rows_at (fun k => k < 26).
Proof.
  intros refuse a b k F M n L B A1 A2 K.
  destruct (Nat.lt_ge_cases k 17); [apply float_row_arithmetic | apply float_row_predicates]; try assumption; lia.
Qed.
