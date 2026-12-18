From Stdlib Require Import String List Bool Arith.
From CppL Require Import NativeKernelTableSites NativeKernelLiteralOrder NativeKernelDivisionOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition numeric_groups :=
  let f := in_builder literal_fold in
  let d := in_builder (op_at "divide") in
  let r := in_builder (op_at "remainder") in
  (length f, length d, length r, forallb role_test (f ++ d ++ r)).

Example numeric_sites : numeric_groups = (9, 1, 1, true).
Proof. vm_compute. reflexivity. Qed.
