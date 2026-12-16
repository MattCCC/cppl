(* The kernel's `check`, run from its C++ source, on every row of the two fact
   tables (FactRows.v): it ends with the verdict of the model. *)
From Stdlib Require Import List Bool.
From CppL Require Import Syntax Checker Certificate NativeKernelEncoding KernelEntry FactRows SemanticVerdicts.
Import ListNotations.

Definition says (row : prop * evid certificate * bool) : bool :=
  let '(P, e, accepted) := row in
  match source_verdict P e with Publishes _ => accepted | Refuses => negb accepted | NoVerdict => false end.
(* diagnose: Eval vm_compute in (List.length fact_rows, firstn 3 (filter (fun row => negb (says row)) fact_rows)). *)
Theorem holds_every_fact_row : forallb says fact_rows = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Print Assumptions holds_every_fact_row.
Print Assumptions every_fact_is_covered.
