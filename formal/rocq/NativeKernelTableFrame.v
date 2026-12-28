(* Both table calls come from the actual checker body. Keep distinct
   order selections for the checker and for the table expressions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelChildDrive NativeKernelSelectedRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition frame_with_tables (E : platform) (pick : selection) :
    (list rv -> exec rv) -> (list rv -> exec rv) ->
    rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [reordered_guard execution_of_guard guard_group]
           in (reordered_guard pick E) in
        let fp := constr:(kernel E (float_fact_function "float_row" 0)) in
        let ip := constr:(kernel E (int_fact_function "int_row" 0)) in
        let grouped := eval pattern fp, ip in src in
        lazymatch grouped with
        | ?h _ _ => exact h
        end).

Lemma original_tables : forall E pick,
  frame_with_tables E pick (kernel E (float_fact_function "float_row" 0))
    (kernel E (int_fact_function "int_row" 0)) = reordered_guard pick E.
Proof.
  intros E pick. lazymatch goal with |- ?x = _ =>
    let t := eval unfold frame_with_tables in x in
    let t := eval cbv beta in t in exact (@eq_refl _ t)
  end.
Qed.

Definition table_guard E pick tables :=
  frame_with_tables E pick (selected_float E tables) (selected_int E tables).

Definition table_frame E pick tables (args : list rv) : exec rv :=
  match args with
  | [a; b; c; d; e; f; g] => table_guard E pick tables a b c d e f g
  | _ => undefined
  end.

Ltac enter_tables :=
  lazymatch goal with
  | |- wp (table_frame ?E ?pick ?tables ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [table_frame table_guard frame_with_tables]
      in (table_frame E pick tables args) in
    lazymatch term with context [selected_float E tables _] =>
      lazymatch term with context [selected_int E tables _] => change (wp term Q X s) end
    end
  end.

Ltac table_values :=
  try match goal with H : fits_index ?i |- context [(Z.of_nat ?i mod 4294967296)%Z] =>
    rewrite (Z.mod_small (Z.of_nat i) 4294967296 ltac:(split; [lia|exact H])) end;
  try rewrite map_map.

Ltac table_call_step :=
  lazymatch goal with
  | |- wp (part _ (PIdx 0)) _ _ _ => row_view
  | |- wp (selected_float _ _ _) _ _ _ => table_values;
      eapply wp_pure;
      [solve [eauto using float_result, float_missing with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | |- wp (selected_int _ _ _) _ _ _ => table_values;
      eapply wp_pure;
      [solve [eauto using int_result, int_missing with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  end.

Ltac table_go :=
  repeat (repeat (first [table_call_step | selected_step | fstep]);
          try (split_if; try (exfalso; congruence))).
