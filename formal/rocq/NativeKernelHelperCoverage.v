From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder NativeKernelOrderScope
  NativeKernelHelperSelection NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers NativeKernelMonotoneHelpers
  NativeKernelTableSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* Refer to the typed body and recover its source identifier and
   arity. A duplicate cannot stand in for another helper. *)
Definition key {i n} (_ : helper i n) := (i,n).

Definition helper_keys := [
  key float_implies_body; key float_all1_body; key float_fle_body;
  key float_flt_body; key float_f1_body; key float_f2_body;
  key float_is1_body; key float_is0_body; key int_implies_body;
  key int_is1_body; key int_is0_body; key int_all2_body;
  key int_all3_body; key quotient_product_fits_body; key toward_zero_body;
  key antitone_body; key negation_keeps_body; key nan_operand_body;
  key finite_not_nan_body; key float_mono_body].

Definition table_source f := String.eqb (fn_file f) "kernel/src/int_facts.cpp" ||
  String.eqb (fn_file f) "kernel/src/float_facts.cpp".

Definition table_entries :=
  [(floats "float_row_at" 0, 2); (floats "float_row_from" 0, 3);
   (ints "int_row" 0, 2); (floats "float_row" 0, 2)].

Definition recorded (fn : positive * func) :=
  existsb (fun p => Pos.eqb (fst fn) (fst p) && Nat.eqb (length (fn_params (snd fn))) (snd p))
    (table_entries ++ helper_keys).

Definition helper_sites :=
  flat_map (fun p => in_builder (fst p)) helper_keys.
Definition table_sites :=
  flat_map (fun fn => effect_calls (snd fn)) (filter (fun fn => table_source (snd fn)) remaining_callers).

Example arities_and_counts :
  let callers := filter (fun fn => table_source (snd fn)) remaining_callers in
  let keys := table_entries ++ helper_keys in
  (length callers, length keys, length (nodup Pos.eq_dec (map fst keys)),
   forallb recorded callers, length table_sites, length helper_sites,
   length (in_builder (floats "float_row" 0))) = (24, 24, 24, true, 136, 33, 1).
Proof. vm_compute. reflexivity. Qed.

Theorem table_caller_covered : forall i f, In (i,f) kernel_functions ->
  at_heap_level f = false -> table_source f = true -> effect_calls f <> [] ->
  In (i,length (fn_params f)) (table_entries ++ helper_keys).
Proof.
  intros i f Member Body File Nonempty.
  assert (All : forallb recorded (filter (fun fn => table_source (snd fn)) remaining_callers) = true).
  { vm_compute. reflexivity. }
  apply forallb_forall with (x := (i,f)) in All.
  - unfold recorded in All. apply existsb_exists in All as [[j n] [Found Same]].
    apply andb_true_iff in Same as [Id Arity].
    apply Pos.eqb_eq in Id. apply Nat.eqb_eq in Arity. cbn [fst snd] in Id, Arity. now subst.
  - apply filter_In. split; [|exact File]. apply filter_In. split.
    + apply filter_In. split; [exact Member|]. cbn [snd]. now rewrite Body.
    + cbn [snd]. destruct (effect_calls f); [contradiction|reflexivity].
Qed.

Example short_call : forall E pick a b,
  helper_call float_f1_body pick E [a; b] = undefined.
Proof. intros. apply wrong_arity. discriminate. Qed.
