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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The caller identifier matters: other bodies may bind the same
   variable names differently. Partition occurrences before counting. *)
Definition subscript_callers :=
  [arithmetic_function "normalize_primitive" 0;
   float_term_function "normalize_float_primitive" 0;
   context_function "type_of_impl" 0;
   arithmetic_function "compare_lists" 0;
   float_term_function "fold" 0].

Definition split_effects (named : bool) :=
  flat_map (fun fn =>
    if Bool.eqb named (existsb (Pos.eqb (fst fn)) subscript_callers)
    then effect_calls (snd fn) else []) kernel_functions.

Lemma caller_partition : Permutation (sites_in effect_calls) (split_effects true ++ split_effects false).
Proof.
  unfold sites_in, split_effects. generalize kernel_functions.
  intros fs. induction fs as [|[i f] fs IH]; [constructor|].
  cbn [flat_map fst snd]. destruct (existsb (Pos.eqb i) subscript_callers); cbn [Bool.eqb].
  - rewrite <- app_assoc. now apply Permutation_app_head.
  - eapply Permutation_trans; [apply Permutation_app_head; exact IH|].
    apply Permutation_app_swap_app.
Qed.

Theorem indexed_partition : Permutation direct_calls
  (sites_in proved_calls ++ split_effects true ++ split_effects false).
Proof.
  eapply Permutation_trans; [exact inventory|].
  apply Permutation_app_head. exact caller_partition.
Qed.

Example subscript_inventory :
  (length (sites_in proved_calls), length (split_effects true), length (split_effects false),
   map (fun id => length (indexed_arguments id)) subscript_callers) =
  (749,20,181,[4;1;5;1;9]).
Proof. vm_compute. reflexivity. Qed.

Lemma actual_indexed_arguments : forall id f i es,
  In (id,f) relevant_functions -> In (i,es) (effect_calls f) ->
  In es (indexed_arguments id).
Proof.
  intros id f i es Member Site. unfold indexed_arguments. apply in_flat_map.
  exists (id,f). split; [exact Member|]. cbn [fst snd]. rewrite Pos.eqb_refl.
  exact (in_map snd _ _ Site).
Qed.

Definition fold_locals (fn : positive * func) :=
  negb (Pos.eqb (fst fn) (float_term_function "fold" 0)) ||
    (local_only (scope_of (snd fn)) "value" && local_only (scope_of (snd fn)) "truncated").

Example fold_locals_checked : forallb fold_locals relevant_functions = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fold_locals_valid : forall f,
  In (float_term_function "fold" 0,f) relevant_functions ->
  local_only (scope_of f) "value" = true /\ local_only (scope_of f) "truncated" = true.
Proof.
  intros f Member. pose proof fold_locals_checked as All.
  apply forallb_forall with (x := (float_term_function "fold" 0,f)) in All; [|exact Member].
  unfold fold_locals in All. cbn [fst snd] in All. rewrite Pos.eqb_refl in All.
  exact (proj1 (Bool.andb_true_iff _ _) All).
Qed.
