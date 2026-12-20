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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelFormatRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Abbreviation integer_view := ltac:(function_number "kernel/include/cppl/kernel/types.hpp"
  "Type::integer_type" 0) (only parsing).

Lemma integer_view_read : forall E call p,
  observes (kernel_body E call integer_view [RLoc p]).
Proof.
  intros E call p. lazymatch goal with |- observes (kernel_body ?r ?k ?i ?args) =>
    let body := residual_body r k i args in change (observes body) end.
  cbn [located]. unfold then_.
  apply observes_chain; [|intros c; destruct c; leaf_observation].
  apply observes_chain; [|intros c; destruct c; leaf_observation].
  apply observes_chain; [|intros a; destruct a; leaf_observation].
  lazymatch goal with |- observes ?m => assert (View : forms_place m) end.
  { apply place_chain; [apply field_place|intros q; apply selected_alternative_place]. }
  intros d s t r Step. exact (proj1 (View _ _ _ _ Step)).
Qed.

Lemma integer_annotation_call : forall E p c,
  observes (call_member (kernel E) c integer_view (RLoc p) []).
Proof.
  intros E p c d s t r Run. unfold call_member in Run.
  apply chain_returned in Run as (w & val & Read & Rest).
  unfold peek in Read. destruct (fetch _ _) as [v|]; [|discriminate].
  injection Read as <- <-. destruct v; try discriminate.
  match type of Rest with context [if ?c then _ else _] => destruct c; [|discriminate] end.
  destruct d as [|d]; [discriminate|].
  exact (integer_view_read E (kernel_at E d) p (S d) s t r Rest).
Qed.

Lemma integer_method_read : forall E sc env c ty p,
  assoc "annotation" env = Some (BRef ty p) ->
  observes (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (ECall (EMethod (EId "annotation" []) false c integer_view) [])).
Proof.
  intros * B. rewrite eval_member_function, eval_name. unfold variable_named. rewrite B.
  exact (integer_annotation_call E p c).
Qed.
