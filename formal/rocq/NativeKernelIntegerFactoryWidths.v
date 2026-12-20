From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma proposition_shape : forall w s i args,
  option_map int_shape (infer_proposition w s i args) =
  option_map int_shape (infer_proposition 0 true i (map int_shape args)).
Proof.
  intros. unfold infer_proposition.
  repeat first [reflexivity |
    lazymatch goal with
    | |- option_map _ (if ?b then _ else _) = _ => destruct b
    | |- option_map _ (match ?x with _ => _ end) = _ => destruct x
    end]; reflexivity.
Qed.

Lemma build_shape : forall w s i args,
  option_map int_shape (int_build w s i args) =
  option_map int_shape (int_build 0 true i (map int_shape args)).
Proof.
  intros. unfold int_build. pose proof (numeric_shape w s i args) as Num.
  destruct (numeric_step w s i args); destruct (numeric_step 0 true i (map int_shape args));
    try discriminate; [exact Num|apply proposition_shape].
Qed.

Lemma build_congruent : forall w s w' s' i args args',
  map int_shape args = map int_shape args' ->
  option_map int_shape (int_build w s i args) = option_map int_shape (int_build w' s' i args').
Proof.
  intros * Same. rewrite (build_shape w s), (build_shape w' s'), Same. reflexivity.
Qed.

Lemma scan_args_shape : forall run run' es,
  (forall e, option_map int_shape (run e) = option_map int_shape (run' e)) ->
  option_map (map int_shape) (scan_args run es) = option_map (map int_shape) (scan_args run' es).
Proof.
  intros run run' es Same. induction es as [|e es IH]; [reflexivity|].
  cbn [scan_args]. specialize (Same e).
  destruct (run e), (run' e); try discriminate; try reflexivity.
  destruct (scan_args run es), (scan_args run' es); try discriminate; try reflexivity.
  cbn [option_map map] in *. injection Same as ->. now injection IH as ->.
Qed.

Theorem scan_shape : forall sc w s w' s' d e,
  option_map int_shape (int_scan sc w s d e) = option_map int_shape (int_scan sc w' s' d e).
Proof.
  intros sc w s w' s' d. unfold int_scan. induction d as [|d IH]; intros e; [reflexivity|].
  cbn [scan_call]. destruct (integer_atom sc e); [reflexivity|].
  destruct e; try reflexivity. destruct e; try reflexivity.
  pose proof (scan_args_shape _ _ l IH) as Equal.
  destruct (scan_args _ l) eqn:First.
  - match type of Equal with _ = option_map _ ?t => destruct t eqn:Second end;
      [|discriminate]. apply build_congruent. now injection Equal.
  - match type of Equal with _ = option_map _ ?t => destruct t eqn:Second end;
      [discriminate|reflexivity].
Qed.

Theorem integer_site_all_widths : forall id f i es, In (i,es) (integer_sites id f) ->
  forall w s, exists a, int_scan (scope_of f) w s 17 (ECall (EFunction i) es) = Some a.
Proof.
  intros * Site w s. apply filter_In in Site as [_ Test].
  unfold integer_site in Test. cbn [fst snd] in Test.
  pose proof (scan_shape (scope_of f) 0 true w s 17 (ECall (EFunction i) es)) as Eq.
  destruct (int_scan _ 0 true _ _); [|discriminate].
  destruct (int_scan _ w s _ _); [eauto|discriminate].
Qed.
