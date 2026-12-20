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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Parts.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat) (p : place) (F : fmt).

Definition dynamic_part d e a :=
  part_fits a /\ planned E sc env M n F d e (part_result p a).

Lemma dynamic_inputs : forall d es args, Forall2 (dynamic_part d) es args ->
  Forall part_fits args /\ Forall2 (planned E sc env M n F d) es (map (part_result p) args).
Proof.
  intros * Inputs. induction Inputs as [|e a es args [Fit Ready] Tail [Fits Plans]];
    cbn [map];split;constructor;assumption.
Qed.

Lemma dynamic_build : forall d i es args a,
  below n M -> fmt_read env M p F ->
  infer_leaf sc F (ECall (EFunction i) es) = None ->
  float_build F i args a -> Forall2 (dynamic_part d) es args ->
  dynamic_part (S d) (ECall (EFunction i) es) a.
Proof.
  intros * B Read Leaf Step Parts.
  destruct (dynamic_inputs _ _ _ Parts) as [Fit Ready].
  split;[exact (float_build_fits _ _ _ _ Step Fit)|].
  exact (planned_call E sc env M n F d i es _ _ Leaf Ready
    (float_build_factory E M n p F _ _ _ B (proj2 Read) Step Fit)).
Qed.

Lemma dynamic_format : forall d, fmt_read env M p F ->
  dynamic_part d (EId "f" []) FormatPart.
Proof.
  intros d Read. split;[exact I|]. apply planned_name.
  exact (format_supply E sc env M n p F Read).
Qed.

Lemma dynamic_operator : forall d x o, operator_clear env -> recognize_op sc x = Some o ->
  dynamic_part d (EId x []) (OperatorPart o).
Proof.
  intros * C R. split;[exact I|]. apply planned_name.
  exact (recognize_op_sound E sc env M n p x o C R).
Qed.

Lemma dynamic_index : forall d z, below n M -> variable_index (floats "var" 0) z = true ->
  dynamic_part d (variable_call (floats "var" 0) z) (TermPart (Var (Z.to_nat z))).
Proof.
  intros * B Size.
  destruct (variable_correct E sc env M n p (floats "var" 0) z B Size) as [Fit Ready].
  split;[exact Fit|]. intros pick path OK.
  assert (Leaf : infer_leaf sc F (variable_call (floats "var" 0) z) =
    Some (TermPart (Var (Z.to_nat z)))).
  { unfold variable_call,infer_leaf. now rewrite Size. }
  destruct d;cbn [row_run];rewrite Leaf;now apply UseSource.
Qed.
End Parts.
