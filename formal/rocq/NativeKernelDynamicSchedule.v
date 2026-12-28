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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Leaves supplied by a caller can be lvalues. The result at an inner node
   need not have the same representation as a name at a leaf. *)
Section Dynamic.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat) (F : fmt).

Definition planned d e r :=
  forall pick path, strategy_ok pick ->
    scheduled_fact E sc env M n e r (row_run d E sc env F pick path e).

Lemma planned_name : forall d x r, supply E sc env M n (EId x []) r ->
  planned d (EId x []) r.
Proof.
  intros * Name pick path OK. destruct d;cbn [row_run];
    destruct (infer_leaf sc F (EId x []));now apply UseSource.
Qed.

Lemma planned_cell : forall d x a, x <> "std::is_same_v" ->
  cell_named env x a -> planned d (EId x []) (RLoc a).
Proof.
  intros. apply planned_name. apply named_value_supply;[now apply named_cell|reflexivity].
Qed.

Lemma planned_children : forall d es rs, Forall2 (planned d) es rs ->
  forall pick path pos, strategy_ok pick ->
  scheduled_list E sc env M n es rs (row_children (row_run d E sc env F pick) path pos es).
Proof.
  intros * Children. induction Children;intros pick path pos OK;cbn [row_children].
  - constructor.
  - constructor;[apply H|apply IHChildren];assumption.
Qed.

Lemma planned_call : forall d i es rs r,
  infer_leaf sc F (ECall (EFunction i) es) = None ->
  Forall2 (planned d) es rs -> factory_units E M n i rs r ->
  planned (S d) (ECall (EFunction i) es) r.
Proof.
  intros * Branch Args Body pick path OK.
  cbn [row_run]. rewrite Branch.
  pose proof (planned_children _ _ _ Args pick path 0 OK) as Children.
  match goal with
  | |- scheduled_fact _ _ _ _ _ _ _ (pick _ ?i ?us _) =>
    destruct (OK path i us) as [order Plan];
    exact (OrderNode _ _ _ _ _ _ _ _ _ _ _ _ Children Body Plan)
  end.
Qed.

Lemma planned_supply : forall d e r, planned d e r -> supply E sc env M n e r.
Proof.
  intros * Plan. exact (proj1 (proj1 (schedules_sound E sc env M n) _ _ _
    (Plan source_strategy [] source_strategy_ok))).
Qed.

Theorem planned_runs : forall d e r, planned d e r ->
  forall pick path, strategy_ok pick -> forall j, n <= j ->
    pure (act (fact_arg E sc env e)) M j (eq r) only_allocation /\
    pure (row_run d E sc env F pick path e) M j (eq r) only_allocation.
Proof.
  intros * Plan pick path OK j Le.
  exact (source_and_schedule _ _ _ _ _ _ _ _ (Plan pick path OK) j Le).
Qed.
End Dynamic.
