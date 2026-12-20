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
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
From CppL Require Import NativeKernelQuantifierAction NativeKernelSpendingOrders NativeKernelSpendingTrials.
From CppL Require Import NativeKernelQuantifierReplay.
From CppL Require Import NativeKernelQuantifierFinish NativeKernelPredicateRuns.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition ints_quant (triple : bool) := if triple then ints "all3" 0 else ints "all2" 0.
Definition quant_metadata triple :=
  match kernel_function (ints_quant triple) with
  | Some f => Some (fn_params f,fn_body f,resolved kernel_names (scope_of f) (TyName "Type" []))
  | None => None end.

Definition quant_parameters :=
  [Param (TyRef (TyConst (TyName "IntType" []))) "t";Param (TyName "Proposition" []) "p"].
Definition quant_stmt triple :=
  SBlock (SReturn (Some (ECall (EFunction universal_id) (quant_args triple)))).

Lemma quant_parsed : forall triple, quant_metadata triple =
  Some (quant_parameters,Some (quant_stmt triple),Some (RClass C_Type)).
Proof. intros [];vm_compute;reflexivity. Qed.

Theorem quant_source : forall triple, exists f,
  kernel_function (ints_quant triple) = Some f /\ fn_params f = quant_parameters /\
  fn_body f = Some (quant_stmt triple) /\ type_resolves (scope_of f).
Proof.
  intros triple. pose proof (quant_parsed triple) as Parsed. unfold quant_metadata in Parsed.
  destruct (kernel_function (ints_quant triple)) as [f|];[|discriminate].
  exists f. injection Parsed as A B C. exact (conj eq_refl (conj A (conj B C))).
Qed.

Definition quant_env a b : environment :=
  [("p",BObj (RClass C_Proposition) b);("t",BRef (RClass C_IntType) a)].

Lemma quant_parameter : forall M n a w s, below n M -> fetch M a = Some (V_int w s) ->
  quant_local (quant_env a (at_cell n)) M a n w s.
Proof.
  intros * B Get. split.
  - split;[exists (RClass C_IntType);now right|].
    split;[exists (RClass C_Proposition);now left|reflexivity].
  - split;[exact (Nat.lt_neq _ _ (fetch_root M n a _ Get B))|exact Get].
Qed.

Lemma release_moved : forall M n P (k : place -> exec rv) v,
  wp (k (at_cell n)) (moved_result M n 0 (S n) v) (moved_exception M n 0 (S n))
    (State (quant_heap M n 0 P) (S n)) ->
  pure (with_cell (enc_of_prop P) k) M n (eq v) only_allocation.
Proof.
  intros * [[[N j] x|[N j] ex| |] [[d End] Good]];try contradiction;
    destruct Good as [Memory [Size H]];cbn [memory next] in *;subst N.
  - exists (Returned (State M j) x). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      unfold quant_heap in End. rewrite End by assumption. unfold release. cbn [spent_heap memory next]. now rewrite Nat.eqb_refl.
    + split;[reflexivity|]. split;[cbn;lia|now symmetry].
  - exists (Raised (State M j) ex). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      unfold quant_heap in End. rewrite End by assumption. unfold release. cbn [spent_heap memory next]. now rewrite Nat.eqb_refl.
    + split;[reflexivity|]. split;[cbn;lia|exact H].
Qed.
