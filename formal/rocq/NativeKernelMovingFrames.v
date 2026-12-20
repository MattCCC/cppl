From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
From CppL Require Import NativeKernelFloatingReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition helper_id (two : bool) := if two then floats "f2" 0 else floats "f1" 0.
Definition helper_parameters (two : bool) :=
  [Param (TyName "FloatOp" []) "op";Param (TyName "FloatFormat" []) "f";
   Param (TyName "Term" []) "a"] ++
   if two then [Param (TyName "Term" []) "b"] else [].
Definition helper_stmt two :=
  SBlock (SReturn (Some (ECall (EFunction floating_term_id) (floating_arguments two)))).

Theorem parsed_floating_helpers : forall two,
  match kernel_function (helper_id two) with
  | Some f => Some (fn_params f,fn_body f)
  | None => None end = Some (helper_parameters two,Some (helper_stmt two)).
Proof. intros [];vm_compute;reflexivity. Qed.

Theorem floating_helper_source : forall two, exists f,
  kernel_function (helper_id two) = Some f /\ fn_params f = helper_parameters two /\
    fn_body f = Some (helper_stmt two).
Proof.
  intros two. pose proof (parsed_floating_helpers two) as Parsed.
  destruct (kernel_function (helper_id two)) as [f|];[|discriminate].
  exists f. injection Parsed as A B. exact (conj eq_refl (conj A B)).
Qed.

Definition op_value o := VEnum E_FloatOp (Z.of_nat (fop_number o)).
Definition helper_locals (two : bool) n : environment :=
  (if two then [("b",BObj (RClass C_Term) (at_cell (S (S (S n)))))] else []) ++
  [("a",BObj (RClass C_Term) (at_cell (S (S n))));
   ("f",BObj (REnum E_FloatFormat) (at_cell (S n)));
   ("op",BObj (REnum E_FloatOp) (at_cell n))].
Definition helper_places (two : bool) n :=
  at_cell (S (S n)) :: if two then [at_cell (S (S (S n)))] else [].
Definition helper_values (two : bool) x y := enc_of_term x :: if two then [enc_of_term y] else [].
Definition helper_next (two : bool) n := if two then S (S (S (S n))) else S (S (S n)).
Definition helper_heap M (two : bool) n o F a b : heap :=
  (if two then [(S (S (S n)),Cell 0 b)] else []) ++
   [(S (S n),Cell 0 a);(S n,Cell 0 (V_fmt F));(n,Cell 0 (op_value o))] ++ M.
Definition helper_live M two n o F x y :=
  helper_heap M two n o F (enc_of_term x) (enc_of_term y).
Definition helper_spent M two n o F := helper_heap M two n o F VMoved VMoved.

Lemma helper_fresh : forall M two n o F a b, below n M ->
  below (helper_next two n) (helper_heap M two n o F a b).
Proof.
  intros M [] n o F a b B;cbn [helper_next helper_heap app];
    repeat (apply below_cons;[|lia]);(eapply below_later;[exact B|lia]).
Qed.

Lemma helper_operator : forall M two n o F a b,
  fetch (helper_heap M two n o F a b) (at_cell n) = Some (op_value o).
Proof.
  intros M [] n o F a b;cbn [helper_heap app];unfold at_cell;
    repeat (rewrite fetch_there by (cbn [root];lia));rewrite fetch_here;reflexivity.
Qed.

Lemma helper_format : forall M two n o F a b,
  fetch (helper_heap M two n o F a b) (at_cell (S n)) = Some (V_fmt F).
Proof.
  intros M [] n o F a b;cbn [helper_heap app];unfold at_cell;
    repeat (rewrite fetch_there by (cbn [root];lia));rewrite fetch_here;reflexivity.
Qed.

Lemma helper_move_names : forall two n, move_names (helper_locals two n) two (helper_places two n).
Proof.
  intros [] n;split;[reflexivity| |reflexivity|].
  - exists (at_cell (S (S n))),(at_cell (S (S (S n)))).
    split;[reflexivity|]. split;exists (RClass C_Term);left;reflexivity.
  - exists (at_cell (S (S n))). split;[reflexivity|]. exists (RClass C_Term). left. reflexivity.
Qed.

Theorem helper_input : forall M two n o F x y,
  moving_input (helper_locals two n) (helper_live M two n o F x y)
    two (at_cell n) (at_cell (S n)) F (helper_places two n).
Proof.
  intros M two n o F x y. split.
  - exists (REnum E_FloatOp). left. destruct two;reflexivity.
  - split.
    + split;[exists (REnum E_FloatFormat);left;destruct two;reflexivity|].
      exact (helper_format M two n o F (enc_of_term x) (enc_of_term y)).
    + split;[exact (helper_move_names two n)|].
      destruct two;unfold avoids_root;cbn [helper_places];repeat constructor;cbn [root at_cell];lia.
Qed.
