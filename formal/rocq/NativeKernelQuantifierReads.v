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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition quant_names env a i :=
  cell_named env "t" a /\ cell_named env "p" (at_cell i) /\ assoc "std::move" env = None.
Definition quant_value (triple : bool) a w s :=
  if triple then RLoc a else RVal (enc_ty (TInt w s)).
Definition quant_name sc env := object_named kernel_names kernel_global kernel_tables sc env (EId "p" []).

Lemma quant_object : forall sc env M j a i, quant_names env a i ->
  reads_now (quant_name sc env) (State M j) (RLoc (at_cell i)).
Proof.
  intros * [_ [[t [Obj|Ref]] _]] d;unfold quant_name;cbn [object_named];
    unfold variable_named;first [now rewrite Obj|now rewrite Ref].
Qed.

Lemma quant_move_read : forall E sc env M j a i, quant_names env a i ->
  reads_now (act (fact_arg E sc env moved_p)) (State M j) (RMove (at_cell i)).
Proof.
  intros * [_ [Name Clear]] d.
  destruct (named_cell E sc env M "p" (at_cell i) ltac:(discriminate) Name) as [Keep Read].
  unfold moved_p,fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_call,Clear.
  change (operands E false (fact_args E sc env [EId "p" []])
    (library_function kernel_layout E "std::move" []) d (State M j) =
    Some (Returned (State M j) (RMove (at_cell i)))).
  unfold fact_args,call_roles. cbn [roles_in]. rewrite Keep.
  change (chain (NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env (EId "p" [])) (fun r => library_function kernel_layout E "std::move" [] [r])
    d (State M j) = Some (Returned (State M j) (RMove (at_cell i)))).
  unfold chain at 1. rewrite Read. reflexivity.
Qed.

Lemma quant_type_read : forall E sc env M a i w s, type_resolves sc ->
  quant_names env a i -> fetch M a = Some (V_int w s) ->
  named_argument E sc env M quant_type (RVal (enc_ty (TInt w s))).
Proof.
  intros * TypeName [Name _] Get.
  exact (braced_integer_read E sc env M (EId "t" []) (RLoc a) w (sign_number s) TypeName
    (named_cell E sc env M "t" a ltac:(discriminate) Name) Get).
Qed.

Lemma quant_first_read : forall E sc env M a i w s triple, type_resolves sc ->
  quant_names env a i -> fetch M a = Some (V_int w s) ->
  named_argument E sc env M (quant_first triple) (quant_value triple a w s).
Proof.
  intros * TypeName Names Get. destruct triple.
  - exact (named_cell E sc env M "t" a ltac:(discriminate) (proj1 Names)).
  - exact (quant_type_read E sc env M a i w s TypeName Names Get).
Qed.

Lemma quant_whole : forall M a w s triple, fetch M a = Some (V_int w s) ->
  readable M (quant_value triple a w s) = true.
Proof.
  intros * Get. destruct triple;[change (whole_at M a = true);unfold whole_at;rewrite Get|];reflexivity.
Qed.
