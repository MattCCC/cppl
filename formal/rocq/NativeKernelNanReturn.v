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
From CppL Require Import NativeKernelNanRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition helper_names arg :=
  match kernel_function (helper_fn arg) with
  | Some f => Some (nan_signature (scope_of f))
  | None => None end.

Lemma helper_signatures : forall arg,
  helper_names arg = Some (Some IsNan,Some IsFinite).
Proof. intros [i|];vm_compute;reflexivity. Qed.

Theorem helper_syntax : forall arg, exists f,
  kernel_function (helper_fn arg) = Some f /\ nan_scope (scope_of f) /\
  fn_body f = Some (SBlock (SReturn (Some (helper_code arg)))).
Proof.
  intros arg. pose proof (helper_signatures arg) as Names.
  pose proof (nan_return_code arg) as Body. unfold helper_body in Body. unfold helper_names in Names.
  destruct (kernel_function (helper_fn arg)) as [f|];[|discriminate].
  exists f. split;[reflexivity|]. split;[|exact Body].
  unfold nan_signature in Names. injection Names as A B. now split.
Qed.

Definition optional_index env M arg :=
  match arg with Some j => exists b, local_operand env M b j | None => True end.

Lemma planned_helper : forall E sc env M n p F a o arg, below n M ->
  nan_scope sc -> nan_frame env M p F a o -> optional_index env M arg ->
  dynamic_part E sc env M n p F 18 (helper_code arg) (PropPart (helper_prop F o arg)).
Proof.
  intros * B Scope Frame Idx.
  assert (Input : nan_inputs env M o F (helper_args arg)
    (match arg with Some j => nan_conclusion o F j | None => finite_conclusion o F end)).
  { destruct arg as [j|];[destruct Idx as [b Get];exact (PropagationInput _ _ _ _ b j Get)|constructor]. }
  exact (planned_all2 E sc env M n p F B (proj1 Frame) _ _ _
    (nan_schedule E sc env M n p F a o _ _ B Frame Scope Input)).
Qed.

Theorem nan_row_runs : forall i o arg E env M n p F a,
  nan_row i o arg -> below n M -> nan_frame env M p F a o -> optional_index env M arg ->
  exists f P, kernel_function (helper_fn arg) = Some f /\
    fn_body f = Some (SBlock (SReturn (Some (helper_code arg)))) /\
    FloatFacts.float_row i [TFloat F] = Some P /\ prop_fits P /\
    forall pick path, strategy_ok pick -> forall j, n <= j ->
      let sc := scope_of f in
      pure (act (fact_arg E sc env (helper_code arg))) M j (eq (RVal (enc_of_prop P))) only_allocation /\
      pure (row_run 18 E sc env F pick path (helper_code arg)) M j
        (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Row B Frame Idx.
  destruct (helper_syntax arg) as (f & Find & Scope & Body).
  destruct (planned_helper E _ _ _ _ _ _ _ _ arg B Scope Frame Idx) as [Fit Ready].
  exists f,(helper_prop F o arg). split;[exact Find|]. split;[exact Body|].
  split;[exact (nan_row_meaning F _ _ _ Row)|]. split;[exact Fit|].
  exact (planned_runs _ _ _ _ _ _ _ _ _ Ready).
Qed.
