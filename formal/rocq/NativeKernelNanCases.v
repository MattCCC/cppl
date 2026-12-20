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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The operand parameter is read only by nan_operand. *)
Inductive nan_inputs env M o F : list expr -> prop -> Prop :=
| PropagationInput : forall b j, local_operand env M b j ->
    nan_inputs env M o F nan_args (nan_conclusion o F j)
| FiniteInput : nan_inputs env M o F finite_args (finite_conclusion o F)
| ConsequentInput : nan_inputs env M o F finite_inner (finite_consequent o F).

Definition nan_frame env M p F a o :=
  fmt_read env M p F /\ operator_clear env /\ local_operator env M a o.

Theorem nan_schedule : forall E sc env M n p F a o es P,
  below n M -> nan_frame env M p F a o -> nan_scope sc -> nan_inputs env M o F es P ->
  dynamic_part E sc env M n p F 17 (nan_call es) (PropPart P).
Proof.
  intros * B [Read [C Op]] Names Input.
  destruct Input as [b j Get| |].
  - exact (propagation_plan E sc env M n p F a o B Read C Names Op 13 b j Get).
  - exact (finiteness_plan E sc env M n p F a o B Read C Names Op 12).
  - exact (consequent_plan E sc env M n p F a o B Read C Names Op 13).
Qed.

Definition nan_bindings env M es F :=
  exists p a o P, nan_frame env M p F a o /\ nan_inputs env M o F es P.

Lemma nan_frame_sufficient : forall id f i es env M p F a o,
  In (id,f) kernel_functions -> In (i,es) (nan_sites id f) ->
  nan_frame env M p F a o ->
  (es = nan_args -> exists b j, local_operand env M b j) ->
  nan_bindings env M es F.
Proof.
  intros * Owner Site Frame Arg.
  destruct (nan_site_form _ _ _ _ Owner Site) as [_ [H|[H|H]]];subst es.
  - destruct (Arg eq_refl) as (b & j & Get).
    exists p,a,o,(nan_conclusion o F j). split;[exact Frame|now apply (PropagationInput _ _ _ _ b)].
  - exists p,a,o,(finite_conclusion o F). split;[exact Frame|constructor].
  - exists p,a,o,(finite_consequent o F). split;[exact Frame|constructor].
Qed.

Theorem nan_routes : forall id f i es E env M n p F a o P,
  In (id,f) kernel_functions -> In (i,es) (nan_sites id f) ->
  below n M -> nan_frame env M p F a o -> nan_inputs env M o F es P ->
  prop_fits P /\ forall route j, n <= j ->
    pure (row_source E f env i es) M j (eq (RVal (enc_of_prop P))) only_allocation /\
    pure (row_selected E f env i es F route) M j (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Owner Site B Frame Args.
  pose proof (nan_site_scope id f _ Owner Site) as Names.
  destruct (nan_site_form id f i es Owner Site) as [-> _].
  destruct (nan_schedule E _ _ _ _ _ _ _ _ _ _ B Frame Names Args) as [Fit Ready].
  split;[exact Fit|]. intros route j Ge.
  exact (planned_runs _ _ _ _ _ _ _ _ _ Ready _ [] (indexed_strategy_ok route) j Ge).
Qed.

Theorem nan_results : forall id f i es E env M n F,
  In (id,f) kernel_functions -> In (i,es) (nan_sites id f) ->
  below n M -> nan_bindings env M es F ->
  nested_outcomes (row_source E f env i es) (row_selected E f env i es F) M n.
Proof.
  intros * Owner Site B (p & a & o & P & Frame & Args).
  exists (RVal (enc_of_prop P)).
  exact (proj2 (nan_routes id f i es E env M n p F a o P Owner Site B Frame Args)).
Qed.
