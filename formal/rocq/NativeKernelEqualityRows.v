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
From CppL Require Import NativeKernelEqualitySchedules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition kept_expression :=
  ECall (EFunction (floats "all1" 0)) [EId "f" [];equation_call negation_args].
Definition reconstructed_expression :=
  ECall (EFunction (ints "all2" 0)) [EId "t" [];equation_call division_args].
Definition kept_prop F o := FloatFacts.all1 F (negation_equation o F).
Definition reconstructed_prop w s := iall2 w s (division_equation w s).

Theorem planned_negation_row : forall E sc env M n p F a o d,
  below n M -> negation_input env M a p o F -> negation_scope sc ->
  planned_prop E sc env M n F (S (S (S (S d)))) kept_expression (kept_prop F o).
Proof.
  intros * B Frame Scope.
  pose proof (proj1 (proj2 Frame)) as Read.
  pose proof (negation_schedule E sc env M n p F a o d B Frame Scope) as Body.
  refine (dynamic_build E sc env M n p F (S (S (S d))) _
    [EId "f" [];equation_call negation_args] _ _ B Read eq_refl (BuildOne F (negation_equation o F)) _).
  constructor;[exact (dynamic_format E sc env M n p F _ Read)|].
  constructor;[exact Body|constructor].
Qed.

Lemma reconstruction_factory : forall E M n a w s P,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  factory_units E M n (ints "all2" 0) [RLoc a;RVal (enc_of_prop P)] (RVal (enc_of_prop (iall2 w s P))).
Proof.
  intros * B Get W Fit. factory_body.
  all: apply yields_factory;[exact B|]; intros j Fresh;
    exact (int_all2_spec E a (RVal (enc_of_prop P)) w s P M j Fresh Get eq_refl W Fit).
Qed.

Theorem planned_division_row : forall E sc env M n F a w s d,
  below n M -> division_input env M a w s -> division_scope sc ->
  planned_prop E sc env M n F (S (S (S (S (S d))))) reconstructed_expression
    (reconstructed_prop w s).
Proof.
  intros * B Frame Scope.
  destruct (division_schedule E sc env M n F a w s d B Frame Scope) as [Fit Ready].
  destruct Frame as [Name [Get [W Clear]]]. split.
  - exact (conj W (conj W Fit)).
  - eapply planned_call;[reflexivity| |exact (reconstruction_factory E M n a w s _ B Get W Fit)].
    constructor;[apply planned_cell;[discriminate|exact Name]|].
    constructor;[exact Ready|constructor].
Qed.

Definition kept_body :=
  match kernel_function (floats "negation_keeps" 0) with Some f => fn_body f | None => None end.

Theorem kept_syntax : kept_body = Some (SBlock (SReturn (Some kept_expression))).
Proof. vm_compute. reflexivity. Qed.

Definition reconstruction_site p :=
  calling (ints "all2" 0) p &&
  match snd p with
  | [_;ECall (EFunction i) [EBraced _ _;ECall (EFunction _) [EId "PrimOp::AddWrap" [];_;_;_];_]] =>
      Pos.eqb i equation_id
  | _ => false end.

Theorem reconstruction_syntax :
  match kernel_function (ints "int_row" 0) with
  | Some f => map (fun p => ECall (EFunction (fst p)) (snd p)) (filter reconstruction_site (body_sites f))
  | None => [] end = [reconstructed_expression].
Proof. vm_compute. reflexivity. Qed.
