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
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelComparisonPlans.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition quantify_conversion e := ECall (EFunction universal_id) [EId "t" [];e].
Definition monotone_expression := quantify_conversion
  (quantify_conversion (nan_call monotone_arguments)).
Definition trunc_expression := quantify_conversion (equation_call round_trip_arguments).
Definition monotone_statement F w s := PAll (TInt w s)
  (PAll (TInt w s) (monotone_prop F w s)).
Definition trunc_statement F w s := PAll (TInt w s) (round_trip_prop F w s).

Fixpoint branch_returns (b : stmt) : list expr :=
  match b with
  | SBlock x => branch_returns x
  | SSeq x y => branch_returns x ++ branch_returns y
  | SReturn (Some e) => [e]
  | SIf _ _ _ l r => branch_returns l ++ branch_returns r
  | _ => []
  end.

Theorem conversion_returns :
  match kernel_function convert_row_id with
  | Some f => match fn_body f with Some b => firstn 2 (branch_returns b) | _ => [] end
  | _ => [] end = [monotone_expression;trunc_expression].
Proof. vm_compute. reflexivity. Qed.

Theorem monotone_row : forall F w s, int_ty_ok w s = true ->
  FloatFacts.float_row 15 [TFloat F;TInt w s] = Some (monotone_statement F w s).
Proof. intros * OK. cbn [FloatFacts.float_row]. now rewrite OK. Qed.

Theorem trunc_row : forall F w s, int_ok w = true -> w <= prec_nat F ->
  FloatFacts.float_row 16 [TFloat F;TInt w s] = Some (trunc_statement F w s).
Proof.
  intros * W Bound. apply Nat.leb_le in Bound.
  cbn [FloatFacts.float_row]. now rewrite W,Bound.
Qed.

Theorem monotone_statement_holds : forall F w s, int_ty_ok w s = true ->
  forall Abs (I : interp Abs) rho, holds Abs I rho (monotone_statement F w s).
Proof.
  intros * OK Abs I rho.
  exact (FloatFacts.float_row_sound Abs I 15 [TFloat F;TInt w s] _ rho (monotone_row F w s OK)).
Qed.

Theorem trunc_statement_holds : forall F w s, int_ok w = true -> w <= prec_nat F ->
  forall Abs (I : interp Abs) rho, holds Abs I rho (trunc_statement F w s).
Proof.
  intros * W Bound Abs I rho.
  exact (FloatFacts.float_row_sound Abs I 16 [TFloat F;TInt w s] _ rho (trunc_row F w s W Bound)).
Qed.

Lemma quantify_plan : forall E sc env M n a F w s e P d,
  below n M -> fits_width w -> cell_named env "t" a ->
  fetch M a = Some (enc_ty (TInt w s)) ->
  planned_prop E sc env M n F d e P ->
  planned_prop E sc env M n F (S d) (quantify_conversion e) (PAll (TInt w s) P).
Proof.
  intros * B W Name Get [Fit Plan]. split;[exact (conj W Fit)|].
  refine (planned_call E sc env M n F d _ [EId "t" [];e] _ _ eq_refl _
    (quantifier_factory E M n a (TInt w s) P B Get W Fit)).
  constructor;[apply planned_name;exact (cell_supplies E sc env M n "t" a ltac:(discriminate) Name)|].
  constructor;[exact Plan|constructor].
Qed.

Theorem monotone_whole_plan : forall E sc env M n p a t F w s d,
  below n M -> comparison_scope sc -> monotone_input env M p a F w s ->
  cell_named env "t" t -> fetch M t = Some (enc_ty (TInt w s)) ->
  planned_prop E sc env M n F (S (S (S (S (S (S d)))))) monotone_expression
    (monotone_statement F w s).
Proof.
  intros * B Scope Input Name Get.
  pose proof (proj1 (proj2 (proj2 Input))) as W.
  pose proof (monotone_schedule E sc env M n p a F w s d B Scope Input) as P.
  exact (quantify_plan E sc env M n t F w s _ _ _ B W Name Get
    (quantify_plan E sc env M n t F w s _ _ _ B W Name Get P)).
Qed.

Theorem trunc_whole_plan : forall E sc env M n p t F w s d,
  below n M -> comparison_scope sc -> trunc_input env M p t F w s ->
  planned_prop E sc env M n F (S (S (S d))) trunc_expression (trunc_statement F w s).
Proof.
  intros * B Scope Input.
  pose proof (round_trip_schedule E sc env M n p t F w s d B Scope Input) as P.
  destruct Input as (_ & _ & W & Name & Get).
  exact (quantify_plan E sc env M n t F w s _ _ _ B W Name Get P).
Qed.
