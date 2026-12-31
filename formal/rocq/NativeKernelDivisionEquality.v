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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition division_input env M a w s :=
  cell_named env "t" a /\ fetch M a = Some (V_int w s) /\ fits_width w /\ primitive_clear env.

Lemma planned_int_index : forall E sc env M n F d z,
  below n M -> variable_index (ints "var" 0) z = true ->
  planned_term E sc env M n F d (int_index z) (Var (Z.to_nat z)).
Proof.
  intros * B Size.
  destruct (variable_correct E sc env M n (at_cell n) (ints "var" 0) z B Size) as [Fit Ready].
  split;[exact Fit|]. intros pick path OK.
  assert (Leaf : infer_leaf sc F (int_index z) = Some (TermPart (Var (Z.to_nat z)))).
  { unfold int_index,variable_call,infer_leaf. now rewrite Size. }
  destruct d;cbn [row_run];rewrite Leaf;now apply UseSource.
Qed.

Lemma division_factory : forall E M n a w s o x y,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> term_fits x -> term_fits y ->
  factory_units E M n (ints "p2" 0)
    [RVal (VEnum E_PrimOp (Z.of_nat (op_number o)));RLoc a;
     RVal (enc_of_term x);RVal (enc_of_term y)] (RVal (enc_of_term (Prim o w s [x;y]))).
Proof.
  intros * B Get W X Y. factory_body.
  all: apply yields_factory;[exact B|]; intros j Fresh;
    exact (int_p2_spec E (RVal (VEnum E_PrimOp (Z.of_nat (op_number o)))) a (RVal (enc_of_term x))
    (RVal (enc_of_term y)) o w s x y M j Fresh eq_refl Get eq_refl eq_refl W X Y).
Qed.

Theorem planned_integer_pair : forall E sc env M n F a w s d name o e f x y,
  below n M -> division_input env M a w s -> recognize_primitive sc name = Some o ->
  planned_term E sc env M n F d e x -> planned_term E sc env M n F d f y ->
  planned_term E sc env M n F (S d) (int_binary_expr name e f) (Prim o w s [x;y]).
Proof.
  intros * B [Name [Get [W Clear]]] Op [X Left] [Y Right]. split.
  - cbn [term_fits every List.length]. split;[exact W|]. split;[unfold fits_size;lia|].
    exact (conj X (conj Y I)).
  - eapply planned_call;[reflexivity| |exact (division_factory E M n a w s o x y B Get W X Y)].
    constructor;[apply planned_name;exact (recognize_primitive_sound E sc env M n a a w s name o Clear Op)|].
    constructor;[apply planned_cell;[discriminate|exact Name]|].
    constructor;[exact Left|]. constructor;[exact Right|constructor].
Qed.

Definition division_equation w s :=
  PEq (TInt w s)
    (ip AddWrap w s (ip MulWrap w s (ip OQuot w s (Var 1) (Var 0)) (Var 0))
      (ip ORem w s (Var 1) (Var 0))) (Var 1).

Lemma division_resolves : forall sc, division_scope sc ->
  recognize_primitive sc "PrimOp::AddWrap" = Some AddWrap /\
  recognize_primitive sc "PrimOp::MulWrap" = Some MulWrap /\
  recognize_primitive sc "PrimOp::Quotient" = Some OQuot /\
  recognize_primitive sc "PrimOp::Remainder" = Some ORem /\ type_resolves sc.
Proof.
  intros sc. unfold division_scope,division_names,type_resolves.
  generalize (recognize_primitive sc "PrimOp::AddWrap"),
    (recognize_primitive sc "PrimOp::MulWrap"),(recognize_primitive sc "PrimOp::Quotient"),
    (recognize_primitive sc "PrimOp::Remainder"),(resolved kernel_names sc (TyName "Type" [])).
  intros * H. injection H as A B C D E. now repeat split.
Qed.

Lemma division_row : forall w s, int_ty_ok w s = true ->
  IntFacts.int_row 9 [TInt w s] = Some (iall2 w s (division_equation w s)).
Proof. intros * OK. cbn [IntFacts.int_row]. now rewrite OK. Qed.

Theorem division_schedule : forall E sc env M n F a w s d,
  below n M -> division_input env M a w s -> division_scope sc ->
  planned_prop E sc env M n F (S (S (S (S d)))) (equation_call division_args)
    (division_equation w s).
Proof.
  intros * B Input Scope.
  destruct (division_resolves _ Scope) as (Add & Mul & Quot & Rem & TypeName).
  pose proof (planned_int_index E sc env M n F) as VarAt.
  pose proof (planned_integer_pair E sc env M n F a w s) as Pair.
  pose proof (Pair d "PrimOp::Quotient" OQuot _ _ _ _ B Input Quot
    (VarAt d 1%Z B eq_refl) (VarAt d 0%Z B eq_refl)) as Q.
  pose proof (Pair (S d) "PrimOp::MulWrap" MulWrap _ _ _ _ B Input Mul Q
    (VarAt (S d) 0%Z B eq_refl)) as Prod.
  pose proof (Pair (S d) "PrimOp::Remainder" ORem _ _ _ _ B Input Rem
    (VarAt (S d) 1%Z B eq_refl) (VarAt (S d) 0%Z B eq_refl)) as R.
  pose proof (Pair (S (S d)) "PrimOp::AddWrap" AddWrap _ _ _ _ B Input Add Prod R) as Total.
  destruct Input as [Name [Get [W Clear]]].
  exact (braced_equality E sc env M n F (S (S (S d))) "t" (RLoc a) w s _ _ _ _
    B TypeName (named_cell E sc env M "t" a ltac:(discriminate) Name) Get W Total
    (VarAt (S (S (S d))) 1%Z B eq_refl)).
Qed.
