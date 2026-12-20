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
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesVerified NativeKernelNanSites NativeKernelNanLocals NativeKernelBracedInteger.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floating_term_id := term_header "Term::float_primitive" 0.
Definition ordinary_term_id := term_header "Term::primitive" 0.
Definition float_type_expr := ECall (EFunction (type_header "Type::floating" 0)) [EId "f" []].
Definition move_name_expr x := ECall (EId "std::move" []) [EId x []].
Definition moving_terms (two : bool) :=
  if two then [move_name_expr "a";move_name_expr "b"] else [move_name_expr "a"].
Definition floating_arguments two := [EId "op" [];float_type_expr;EList (moving_terms two)].
Definition less_arguments := [EId "PrimOp::LessEqual" [];EId "n" [];EList [row_index 1;row_index 0]].
Definition cast_operand z := nan_test "FloatOp::FOfInt" (row_index z).
Definition compare_arguments :=
  [EId "FloatOp::FLe" [];EId "f" [];cast_operand 1;cast_operand 0].
Definition true_expr e := ECall (EFunction (floats "is1" 0)) [e].
Definition monotone_arguments :=
  [true_expr (ECall (EFunction ordinary_term_id) less_arguments);
   true_expr (ECall (EFunction (floats "f2" 0)) compare_arguments)].
Definition trunc_arguments := [EId "FloatOp::FTrunc" [];EId "t" [];EList [cast_operand 0]].
Definition round_trip_arguments :=
  [EId "t" [];ECall (EFunction floating_term_id) trunc_arguments;row_index 0].
Definition induction_tail := ECall (EFunction premise_imp) [EId "body" [];move_name_expr "next"].
Definition induction_clause := ECall (EFunction premise_imp) [move_name_expr "range";induction_tail].
Definition induction_arguments := [type_expr (EId "binder" []);induction_clause].

Theorem after_types_code : by_function after_types =
  [(floating_term_id,floating_arguments false);(floating_term_id,floating_arguments true);
   (nan_id,monotone_arguments);(equation_id,round_trip_arguments);(universal_id,induction_arguments)].
Proof. vm_compute. reflexivity. Qed.

Theorem after_types_owners : owner_sizes (fun _ => after_types) =
  [("f1",1);("f2",1);("float_row_from",2);("induction_step",1)].
Proof. vm_compute. reflexivity. Qed.

Theorem after_types_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (after_types id f) ->
  (i = floating_term_id /\ exists two, es = floating_arguments two) \/
  (i = nan_id /\ es = monotone_arguments) \/
  (i = equation_id /\ es = round_trip_arguments) \/
  (i = universal_id /\ es = induction_arguments).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function after_types)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite after_types_code in Member.
  destruct Member as [H|[H|[H|[H|[H|[]]]]]];injection H as <- <-.
  - left. split;[reflexivity|now exists false].
  - left. split;[reflexivity|now exists true].
  - right;left;now split.
  - right;right;left;now split.
  - right;right;right;now split.
Qed.
