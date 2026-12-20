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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition equation_id := prop_header "Proposition::equality" 0.
Definition equation_test (p : site) := calling equation_id p &&
  match snd p with EBraced _ _ :: _ => true | _ => false end.
Definition equation_sites id f := filter equation_test (after_existential id f).
Definition after_equations id f := filter (fun p => negb (equation_test p)) (after_existential id f).
Definition predicate_call e := nan_test "predicate" e.
Definition negated_input := nan_test "FloatOp::FNeg" (row_index 0).
Definition negation_args :=
  [type_expr bit_argument;predicate_call negated_input;predicate_call (row_index 0)].

Definition int_index z := variable_call (ints "var" 0) z.
Definition int_binary_expr x a b := ECall (EFunction (ints "p2" 0)) [EId x [];EId "t" [];a;b].
Definition qr_input x := int_binary_expr x (int_index 1) (int_index 0).
Definition qr_multiply := int_binary_expr "PrimOp::MulWrap" (qr_input "PrimOp::Quotient") (int_index 0).
Definition qr_add := int_binary_expr "PrimOp::AddWrap" qr_multiply (qr_input "PrimOp::Remainder").
Definition division_args := [type_expr (EId "t" []);qr_add;int_index 1].

Lemma equation_divide : forall id f, Permutation (after_existential id f)
  (equation_sites id f ++ after_equations id f).
Proof. intros. exact (separate_sites equation_test (after_existential id f)). Qed.

Theorem equation_code : by_function equation_sites =
  [(equation_id,negation_args);(equation_id,division_args)].
Proof. vm_compute. reflexivity. Qed.

Theorem equation_owners : owner_sizes (fun _ => equation_sites) =
  [("negation_keeps",1);("int_row",1)].
Proof. vm_compute. reflexivity. Qed.

Lemma equation_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (equation_sites id f) ->
  i = equation_id /\ (es = negation_args \/ es = division_args).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function equation_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite equation_code in Member.
  destruct Member as [H|[H|[]]];injection H as <- <-;auto.
Qed.
