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
From CppL Require Import NativeKernelEqualityPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_site p := (calling nan_id p || calling equation_id p)%bool.
Definition comparison_sites id f := filter comparison_site (after_types id f).
Definition after_comparisons id f := filter (fun p => negb (comparison_site p)) (after_types id f).
Lemma compare_divide : forall id f, Permutation (after_types id f)
  (comparison_sites id f ++ after_comparisons id f).
Proof. intros. exact (separate_sites comparison_site (after_types id f)). Qed.

Theorem compare_code : by_function comparison_sites =
  [(nan_id,monotone_arguments);(equation_id,round_trip_arguments)].
Proof. vm_compute. reflexivity. Qed.

Theorem compare_owners : owner_sizes (fun _ => comparison_sites) = [("float_row_from",2)].
Proof. vm_compute. reflexivity. Qed.

Theorem compare_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (comparison_sites id f) ->
  (i = nan_id /\ es = monotone_arguments) \/ (i = equation_id /\ es = round_trip_arguments).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function comparison_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite compare_code in Member.
  destruct Member as [H|[H|[]]];injection H as <- <-;[left|right];now split.
Qed.

Definition comparison_signature sc :=
  (recognize_op sc "FloatOp::FOfInt",recognize_op sc "FloatOp::FLe",
   recognize_op sc "FloatOp::FTrunc",recognize_primitive sc "PrimOp::LessEqual").
Definition comparison_scopes (fn : positive * func) :=
  map (fun _ => comparison_signature (scope_of (snd fn))) (comparison_sites (fst fn) (snd fn)).
Definition comparison_names := (Some FOfInt,Some FLe,Some FTrunc,Some OLe).

Theorem comparison_lookup : flat_map comparison_scopes kernel_functions =
  [comparison_names;comparison_names].
Proof. vm_compute. reflexivity. Qed.

Theorem comparison_resolves : forall id f p, In (id,f) kernel_functions ->
  In p (comparison_sites id f) -> comparison_signature (scope_of f) = comparison_names.
Proof.
  intros * Owner Site.
  assert (Member : In (comparison_signature (scope_of f)) (flat_map comparison_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold comparison_scopes.
    apply in_map_iff. exists p. now split. }
  rewrite comparison_lookup in Member.
  destruct Member as [H|[H|[]]]; exact (eq_sym H).
Qed.

Definition comparison_class id f := equation_class id f ++ comparison_sites id f.
Definition comparison_checked id f := equation_checked id f ++ comparison_sites id f.

Lemma comparison_split : forall id f, Permutation (body_sites f)
  (format_body id f ++ comparison_class id f ++ after_comparisons id f).
Proof.
  intros id f. transitivity (format_body id f ++ equation_class id f ++ after_types id f).
  - exact (format_split id f).
  - unfold comparison_class. rewrite <- app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. exact (compare_divide id f).
Qed.

Theorem comparison_partition : Permutation direct_calls
    (by_function (fun id f => format_body id f ++ comparison_class id f) ++ by_function after_comparisons).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (comparison_split id f). Qed.

Theorem comparison_totals :
  (length direct_calls,length (by_function format_body),length (by_function comparison_class),
    length (by_function after_comparisons),length (by_function comparison_checked)) = (956,854,102,0,110).
Proof. vm_compute. reflexivity. Qed.

Lemma comparison_class_checked : forall id f p,
  In p (comparison_class id f) -> In p (comparison_checked id f).
Proof.
  intros * Member. apply in_app_iff in Member as [N|New]; apply in_or_app;
    [left;exact (equation_class_checked _ _ _ N)|now right].
Qed.

(* The comparisons were the last sites the classes before had left: the calls
   of f1, f2 and induction_step that stood behind them are static move sites
   on the text that names the type before the call. *)
Theorem after_comparisons_code : by_function after_comparisons = [].
Proof. vm_compute. reflexivity. Qed.
