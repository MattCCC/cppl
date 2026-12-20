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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floating_equality es :=
  match es with EBraced _ [EId "kBit" []] :: _ => true | _ => false end.

Definition division_names sc :=
  (recognize_primitive sc "PrimOp::AddWrap", recognize_primitive sc "PrimOp::MulWrap",
   recognize_primitive sc "PrimOp::Quotient", recognize_primitive sc "PrimOp::Remainder",
   resolved kernel_names sc (TyName "Type" [])).
Definition division_scope sc :=
  division_names sc = (Some AddWrap,Some MulWrap,Some OQuot,Some ORem,Some (RClass C_Type)).

Definition negation_scope sc :=
  bit_scope sc /\ recognize_op sc "FloatOp::FNeg" = Some FNeg.

Definition equation_signature sc es :=
  if floating_equality es then inl (bit_signature sc,recognize_op sc "FloatOp::FNeg")
  else inr (division_names sc).
Definition equation_scopes (fn : positive * func) :=
  map (fun p => equation_signature (scope_of (snd fn)) (snd p)) (equation_sites (fst fn) (snd fn)).
Theorem equation_lookup : flat_map equation_scopes kernel_functions =
  [inl ((Some (RClass C_Type), [], None, Some (enc_int 1 1)),Some FNeg);
   inr (Some AddWrap,Some MulWrap,Some OQuot,Some ORem,Some (RClass C_Type))].
Proof. vm_compute. reflexivity. Qed.

Theorem equation_resolves : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (equation_sites id f) ->
  if floating_equality es then negation_scope (scope_of f) else division_scope (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (equation_signature (scope_of f) es) (flat_map equation_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold equation_scopes.
    apply in_map_iff. exists (i,es). now split. }
  rewrite equation_lookup in Member. unfold equation_signature in Member.
  destruct (floating_equality es);destruct Member as [H|[H|[]]];try discriminate.
  - unfold negation_scope,bit_scope. revert H.
    generalize (bit_signature (scope_of f)),(recognize_op (scope_of f) "FloatOp::FNeg").
    intros b o H. injection H as A B. split;[exact (eq_sym A)|exact (eq_sym B)].
  - unfold division_scope. revert H. generalize (division_names (scope_of f)).
    intros names H. injection H as A. exact (eq_sym A).
Qed.
