From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
From CppL Require Import NativeKernelComparisonInputs.
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
From CppL Require Import NativeKernelNegativeEquality NativeKernelCondition.
From CppL Require Import NativeKernelPredicateDispatch NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelPredicateRuns NativeKernelSizes.
From CppL Require NativeKernelLinear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_place g p := extend g (member p F_node) (PAlt 3).
Definition first_argument g p := extend g (member (comparison_place g p) F_arguments) (PIdx 0).

Lemma comparison_object : forall M p c o w s ts,
  lookup (root p) M = Some c -> fetch M p = Some (enc_of_term (Prim o w s ts)) ->
  fetch M (comparison_place (generation c) p) = Some (NativeKernelLinear.enc_prim o w s ts).
Proof.
  intros * Root Get. rewrite enc_term_prim in Get.
  pose proof (fetch_member M p F_node _ (VAlt 3 (NativeKernelLinear.enc_prim o w s ts))
    Get eq_refl) as Node.
  exact (fetch_extend M (member p F_node) (PAlt 3) _ (NativeKernelLinear.enc_prim o w s ts)
    c Root Node eq_refl).
Qed.

Lemma not_argument : forall M p c w s x,
  lookup (root p) M = Some c -> fetch M p = Some (enc_of_term (Prim ONot w s [x])) ->
  fetch M (first_argument (generation c) p) = Some (enc_of_term x).
Proof.
  intros * Root Get.
  pose proof (comparison_object M p c ONot w s [x] Root Get) as Obj.
  pose proof (fetch_member M _ F_arguments _ (VVec (RClass C_Term) [enc_of_term x])
    Obj eq_refl) as Vec.
  exact (fetch_extend M (member (comparison_place (generation c) p) F_arguments)
    (PIdx 0) _ (enc_of_term x) c Root Vec eq_refl).
Qed.

Lemma first_argument_path : forall g p, root (first_argument g p) = root p /\
  path (first_argument g p) =
    path p ++ [PField F_node;PAlt 3;PField F_arguments;PIdx 0].
Proof.
  intros. split;[reflexivity|]. unfold first_argument,comparison_place,extend,member.
  cbn [path]. now rewrite <- !app_assoc.
Qed.

Lemma live_version : forall M p c v, lookup (root p) M = Some c ->
  fetch M p = Some v -> version p = None \/ version p = Some (generation c).
Proof.
  intros * Root Get. unfold fetch,current in Get. rewrite Root in Get.
  destruct (version p) as [g|];[|now left].
  destruct (Nat.eqb g (generation c)) eqn:Eq;[|discriminate].
  apply Nat.eqb_eq in Eq. now right;subst.
Qed.

Theorem not_generation : forall M p c v, lookup (root p) M = Some c ->
  fetch M p = Some v ->
  version (comparison_place (generation c) p) = Some (generation c) /\
  version (first_argument (generation c) p) = Some (generation c).
Proof.
  intros * Root Get. unfold first_argument,comparison_place,extend,member.
  cbn [version is_dynamic]. destruct (live_version M p c v Root Get) as [-> | ->];auto.
Qed.
