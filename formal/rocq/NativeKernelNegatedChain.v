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
From CppL Require Import NativeKernelNegatedPlaces.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive not_chain (g : nat) : place -> term -> bool -> place -> term -> bool -> nat -> Prop :=
| stop_at p d b : negated d = None -> not_chain g p d b p d b 0
| step_into p w s d b q x r n :
    not_chain g (first_argument g p) d (negb b) q x r n ->
    not_chain g p (Prim ONot w s [d]) b q x r (S n).

Lemma not_walk : forall g c b p, exists q d r n, not_chain g p c b q d r n.
Proof.
  intros g c b p. remember (term_size c) as m.
  revert c b p Heqm. induction m as [|m IH];intros c b p H.
  - destruct c;discriminate.
  - destruct (negated c) as [x|] eqn:Step.
    + destruct c as [| | |o w s ts| | | |];try discriminate.
      destruct o;try discriminate. destruct ts as [|d [|y ys]];try discriminate.
      cbn [term_size fold_right] in H.
      destruct (IH d (negb b) (first_argument g p) ltac:(lia)) as (q & a & r & n & Walk).
      exists q,a,r,(S n). now constructor.
    + exists p,c,b,0. now constructor.
Qed.

Lemma not_walk_result : forall g p c b q d r n, not_chain g p c b q d r n ->
  strip_not c b = (d,r) /\ negated d = None /\
  term_size c = n + term_size d /\ root q = root p /\
  List.length (path q) = List.length (path p) + 4*n.
Proof.
  intros * Walk. induction Walk.
  - split;[now apply strip_plain|]. repeat split;auto;lia.
  - destruct IHWalk as (Strip & Stop & Size & Root & Depth).
    destruct (first_argument_path g p) as [R Path]. rewrite R in Root.
    rewrite Path,length_app in Depth. cbn [List.length] in Depth.
    split;[exact Strip|]. split;[exact Stop|]. cbn [term_size fold_right]. split;[lia|]. split;[exact Root|lia].
Qed.

Theorem not_walk_live : forall M cell p c b q d r n,
  lookup (root p) M = Some cell -> fetch M p = Some (enc_of_term c) -> term_fits c ->
  not_chain (generation cell) p c b q d r n ->
  fetch M q = Some (enc_of_term d) /\ term_fits d /\
  (0 < n -> version q = Some (generation cell)).
Proof.
  intros * Root At Fit Walk.
  induction Walk.
  - split;[exact At|]. split;[exact Fit|]. intros;lia.
  - destruct Fit as [_ [_ [F _]]].
    pose proof (not_argument M p cell w s d Root At) as Next.
    specialize (IHWalk Root Next F).
    destruct IHWalk as [Get [D Pin]]. split;[exact Get|]. split;[exact D|].
    intros _. destruct n;[|apply Pin;lia]. inversion Walk;subst.
    exact (proj2 (not_generation M p cell _ Root At)).
Qed.
