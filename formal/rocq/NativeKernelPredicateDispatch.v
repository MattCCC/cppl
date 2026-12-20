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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The comparison flag is the polarity after the possible second
   inversion for NotEqual. Other terms retain the stripped polarity. *)
Inductive predicate_case :=
| CompareCase (o : op) (w : nat) (s : bool) (x y : term) (positive : bool)
| TermCase (x : term) (positive : bool).

Definition predicate_branch t b :=
  match t with
  | Prim OEq w s [x;y] => CompareCase OEq w s x y b
  | Prim ONe w s [x;y] => CompareCase ONe w s x y (negb b)
  | _ => TermCase t b
  end.
Definition stripped_branch c b :=
  let '(t,p) := strip_not c b in predicate_branch t p.

Definition branch_args branch :=
  match branch with
  | CompareCase _ _ _ _ _ true => pred_direct
  | CompareCase _ _ _ _ _ false => pred_negative
  | TermCase _ _ => pred_general
  end.

Definition branch_fact branch :=
  match branch with
  | CompareCase _ w s x y true => PEq (TInt w s) x y
  | CompareCase _ w s x y false => PEq u1 (compare_terms w s x y) (Lit 1 false 0)
  | TermCase t b => PEq u1 t (Lit 1 false (bool_digit b))
  end.

Lemma branch_meaning : forall t b,
  branch_fact (predicate_branch t b) = statement_of t b.
Proof.
  intros t b. destruct t as [| | |o w s ts| | | |];try reflexivity.
  destruct o;try reflexivity;destruct ts as [|x [|y [|z ts]]];try reflexivity;destruct b;reflexivity.
Qed.

Theorem predicate_branch_fact : forall c b, branch_fact (stripped_branch c b) = pred c b.
Proof.
  intros *;unfold stripped_branch,pred. destruct (strip_not c b) as [t p]. exact (branch_meaning t p).
Qed.

Lemma branch_is_parsed : forall branch, In (comparison_id,branch_args branch) (by_function pred_sites).
Proof.
  intros [o w s x y []|x b]; rewrite predicate_code;cbn [branch_args In];auto.
Qed.

Definition predicate_frame env M branch :=
  match branch with
  | CompareCase o w s x y b =>
    (exists p, comparison_frame env M p o w s x y) /\
    positive_local env M b /\
    (if b then True else primitive_clear env /\ assoc "kBoolean" env = None)
  | TermCase t b => condition_frame env M t b
  end.

Theorem predicate_inputs : forall E sc env M j branch,
  below j M -> predicate_scope sc -> predicate_frame env M branch ->
  exists T x y, branch_fact branch = PEq T x y /\
    pred_inputs E sc env M j (branch_args branch) T x y.
Proof.
  intros * B Scope Frame. destruct branch as [o w s x y []|t p].
  - destruct Frame as [[a F] _]. exists (TInt w s),x,y. split;[reflexivity|].
    exact (direct_inputs E sc env M j a o w s x y Scope F).
  - destruct Frame as [[a F] [_ [Clear Plain]]].
    exists u1,(compare_terms w s x y),(Lit 1 false 0). split;[reflexivity|].
    exact (negative_inputs E sc env M j a o w s x y B Scope Clear Plain F).
  - exists u1,t,(Lit 1 false (bool_digit p)). split;[reflexivity|].
    exact (general_inputs E sc env M j t p B Scope Frame).
Qed.
