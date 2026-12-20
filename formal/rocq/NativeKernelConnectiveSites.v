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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive connective_kind := ImplicationCall | ConjunctionCall | DisjunctionCall.
Definition connect_id c := match c with
  | ImplicationCall => in_proposition "Proposition::implication" 0
  | ConjunctionCall => in_proposition "Proposition::conjunction" 0
  | DisjunctionCall => in_proposition "Proposition::disjunction" 0 end.
Definition connect_prop c := match c with
  | ImplicationCall => PImp | ConjunctionCall => PAnd | DisjunctionCall => POr end.
Definition connect_name c := match c with
  | ImplicationCall => "implication" | ConjunctionCall => "conjunction" | DisjunctionCall => "disjunction" end.
Definition branch_name c (rhs : bool) := match c with
  | ImplicationCall => if rhs then "conclusion" else "premise"
  | _ => if rhs then "right" else "left" end.
Definition branch_expr c rhs := EUn UDeref (EArrow (EId (connect_name c) []) (branch_name c rhs)).
Definition unchanged_args k e := [e;EId (param_name k) [];EId (under_name k) []].
Definition branch_call k c rhs :=
  ECall (EFunction (recursive_prop k)) (unchanged_args k (branch_expr c rhs)).
Definition connect_args k c := [branch_call k c false;branch_call k c true].

Definition recursive_term k := match k with
  | LiftBody => substitution_function "shift" 0
  | ReplaceBody => substitution_function "instantiate" 0 end.
Definition equal_id := in_proposition "Proposition::equality" 0.
Definition eq_field x := EMember (EId "equality" []) x.
Definition term_call k x := ECall (EFunction (recursive_term k)) (unchanged_args k (eq_field x)).
Definition equal_args k := [eq_field "type";term_call k "lhs";term_call k "rhs"].

Definition paired_sites id f := if transforming id then after_quantify id f else [].
Definition after_pairs id f := if transforming id then [] else after_quantify id f.
Definition paired_expected := flat_map (fun k =>
  map (fun c => (connect_id c,connect_args k c)) [ImplicationCall;ConjunctionCall;DisjunctionCall] ++
    [(equal_id,equal_args k)]) [LiftBody;ReplaceBody].

Lemma pairs_split : forall id f, after_quantify id f = paired_sites id f ++ after_pairs id f.
Proof.
  intros. unfold paired_sites,after_pairs. destruct (transforming id);[now rewrite app_nil_r|reflexivity].
Qed.

Theorem paired_exact : by_function paired_sites = paired_expected.
Proof. vm_compute. reflexivity. Qed.

Theorem paired_counts :
  (length (by_function paired_sites),length (by_function after_pairs)) = (8,47).
Proof. vm_compute. reflexivity. Qed.

Theorem paired_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (paired_sites id f) -> exists k,
  (exists c, i = connect_id c /\ es = connect_args k c) \/ (i = equal_id /\ es = equal_args k).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function paired_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite paired_exact in Member. unfold paired_expected in Member.
  apply in_flat_map in Member as [k [_ H]]. exists k. apply in_app_iff in H as [H|[H|[]]].
  - apply in_map_iff in H as [c [Eq _]]. injection Eq as <- <-. left. exists c; now split.
  - injection H as <- <-. right; now split.
Qed.
