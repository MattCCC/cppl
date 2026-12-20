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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelRelativeReads NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition check_setup env M k :=
  premise_frame env M k /\ boxed_evidence env M k /\
  (exists p z,cell_named env "depth" p /\ fetch M p = Some (V_index z)) /\
  (forall x, In x ["context";"locals";"assumptions";"limits"] -> exists p,cell_named env x p).

Lemma stable_named : forall E sc env M e r, named_argument E sc env M e r ->
  stable_read (live_heap M) (fact_arg E sc env e).
Proof. intros * H. apply stable_constant. exact (named_constant E sc env M e r H). Qed.

Lemma stable_check_cell : forall E sc env M x, x <> "std::is_same_v" ->
  (exists p, cell_named env x p) ->
  drops_self env (EId x []) = false /\
  stable_read (live_heap M) (fact_arg E sc env (EId x [])).
Proof.
  intros * Ne [p H]. pose proof (named_cell E sc env M x p Ne H) as R.
  split; [exact (proj1 R)|exact (stable_named E sc env M _ _ R)].
Qed.

Lemma check_arguments : forall E sc env M k, check_setup env M k ->
  let us := fact_args E sc env (premise_args k) in
  Forall (maintains (live_heap M)) us /\
  exists bound, forall d,bound <= d -> at_most_one (live_heap M) (map (at_depth d) us).
Proof.
  intros * [Frame [Box [[p [z [Name Get]]] Cells]]].
  destruct (stable_check_cell E sc env M "context" ltac:(discriminate)
    (Cells _ (or_introl eq_refl))) as [C A].
  destruct (stable_check_cell E sc env M "locals" ltac:(discriminate)
    (Cells _ (or_intror (or_introl eq_refl)))) as [L B].
  destruct (stable_check_cell E sc env M "assumptions" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_introl eq_refl))))) as [S F].
  destruct (stable_check_cell E sc env M "limits" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as [T G].
  pose proof (stable_named E sc env M _ _ (depth_read E sc env M p z Name Get)) as D.
  destruct (evidence_read E sc env M k Box) as [Keep Read].
  cbv zeta. unfold fact_args,call_roles,premise_args. cbn [roles_in].
  rewrite C,L,S,T.
  pose (arg := fact_arg E sc env).
  apply (stable_around (live_heap M)
    [arg (EId "context" []);arg (EId "locals" []);arg (EId "assumptions" [])]
    (arg (ECall (EFunction (premise_callee k)) (premise_inputs k)))
    [arg (premise_evidence k);arg (EId "limits" []);arg check_depth]).
  - constructor; [exact A|]. constructor; [exact B|]. constructor; [exact F|constructor].
  - exact (premise_builder_frame E sc env M k Frame).
  - constructor; [split; [exact Keep|exists 2;exact Read]|].
    constructor; [exact G|]. constructor; [exact D|constructor].
Qed.
