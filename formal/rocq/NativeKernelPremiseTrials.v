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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition check_trials E sc env k :=
  [fact_arg E sc env (premise_evidence k);fact_arg E sc env check_depth].

Lemma check_no_moves : forall E sc env M k, check_setup env M k ->
  let us := fact_args E sc env (premise_args k) in
  all_spent us = [] /\ trials false us = map (fun u => ([],u)) (check_trials E sc env k).
Proof.
  intros * [_ [_ [_ Cells]]].
  destruct (stable_check_cell E sc env M "context" ltac:(discriminate)
    (Cells _ (or_introl eq_refl))) as [C _].
  destruct (stable_check_cell E sc env M "locals" ltac:(discriminate)
    (Cells _ (or_intror (or_introl eq_refl)))) as [L _].
  destruct (stable_check_cell E sc env M "assumptions" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_introl eq_refl))))) as [S _].
  destruct (stable_check_cell E sc env M "limits" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as [T _].
  cbv zeta. unfold fact_args,call_roles,premise_args. cbn [roles_in].
  rewrite C,L,S,T. destruct k; split; reflexivity.
Qed.

Lemma check_trial_read : forall E sc env M k n d, check_setup env M k -> below n M -> 2 <= d ->
  Forall (harmless_at d (State M n)) (check_trials E sc env k).
Proof.
  intros * [_ [Box [[p [z [Name Get]]] _]]] B D.
  destruct (evidence_read E sc env M k Box) as [_ R].
  pose proof (named_constant E sc env M _ _ (depth_read E sc env M p z Name Get)) as A.
  apply (harmless_stable (live_heap M)); [exact (conj eq_refl B)| |].
  - repeat constructor.
  - constructor; [exact (R d D)|]. constructor;[now apply freeze_read|constructor].
Qed.

Lemma premise_source : forall E sc env M n i k d, check_setup env M k -> below n M -> 2 <= d ->
  let us := fact_args E sc env (premise_args k) in
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env (ECall (EFunction i) (premise_args k)) d (State M n) =
  in_turn false us (kernel E i) d (NativeCxxOrderBridge.begun us (State M n)).
Proof.
  intros * Ready B D us. destruct (check_no_moves E sc env M k Ready) as [Clean _].
  destruct (check_arguments E sc env M k Ready) as [Keep _].
  destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E i) (State M n) Clean)
    as (order & run & Plan & Same).
  assert (Live : live_heap M (NativeCxxOrderBridge.begun us (State M n))).
  { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
    - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r n))).
    - exact (conj eq_refl B). }
  assert (One : at_most_one (live_heap M) (map (at_depth d) us)).
  { destruct Ready as [_ [Box [[p [z [Name Get]]] Cells]]].
    destruct (Cells _ (or_introl eq_refl)) as [c Cc].
    destruct (Cells _ (or_intror (or_introl eq_refl))) as [l Cl].
    destruct (Cells _ (or_intror (or_intror (or_introl eq_refl)))) as [a Ca].
    destruct (Cells _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as [t Ct].
    destruct (named_cell E sc env M "context" c ltac:(discriminate) Cc) as [C Rc].
    destruct (named_cell E sc env M "locals" l ltac:(discriminate) Cl) as [L Rl].
    destruct (named_cell E sc env M "assumptions" a ltac:(discriminate) Ca) as [S Ra].
    destruct (named_cell E sc env M "limits" t ltac:(discriminate) Ct) as [T Rt].
    pose proof (named_constant E sc env M _ _ (depth_read E sc env M p z Name Get)) as Dp.
    destruct (evidence_read E sc env M k Box) as [_ Read].
    unfold us,fact_args,call_roles,premise_args. cbn [roles_in]. rewrite C,L,S,T.
    pose (arg := fact_arg E sc env).
    change (at_most_one (live_heap M) (map (at_depth d)
      [arg (EId "context" []);arg (EId "locals" []);arg (EId "assumptions" []);
       arg (ECall (EFunction (premise_callee k)) (premise_inputs k));
       arg (premise_evidence k);arg (EId "limits" []);arg check_depth])).
    left. split; [exact (freeze_read _ d _ (named_constant E sc env M _ _ (conj C Rc)))|].
    left. split; [exact (freeze_read _ d _ (named_constant E sc env M _ _ (conj L Rl)))|].
    left. split; [exact (freeze_read _ d _ (named_constant E sc env M _ _ (conj S Ra)))|].
    right. constructor; [exact (Read d D)|].
    constructor; [exact (freeze_read _ d _ (named_constant E sc env M _ _ (conj T Rt)))|].
    constructor; [exact (freeze_read _ d _ Dp)|constructor]. }
  transitivity (run (kernel E i) d (NativeCxxOrderBridge.begun us (State M n))).
  - exact (Same d).
  - exact (relative_at_depth _ _ d _ _ _ Plan One Keep (kernel E i) _ Live).
Qed.
