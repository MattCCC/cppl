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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Objects reached by the induction and existential branches in check_under. *)
Inductive premise_frame env M : premise_kind -> Prop :=
| InductionFrame : forall k a b t w s P,
    (k = BaseCase \/ (k = StepCase /\ (int_ok w = true /\ s = false \/ w = 0 /\ s = true))) ->
    cell_named env "type" a -> fetch M a = Some (V_int w s) ->
    cell_named env "motive" b -> fetch M b = Some (VOpt t (Some (enc_of_prop P))) ->
    fits_width w -> prop_fits P -> premise_frame env M k
| ExistentialFrame : forall a q b T P Q,
    cell_named env "existential" a -> fetch M a = Some (VPtr (Some q)) ->
    fetch M q = Some (VObj C_Exists [(F_binder,enc_ty T);(F_body,box (enc_of_prop P))]) ->
    cell_named env "proposition" b -> fetch M b = Some (enc_of_prop Q) ->
    ty_fits T -> prop_fits P -> prop_fits Q -> premise_frame env M OpenCase.

Lemma premise_operands : forall E sc env M k, premise_frame env M k ->
  exists x y a b, premise_inputs k = [x;y] /\
    named_argument E sc env M x a /\ named_argument E sc env M y b /\ premise_data M k a b.
Proof.
  intros * H. destruct H as [k a b t w s P Case A Get B Opt W Fit|a q b T P Q A Ptr Get B Read Ty F G].
  - destruct (named_optional E sc env M "motive" b t (enc_of_prop P) ltac:(discriminate) B Opt)
      as [q [Val R]].
    pose proof (named_cell E sc env M "type" a ltac:(discriminate) A) as L.
    destruct Case as [->|[-> Ok]]; do 4 eexists; split; [reflexivity| |reflexivity|];
      split; [exact L| |exact L|]; split; [exact R| |exact R|].
    + exact (BaseData M (RLoc a) (RLoc q) w s P Get Val W Fit).
    + exact (StepData M (RLoc a) (RLoc q) w s P Get Val W Fit Ok).
  - do 4 eexists. split; [reflexivity|].
    split; [exact (named_pointee E sc env M "existential" a q ltac:(discriminate) A Ptr)|].
    split; [exact (named_cell E sc env M "proposition" b ltac:(discriminate) B)|].
    exact (OpenData M (RLoc q) (RLoc b) T P Q Get Read Ty F G).
Qed.

Lemma premise_builder_frame : forall E sc env M k, premise_frame env M k ->
  maintains (live_heap M)
    (fact_arg E sc env (ECall (EFunction (premise_callee k)) (premise_inputs k))).
Proof.
  intros * H. destruct (premise_operands E sc env M k H) as [x [y [a [b [Args [A [B Data]]]]]]].
  intros d [N j] t r [Same Good] Step. cbn in Same, Good. subst N.
  unfold fact_arg,argument_role in Step. cbn [operand_of act] in Step.
  rewrite direct_with_modes, Args in Step. cbn [filter] in Step.
  rewrite (proj1 A), (proj1 B) in Step. cbn [negb] in Step.
  assert (Modes : modes_for (param_kinds kernel_tables) (premise_callee k) [x;y] = None).
  { rewrite <- Args. destruct k; vm_compute; reflexivity. }
  rewrite Modes in Step.
  exact (two_reads_preserve E sc env M _ x y a b A B (premise_preserves E M k a b Data)
    d j t r Good Step).
Qed.
