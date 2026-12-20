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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma part_place : forall M p st v w, fetch M p = Some v -> step_get st v = Some w ->
  exists q, fetch M q = Some w /\ root q = root p /\
    forall d n, part p st d (State M n) = Some (Returned (State M n) q).
Proof.
  intros * Get Next. pose proof Get as Whole. unfold fetch in Get.
  destruct (lookup (root p) M) as [c|] eqn:Cell; [|discriminate].
  destruct (current p c) eqn:Alive; [|discriminate].
  exists (extend (generation c) p st). split; [eapply fetch_extend; eauto|].
  split; [reflexivity|]. intros. unfold part. cbn [memory]. now rewrite Cell,Alive.
Qed.

Lemma live_box_location : forall E M p v, fetch M p = Some (box v) ->
  exists q, fetch M q = Some v /\ root q = root p /\
    forall d n, 2 <= d ->
    dereference (kernel E) (stars kernel_tables) (RLoc p) d (State M n) =
      Some (Returned (State M n) (RLoc q)).
Proof.
  intros * Box. assert (Own : fetch M (member p F_own) = Some (VUniq (Some v)))
    by (eapply fetch_member; [exact Box|reflexivity]).
  destruct (part_place M _ POwn _ v Own eq_refl) as [q [At [Root Part]]].
  exists q. split; [exact At|]. split; [exact Root|]. intros d n Size.
  unfold dereference. cbn [read]. unfold chain at 1. unfold load. cbn [memory]. rewrite Box.
  exact (box_read_depth E M p v q d n Size Box Own (Part d n)).
Qed.

Lemma named_cell : forall E sc env M x p, x <> "std::is_same_v" ->
  cell_named env x p -> named_argument E sc env M (EId x []) (RLoc p).
Proof.
  intros * Ne [t [Obj|Ref]]; split;
    [cbn [drops_self];now rewrite Obj| |cbn [drops_self];now rewrite Ref|];
    intros d n; unfold fact_arg,argument_role; cbn [operand_of act]; rewrite eval_name;
    rewrite (proj2 (String.eqb_neq _ _) Ne); unfold variable_named; first [now rewrite Obj|now rewrite Ref].
Qed.

Lemma named_pointee : forall E sc env M x p q, x <> "std::is_same_v" ->
  cell_named env x p -> fetch M p = Some (VPtr (Some q)) ->
  named_argument E sc env M (EUn UDeref (EId x [])) (RLoc q).
Proof.
  intros * Ne Cell Get. destruct (named_cell E sc env M x p Ne Cell) as [_ Eval].
  split; [reflexivity|]. intros d n.
  unfold fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_unary.
  unfold chain at 1. rewrite Eval.
  cbv beta iota zeta delta [dereference read load memory chain pointee NativeCxxMachine.ret].
  rewrite Get. cbv beta iota zeta. now rewrite Get.
Qed.

Lemma named_optional : forall E sc env M x p t v, x <> "std::is_same_v" ->
  cell_named env x p -> fetch M p = Some (VOpt t (Some v)) ->
  exists q, fetch M q = Some v /\
    named_argument E sc env M (EUn UDeref (EId x [])) (RLoc q).
Proof.
  intros * Ne Cell Get.
  destruct (part_place M p PSome _ v Get eq_refl) as [q [At [_ Part]]].
  exists q. split; [exact At|]. destruct (named_cell E sc env M x p Ne Cell) as [_ Eval].
  split; [reflexivity|]. intros d n.
  unfold fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_unary.
  unfold chain at 1. rewrite Eval.
  cbv beta iota zeta delta [dereference read load memory chain pointee NativeCxxMachine.ret].
  rewrite Get. cbv beta iota zeta. rewrite Get. cbv beta iota zeta. now rewrite Part.
Qed.
