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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Heap-relative single-action order. A stable operand need only be
   constant on states satisfying the invariant. A successful action
   must reestablish it before the other reads. *)
Section Relative.
Variable P : state -> Prop.
Definition constant_on u :=
  exists r, forall d s, P s -> act u d s = Some (Returned s r).
Definition maintains u :=
  forall d s t r, P s -> act u d s = Some (Returned t r) -> P t.

Fixpoint at_most_one (us : list operand) : Prop :=
  match us with
  | [] => True
  | u::tail => (constant_on u /\ at_most_one tail) \/ Forall constant_on tail
  end.

Lemma constant_maintains : forall u, constant_on u -> maintains u.
Proof.
  intros u [r Run] d s t a Before Step. rewrite Run in Step by assumption.
  now injection Step as <- <-.
Qed.

Lemma constants_only : forall us, Forall constant_on us -> at_most_one us.
Proof. intros [|u us] All; [exact I|right;now inversion All]. Qed.

Lemma select_relative : forall left u right, at_most_one (left ++ u::right) ->
  (constant_on u \/ Forall constant_on left) /\ at_most_one (left ++ right).
Proof.
  induction left as [|x left IH]; intros u right H.
  - split; [right;constructor|]. destruct H as [[_ H]|Rest]; [exact H|now apply constants_only].
  - destruct H as [[X Tail]|Others].
    + destruct (IH _ _ Tail) as [[U|L] R].
      * split; [left;exact U|left;auto].
      * split; [right;now constructor|left;auto].
    + apply Forall_app in Others as [L Us]. inversion Us; subst.
      split; [now left|right;now apply Forall_app].
Qed.

Lemma relative_first : forall A left u right,
  Forall maintains left -> maintains u -> (constant_on u \/ Forall constant_on left) ->
  forall (k : list rv -> exec A) d s, P s ->
  in_turn false (left ++ u::right) k d s =
    chain (act u) (fun r => in_turn false (left ++ right)
      (fun rs => k (put_result (length left) r rs))) d s.
Proof.
  intros A left. induction left as [|x xs IH]; intros u right Kept Keep H k d s Good; [reflexivity|].
  apply Forall_cons_iff in Kept as [X Rest]. cbn [app in_turn]. unfold chain at 1.
  destruct H as [[r Constant]|All].
  - unfold chain at 1. rewrite Constant by assumption. unfold chain at 1.
    destruct (act x d s) as [[t a| | |]|] eqn:Step; try reflexivity.
    pose proof (X _ _ _ _ Good Step) as Next.
    rewrite (IH u right Rest Keep (or_introl (ex_intro _ r Constant)) _ _ _ Next).
    unfold chain at 1. rewrite Constant by assumption. reflexivity.
  - inversion All as [|a rest [r First] Tail]; subst. rewrite First by assumption.
    rewrite (IH _ _ Rest Keep (or_intror Tail) _ _ _ Good). unfold chain at 1 2.
    destruct (act u d s) as [[t b| | |]|] eqn:Step; try reflexivity.
    unfold chain at 1. rewrite First by (exact (Keep _ _ _ _ Good Step)). reflexivity.
Qed.

Theorem relative_order : forall A us order run,
  arranged A us order run -> at_most_one us -> Forall maintains us ->
  forall k d s, P s -> run k d s = in_turn false us k d s.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run Pick IH];
    intros H All k d s Good; [reflexivity|].
  destruct (select_relative left u right H) as [Choice Tail].
  apply Forall_app in All as [L R]. apply Forall_cons_iff in R as [U R].
  rewrite (relative_first A _ _ _ L U Choice _ _ _ Good). unfold chain at 1 2.
  destruct (act u d s) as [[t b| | |]|] eqn:Step; try reflexivity.
  apply IH; [exact Tail|now apply Forall_app|exact (U _ _ _ _ Good Step)].
Qed.
End Relative.
