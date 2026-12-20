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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint infer_parts (read : expr -> option part_value) es :=
  match es with
  | [] => Some []
  | e :: tail =>
    match read e, infer_parts read tail with
    | Some a, Some args => Some (a::args)
    | _,_ => None
    end
  end.

Fixpoint infer_tree fuel sc F e :=
  match infer_leaf sc F e with
  | Some a => Some a
  | None =>
    match fuel,e with
    | S d, ECall (EFunction i) es =>
      match infer_parts (infer_tree d sc F) es with
      | Some args => infer_build F i args
      | None => None end
    | _,_ => None
    end
  end.

Lemma infer_parts_exact : forall read es args, infer_parts read es = Some args <->
  Forall2 (fun e a => read e = Some a) es args.
Proof.
  intros read es args. split.
  - revert args. induction es as [|e es IH]; cbn [infer_parts]; intros args H.
    + injection H as <-. constructor.
    + destruct (read e) eqn:One; [|discriminate].
      destruct (infer_parts read es); [|discriminate]. injection H as <-.
      constructor; [exact One|now apply IH].
  - intros H. induction H; [reflexivity|]. cbn [infer_parts]. now rewrite H, IHForall2.
Qed.

Lemma infer_parts_mono : forall read read' es args,
  (forall e a, read e = Some a -> read' e = Some a) ->
  infer_parts read es = Some args -> infer_parts read' es = Some args.
Proof.
  intros read read' es args More Check.
  apply infer_parts_exact in Check. apply infer_parts_exact.
  induction Check; constructor; auto.
Qed.

Theorem infer_tree_stable : forall d j sc F e a, d <= j ->
  infer_tree d sc F e = Some a -> infer_tree j sc F e = Some a.
Proof.
  induction d as [|d IH]; intros [|j] sc F e a Le Check; try lia;
    cbn [infer_tree] in *; destruct (infer_leaf sc F e); try discriminate; try assumption.
  destruct e; try discriminate. destruct e; try discriminate.
  destruct (infer_parts _ _) eqn:Args; [|discriminate].
  rewrite (infer_parts_mono _ (infer_tree j sc F) _ _
    (fun x y => IH j sc F x y ltac:(lia)) Args). exact Check.
Qed.

Lemma correct_parts : forall E sc env M n p es args,
  Forall2 (correct_part E sc env M n p) es args ->
  Forall part_fits args /\ supplies E sc env M n es (map (part_result p) args).
Proof.
  intros * Ready. induction Ready as [|e a es args [Fit Good] _ [Fits Rest]];
    split; now constructor.
Qed.

Theorem inferred_tree_correct : forall d E sc env M n p F, below n M ->
  fmt_read env M p F -> operator_clear env ->
  forall e a, infer_tree d sc F e = Some a ->
  correct_part E sc env M n p e a.
Proof.
  induction d as [|d IH]; intros E sc env M n p F B R C e a H;
    cbn [infer_tree] in H; destruct (infer_leaf sc F e) eqn:Leaf;
    try discriminate; try (injection H as <-; exact (leaf_correct E sc env M n p F _ _ B R C Leaf)).
  destruct e; try discriminate. destruct e; try discriminate.
  destruct (infer_parts _ _) as [args|] eqn:Args; [|discriminate].
  assert (Ready : Forall2 (correct_part E sc env M n p) l args).
  { clear H Leaf. apply infer_parts_exact in Args. induction Args; constructor; auto.
    exact (IH E sc env M n p F B R C _ _ H). }
  destruct (correct_parts _ _ _ _ _ _ _ _ Ready) as [Fits Supplied].
  destruct (inferred_factory E M n p F _ _ _ B (proj2 R) Fits H) as [Fit Body].
  split; [exact Fit|]. exact (factory_supplies _ _ _ _ _ _ _ _ _ Supplied Body).
Qed.

Theorem inferred_parts_correct : forall d E sc env M n p F es args, below n M ->
  fmt_read env M p F -> operator_clear env ->
  infer_parts (infer_tree d sc F) es = Some args ->
  Forall part_fits args /\ supplies E sc env M n es (map (part_result p) args).
Proof.
  intros * B R C Check. apply correct_parts. apply infer_parts_exact in Check.
  induction Check; constructor; auto. exact (inferred_tree_correct d E sc env M n p F B R C _ _ H).
Qed.
