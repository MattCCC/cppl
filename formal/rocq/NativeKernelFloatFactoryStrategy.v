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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An address is a path of operand positions, innermost first.
   Siblings can select different orders even when they have identical
   syntax. The selected evaluation must realize an arrangement. *)
Definition row_strategy := list nat -> positive -> list operand -> evaluation rv.

Definition strategy_ok (pick : row_strategy) := forall path i us,
  exists order, arranged rv us order (pick path i us).

Definition source_strategy : row_strategy := fun _ _ us => in_turn false us.

Lemma source_strategy_ok : strategy_ok source_strategy.
Proof. intros path i us. exists us. apply source_order. Qed.

Fixpoint row_children (run : list nat -> expr -> exec rv) path (pos : nat) es :=
  match es with
  | [] => []
  | e::tail => Operand (role_of e) (run (pos::path) e) [] ::
      row_children run path (S pos) tail
  end.

Fixpoint row_run d E sc env F (pick : row_strategy) path e : exec rv :=
  let original := act (fact_arg E sc env e) in
  match infer_leaf sc F e with
  | Some _ => original
  | None =>
    match d,e with
    | S fuel, ECall (EFunction i) es =>
      pick path i (row_children (row_run fuel E sc env F pick) path 0 es) (kernel E i)
    | _,_ => original
    end
  end.

Lemma children_scheduled : forall E sc env M n p read run es args,
  (forall e a, read e = Some a -> forall path,
    scheduled_fact E sc env M n e (part_result p a) (run path e)) ->
  infer_parts read es = Some args -> forall path pos,
  scheduled_list E sc env M n es (map (part_result p) args) (row_children run path pos es).
Proof.
  intros * One Check. apply infer_parts_exact in Check.
  induction Check; intros path pos; cbn [map row_children]; constructor; auto.
Qed.

Theorem row_scheduled : forall d E sc env M n p F pick,
  below n M -> fmt_read env M p F -> operator_clear env -> strategy_ok pick ->
  forall e a, infer_tree d sc F e = Some a -> forall path,
    scheduled_fact E sc env M n e (part_result p a) (row_run d E sc env F pick path e).
Proof.
  induction d as [|d IH]; intros E sc env M n p F pick B R C OK e a Check path;
    cbn [infer_tree] in Check; cbn [row_run]; destruct (infer_leaf sc F e) eqn:Leaf;
    try discriminate; try (injection Check as <-; apply UseSource;
      exact (proj2 (leaf_correct E sc env M n p F _ _ B R C Leaf))).
  destruct e; try discriminate. destruct e; try discriminate.
  destruct (infer_parts _ _) as [args|] eqn:Args; [|discriminate].
  pose proof (children_scheduled E sc env M n p _ _ _ _
    (IH E sc env M n p F pick B R C OK) Args path 0) as Children.
  destruct (inferred_parts_correct d E sc env M n p F _ _ B R C Args) as [Fits _].
  destruct (inferred_factory E M n p F _ _ _ B (proj2 R) Fits Check) as [_ Body].
  match goal with
  | |- scheduled_fact _ _ _ _ _ _ _ (pick _ ?i ?us _) =>
    destruct (OK path i us) as [order Plan];
    exact (OrderNode _ _ _ _ _ _ _ _ _ _ _ _ Children Body Plan)
  end.
Qed.
