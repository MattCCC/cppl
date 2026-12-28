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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An ordering choice at one node does not constrain any other
   node. A leaf retains the interpreter, including its own trials.
   The node itself invokes the actual parsed callee. *)
Section Schedules.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat).

Inductive scheduled_fact : expr -> rv -> exec rv -> Prop :=
| UseSource : forall e r, supply E sc env M n e r ->
    scheduled_fact e r (act (fact_arg E sc env e))
| OrderNode : forall i es rs us order run r,
    scheduled_list es rs us ->
    factory_units E M n i rs r ->
    arranged rv us order run ->
    scheduled_fact (ECall (EFunction i) es) r (run (kernel E i))
with scheduled_list : list expr -> list rv -> list operand -> Prop :=
| NoChildren : scheduled_list [] [] []
| AddChild : forall e r m es rs us,
    scheduled_fact e r m -> scheduled_list es rs us ->
    scheduled_list (e :: es) (r :: rs) (Operand (role_of e) m [] :: us).

Scheme node_ind := Induction for scheduled_fact Sort Prop
with children_ind := Induction for scheduled_list Sort Prop.
Combined Scheme schedule_ind from node_ind, children_ind.

Definition value_after (m : exec rv) r := forall j, n <= j ->
  pure m M j (eq r) only_allocation.

Lemma ordered_node : forall i rs us order run r,
  contracts M n only_allocation us (map (@eq rv) rs) ->
  factory E M n i rs r -> arranged rv us order run ->
  value_after (run (kernel E i)) r.
Proof.
  intros * Cs Fn Plan j Le. unfold pure.
  eapply ordered_arguments; [exact Plan|exact Cs|exact Le| |].
  - intros k args Ge Values. apply argument_values in Values. subst args.
    eapply wp_pure; [apply Fn; lia| |];
      intros z a Size H; (split; [reflexivity|split; [cbn; lia|exact H]]).
  - intros k e Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Theorem schedules_sound :
  (forall e r m, scheduled_fact e r m -> supply E sc env M n e r /\ value_after m r) /\
  (forall es rs us, scheduled_list es rs us ->
    supplies E sc env M n es rs /\ contracts M n only_allocation us (map (@eq rv) rs)).
Proof.
  apply schedule_ind.
  - intros e r Ready. split; [exact Ready|exact (proj2 (proj2 Ready))].
  - intros i es rs us order run r _ [Args Cs] Fn Plan. split.
    + exact (factory_supplies _ _ _ _ _ _ _ _ _ Args Fn).
    + exact (ordered_node i rs us order run r Cs (proj1 Fn) Plan).
  - split; constructor.
  - intros e r m es rs us _ [Source Selected] _ [Rest Cs]. split; now constructor.
Qed.

Lemma every_node_order : forall i es rs us r order,
  scheduled_list es rs us -> factory_units E M n i rs r -> Permutation order us ->
  (exists run, arranged rv us order run) /\
  forall run, arranged rv us order run ->
    scheduled_fact (ECall (EFunction i) es) r (run (kernel E i)).
Proof.
  intros * Children Body Perm. split; [now apply every_order|].
  intros run Plan. exact (OrderNode i es rs us order run r Children Body Plan).
Qed.

Theorem source_and_schedule : forall e r m, scheduled_fact e r m ->
  forall j, n <= j ->
  pure (act (fact_arg E sc env e)) M j (eq r) only_allocation /\
  pure m M j (eq r) only_allocation.
Proof.
  intros * Run j Size. destruct (proj1 schedules_sound _ _ _ Run) as [[_ [_ A]] B].
  split; [exact (A j Size)|exact (B j Size)].
Qed.
End Schedules.
