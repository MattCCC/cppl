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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An order can change the point at which storage is refused. Keep
   the two counters, and do not infer equality of exceptional exits. *)
Inductive factory_exit M n (r : rv) : outcome state rv -> Prop :=
| Produced : forall j, n <= j -> factory_exit M n r (Returned (State M j) r)
| NoStorage : forall j e, n <= j -> only_allocation e ->
    factory_exit M n r (Raised (State M j) e).

Lemma pure_exit : forall m M n r, pure m M n (eq r) only_allocation ->
  exists o, ends m (State M n) o /\ factory_exit M n r o.
Proof.
  intros * [[ [N j] a | [N j] e | | ] [End Post]]; try contradiction;
    destruct Post as [Heap [Le H]]; cbn in *; subst N.
  - subst. eexists. split; [exact End|now constructor].
  - eexists. split; [exact End|now constructor].
Qed.

Lemma unique_factory_exit : forall m M n r o, pure m M n (eq r) only_allocation ->
  ends m (State M n) o -> factory_exit M n r o.
Proof.
  intros * P [i End]. destruct (pure_exit _ _ _ _ P) as [a [[j Done] G]].
  specialize (End (i+j) ltac:(lia)). specialize (Done (i+j) ltac:(lia)).
  rewrite Done in End. now injection End as <-.
Qed.

Lemma factory_nonfailure : forall M n r o, factory_exit M n r o ->
  (forall s x, o <> Raised s x) -> exists j, n <= j /\ o = Returned (State M j) r.
Proof.
  intros * Exit No. destruct Exit; [eauto|]. exfalso. now apply (No (State M j) e).
Qed.

Lemma factory_exit_safe : forall M n r o, factory_exit M n r o ->
  o <> Undefined /\ o <> Terminated.
Proof. intros * Exit. destruct Exit; split; discriminate. Qed.

Section Results.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat).

Theorem schedules_complete : forall e r m, scheduled_fact E sc env M n e r m ->
  forall j, n <= j ->
  exists x y, ends (act (fact_arg E sc env e)) (State M j) x /\ ends m (State M j) y /\
    factory_exit M j r x /\ factory_exit M j r y.
Proof.
  intros * Run j Size. destruct (source_and_schedule _ _ _ _ _ _ _ _ Run j Size) as [A B].
  destruct (pure_exit _ _ _ _ A) as [x [End G]].
  destruct (pure_exit _ _ _ _ B) as [y [Done H]]. now exists x,y.
Qed.

Theorem schedules_agree : forall e r a b, scheduled_fact E sc env M n e r a ->
  scheduled_fact E sc env M n e r b ->
  forall j k u v x y, n <= j -> n <= k ->
  ends a (State M j) (Returned u x) -> ends b (State M k) (Returned v y) ->
  x = y /\ x = r /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * A B j k u v x y J K Left Right.
  pose proof (proj2 (source_and_schedule _ _ _ _ _ _ _ _ A j J)) as P.
  pose proof (proj2 (source_and_schedule _ _ _ _ _ _ _ _ B k K)) as Q.
  pose proof (unique_factory_exit _ _ _ _ _ P Left) as X.
  pose proof (unique_factory_exit _ _ _ _ _ Q Right) as Y.
  inversion X; inversion Y; subst. repeat split; assumption.
Qed.

Theorem scheduled_exception : forall e r m, scheduled_fact E sc env M n e r m ->
  forall j t x, n <= j -> ends m (State M j) (Raised t x) ->
  memory t = M /\ j <= next t /\ storage_failure x = true.
Proof.
  intros * Run j t x Le End.
  pose proof (proj2 (source_and_schedule _ _ _ _ _ _ _ _ Run j Le)) as P.
  pose proof (unique_factory_exit _ _ _ _ _ P End) as H.
  inversion H; subst. repeat split; assumption.
Qed.
End Results.
