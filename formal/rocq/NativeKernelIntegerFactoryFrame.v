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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Closing the cell restores the previous heap exactly. This
   operational lemma alone makes no claim that a returned reference
   remains valid. The call-specific proofs establish value results. *)
Lemma close_pure_cell : forall A v (k : place -> exec A) M n P X,
  pure (k (at_cell n)) ((n,Cell 0 v)::M) (S n) P X ->
  pure (with_cell v k) M n P X.
Proof.
  intros * [[[N j] x|[N j] ex| |] [[d End] Good]]; try contradiction;
    destruct Good as [Memory [Size H]]; cbn in *; subst N.
  - exists (Returned (State M j) x). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      rewrite End by assumption. unfold release. cbn [memory next]. now rewrite Nat.eqb_refl.
    + split; [reflexivity|]. split; [cbn;lia|exact H].
  - exists (Raised (State M j) ex). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      rewrite End by assumption. unfold release. cbn [memory next]. now rewrite Nat.eqb_refl.
    + split; [reflexivity|]. split; [cbn;lia|exact H].
Qed.

Definition int_locals p q :=
  [("zero",BObj (RClass C_Term) q);("t",BObj (RClass C_IntType) p)].
Definition int_state M n w s :=
  extended (extended (State M n) (V_int w s)) (enc_of_term (Lit w s 0)).

Lemma int_locals_clear : forall p q, primitive_clear (int_locals p q).
Proof.
  intros. apply primitive_binding; [reflexivity|].
  apply primitive_binding; [reflexivity|]. intros x o H. reflexivity.
Qed.

Lemma int_locals_ready : forall M n w s, below n M -> fits_width w ->
  let names := int_locals (at_cell n) (at_cell (S n)) in
  let st := int_state M n w s in
  below (next st) (memory st) /\
  int_type_frame names (memory st) (at_cell n) w s /\
  zero_at names (memory st) (at_cell (S n)) w s.
Proof.
  intros M n w s B W names st.
  pose proof (below_extended (State M n) (V_int w s) B) as First.
  split; [exact (below_extended _ (enc_of_term (Lit w s 0)) First)|]. split.
  - split; [exists (RClass C_IntType); now left|]. split; [|exact W].
    unfold gives. eapply fetch_extends; [|exact (parameter_extends _ _ _ First)]. apply fetch_here.
  - split; [exists (RClass C_Term);now left|apply fetch_here].
Qed.

Definition with_int_locals w s (run : environment -> exec rv) :=
  with_cell (V_int w s) (fun p =>
    with_cell (enc_of_term (Lit w s 0)) (fun q => run (int_locals p q))).

Lemma close_int_locals : forall w s run M n P X,
  pure (run (int_locals (at_cell n) (at_cell (S n)))) (memory (int_state M n w s)) (S (S n)) P X ->
  pure (with_int_locals w s run) M n P X.
Proof. intros. apply close_pure_cell, close_pure_cell. exact H. Qed.

Theorem run_int_locals : forall id f i es E M n w s,
  In (i,es) (integer_sites id f) -> below n M -> fits_width w ->
  exists r, forall route,
    pure (with_int_locals w s (fun env => row_source E f env i es)) M n (eq r) only_allocation /\
    pure (with_int_locals w s (fun env => int_run E f env i es route)) M n (eq r) only_allocation.
Proof.
  intros * Site B W. destruct (int_locals_ready M n w s B W) as [Fresh [TypeAt Zero]].
  destruct (int_schedules id f i es E _ _ _ _ _ _ _ Site Fresh TypeAt
    (int_locals_clear _ _) (fun _ => Zero)) as [a [_ Good]].
  exists (int_result w s (at_cell n) (at_cell (S n)) a). intros route.
  destruct (Good route _ (le_n _)) as [A D].
  split; apply close_int_locals; assumption.
Qed.
