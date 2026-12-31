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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition typed_scan sc F :=
  scan_call (typed_atom sc F) (typed_build F (TFloat F)) 17.

Definition typed_accept sc (p : site) F :=
  match typed_scan sc F (ECall (EFunction (fst p)) (snd p)) with
  | Some _ => true | None => false end.

Definition typed_site f p :=
  typed_accept (scope_of f) p Binary32 && typed_accept (scope_of f) p Binary64.
Definition typed_sites id f := filter (typed_site f) (after_rows 16 id f).
Definition after_typed id f :=
  filter (fun p => negb (typed_site f p)) (after_rows 16 id f).

Lemma typed_checked : forall id f i es, In (i,es) (typed_sites id f) ->
  forall F, exists a, typed_scan (scope_of f) F (ECall (EFunction i) es) = Some a.
Proof.
  intros * Site. apply filter_In in Site as [_ Test].
  apply andb_true_iff in Test as [A B]. unfold typed_accept in *. cbn [fst snd] in *.
  intros [].
  - destruct (typed_scan _ _ _) eqn:Checked in A; [eauto|discriminate].
  - destruct (typed_scan _ _ _) eqn:Checked in B; [eauto|discriminate].
Qed.

Definition typed_run E sc env F route :=
  run_builder (typed_atom sc F) E sc env 17 (indexed_strategy route) [].

Theorem typed_runs : forall id f i es E env M n p q F, In (i,es) (typed_sites id f) ->
  below n M -> fmt_read env M p F -> operator_clear env -> type_read env M q (TFloat F) ->
  let e := ECall (EFunction i) es in
  exists a, typed_fits a /\ forall route j, n <= j ->
    pure (row_source E f env i es) M j (eq (typed_result p q a)) only_allocation /\
    pure (typed_run E (scope_of f) env F route e) M j (eq (typed_result p q a)) only_allocation.
Proof.
  intros * Site B R C Read e. destruct (typed_checked _ _ _ _ Site F) as [a Test].
  destruct (typed_scan_sound E _ env M n p q F _ B R C Read 17 _ _ Test) as [Fit Good].
  exists a. split; [exact Fit|]. intros route j Le.
  exact (source_and_schedule _ _ _ _ _ _ _ _ (Good _ [] (indexed_strategy_ok route)) j Le).
Qed.

Definition row_and_typed id f := row_sites 16 id f ++ typed_sites id f.
Theorem split_typed : forall id f,
  Permutation (after_constant id f) (row_and_typed id f ++ after_typed id f).
Proof.
  intros. unfold row_and_typed. rewrite <- app_assoc.
  eapply Permutation_trans; [apply (separate_sites (row_site 16 f))|].
  apply Permutation_app_head. apply separate_sites.
Qed.

Theorem typed_partition : Permutation direct_calls
    (by_function (fun id f => extended_body id f ++ row_and_typed id f)
     ++ by_function after_typed).
Proof.
  apply partition_by_function. intros id f.
  eapply Permutation_trans; [apply split_extended|]. rewrite <- app_assoc.
  apply Permutation_app_head. apply split_typed.
Qed.

Theorem typed_counts :
  (length (by_function typed_sites),length (by_function row_and_typed),
   length (by_function after_typed)) = (10,52,101).
Proof. vm_compute. reflexivity. Qed.

Theorem typed_owner_counts : owner_sizes (fun _ => typed_sites) = [("float_row_at",10)].
Proof. vm_compute. reflexivity. Qed.
