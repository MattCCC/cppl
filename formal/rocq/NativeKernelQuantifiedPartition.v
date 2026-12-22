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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedExits NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition quantified_sites id f := under_sites id f ++ quantify_sites id f.
Definition binder_sites id f := exact_sites id f ++ quantified_sites id f.

Lemma split_quantified : forall id f, Permutation (after_premises id f)
  (quantified_sites id f ++ after_quantify id f).
Proof.
  intros id f. unfold quantified_sites. rewrite <- app_assoc.
  transitivity (under_sites id f ++ after_under id f); [exact (split_under id f)|].
  apply Permutation_app_head. exact (split_quantify id f).
Qed.

Lemma binder_split : forall id f, Permutation (body_sites f)
  (binder_sites id f ++ classified_sites id f ++ after_quantify id f).
Proof.
  intros id f. transitivity (exact_sites id f ++ classified_sites id f ++ after_premises id f).
  - exact (exact_split id f).
  - unfold binder_sites. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (classified_sites id f ++ quantified_sites id f ++ after_quantify id f).
    + apply Permutation_app_head. exact (split_quantified id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem binder_partition : Permutation direct_calls
    (by_function (fun id f => binder_sites id f ++ classified_sites id f) ++
      by_function after_quantify).
Proof.
  apply partition_by_function. intros id f. rewrite <- app_assoc. exact (binder_split id f).
Qed.

Theorem binder_counts :
  (length direct_calls,length (by_function binder_sites),
    length (by_function classified_sites),length (by_function after_quantify)) = (950,813,82,55).
Proof. vm_compute. reflexivity. Qed.

Definition quantified_ready id f p env M :=
  (In p (under_sites id f) /\ forall k q, snd p = under_args k q -> under_setup env M k q) \/
  (In p (quantify_sites id f) /\ forall k q, snd p = quantify_args k q -> quantified_frame env M k q).

Definition binder_ready_at id f p env s :=
  recursive_ready id f p env s \/ quantified_ready id f p env (memory s).

Lemma binder_covered : forall id f p env s,
  binder_ready_at id f p env s -> In p (binder_sites id f).
Proof.
  intros * [[X|[Site _]]|[[Site _]|[Site _]]]; apply in_or_app.
  - left. apply in_or_app. left. exact (extended_ready_covers _ _ _ _ _ X).
  - left. apply in_or_app. now right.
  - right. apply in_or_app. now left.
  - right. apply in_or_app. now right.
Qed.

Theorem quantified_orders : forall id f i es E env M,
  In (id,f) kernel_functions -> quantified_ready id f (i,es) env M ->
  orders_agree E (scope_of f) env M i es.
Proof.
  intros * Owner [[Site Ready]|[Site Ready]].
  - destruct (under_shape id f i es Owner Site) as (k & q & -> & Eq).
    specialize (Ready k q Eq). subst es. exact (under_orders E (scope_of f) env M k q Ready).
  - destruct (quantify_shape id f i es Owner Site) as (k & q & -> & Eq).
    specialize (Ready k q Eq). subst es. exact (quantify_orders E (scope_of f) env M k q Ready).
Qed.

(* The operands of a quantified site hold no moves. *)
Lemma quantified_free : forall id f i es E env M,
  In (id,f) kernel_functions -> quantified_ready id f (i,es) env M ->
  free false (fact_args E (scope_of f) env es) = true.
Proof.
  intros * Owner [[Site Ready]|[Site Ready]]; apply NativeCxxOrderBridge.free_unspent.
  - destruct (under_shape id f i es Owner Site) as (k & q & -> & Eq).
    specialize (Ready k q Eq). subst es.
    rewrite (under_roles E (scope_of f) env M k q Ready). exact (proj1 (under_last E (scope_of f) env k q)).
  - destruct (quantify_shape id f i es Owner Site) as (k & q & -> & Eq). subst es.
    exact (proj1 (quantify_last E (scope_of f) env k q)).
Qed.

Theorem binder_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> binder_ready_at id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) (Returned t v).
Proof.
  intros * Owner E env M n t v B [X|Y] Src.
  - exact (recursive_result id f i es Owner E env M n t v B X Src).
  - pose proof (quantified_orders id f i es E env M Owner Y) as H.
    pose proof (quantified_free id f i es E env M Owner Y) as F.
    intros us order Perm. destruct (orders_all _ _ _ _ _ _ H n B order Perm) as [Plan Same].
    split;[exact Plan|]. intros run R. destruct (Same run R) as [m Eq], Src as [d0 Run].
    change (free false us = true) in F. rewrite F.
    exists (m + d0). intros d D. rewrite <- (Run d ltac:(lia)). symmetry. exact (Eq d ltac:(lia)).
Qed.
