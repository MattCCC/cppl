From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry
  NativeKernelNamedSites NativeKernelMemberOperands NativeKernelMemberSites NativeKernelExpressionAdmission NativeKernelFixedAdmission NativeKernelPathClock NativeKernelFieldPreflight.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque ordinary_expression local_expression kernel_function actual_body guard_exit.

Lemma plan_clock : forall N sc ps rs s t, memory s = memory t ->
  entry_plan N sc ps rs s = entry_plan N sc ps rs t.
Proof.
  intros * Mem. unfold entry_plan. destruct (reference_plan N sc ps rs); [|reflexivity].
  unfold test_plan. now rewrite Mem.
Qed.

Lemma store_clock : forall env f es,
  length (fn_params f) = length es -> forallb (path_name (object_name env)) es = true ->
  forall s t, memory s = memory t -> entry_at_store env f es s = entry_at_store env f es t.
Proof.
  intros * Count Names s t Mem. unfold entry_at_store, actual_plan, admitted_plan.
  destruct (checked_paths plain_platform (scope_of f) env es Names) as [Len _].
  destruct (paired_exact _ _ _ _ (eq_trans Count (eq_sym Len))) as [Ps [Us _]].
  rewrite Us, Ps,(gather_clock _ _ _ _ Names _ _ _ Mem).
  destruct (gather _ _ _); [now apply plan_clock|reflexivity].
Qed.

Theorem preflight_memory : forall env i es, In (i,es) field_sites ->
  forallb (path_name (object_name env)) es = true ->
  forall s t, memory s = memory t ->
  preflight env i es s = preflight env i es t.
Proof.
  intros env i es. unfold field_sites. generalize direct_calls. intros sites Inside Names s t Mem.
  apply filter_In in Inside as [_ Site]. unfold field_site in Site. cbn [fst snd] in Site.
  unfold preflight. destruct (kernel_function i) as [f|]; [|reflexivity].
  unfold named_signature in Site. rewrite !andb_true_iff in Site.
  destruct Site as [[_ [[[_ Count] _] _]] _].
  apply store_clock; [now apply Nat.eqb_eq|assumption|assumption].
Qed.

Theorem preflight_reuse : forall env i es, In (i,es) field_sites ->
  forallb (path_name (object_name env)) es = true ->
  forall E sc s o, ends (ordinary_expression E sc env i es) s o -> o <> Undefined ->
  exists plan, forall t, memory t = memory s ->
    preflight env i es t = Some plan /\ live_plan t plan.
Proof.
  intros * Site Names E sc s o Run Ok.
  destruct (field_completion _ _ _ Site Names _ _ _ _ Run Ok) as (plan & Accepted & Live).
  exists plan. intros t Mem. rewrite (preflight_memory _ _ _ Site Names _ _ Mem).
  unfold live_plan. rewrite Mem. auto.
Qed.

Theorem refusal_reuse : forall env i es, In (i,es) field_sites ->
  forallb (path_name (object_name env)) es = true ->
  forall s, preflight env i es s = None -> forall t, memory t = memory s ->
  forall E sc, ends (ordinary_expression E sc env i es) t Undefined.
Proof.
  intros * Site Names s Miss t Mem E sc.
  rewrite <- (preflight_memory _ _ _ Site Names _ _ Mem) in Miss.
  exact (decline_terminal _ _ _ Site Names t Miss E sc).
Qed.
