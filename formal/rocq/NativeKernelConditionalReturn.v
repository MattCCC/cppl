From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Keep the caller with each position until the order theorem has
   been applied. Equal subexpressions in different scopes can have
   different bindings. The unconditional inventory remains separate. *)
Definition subscript_caller id := existsb (Pos.eqb id) subscript_callers.
Definition covered_body id f :=
  proved_calls f ++ if subscript_caller id then effect_calls f else [].
Definition open_body id f :=
  if subscript_caller id then [] else effect_calls f.

Lemma split_body : forall id f,
  Permutation (body_sites f) (covered_body id f ++ open_body id f).
Proof.
  intros. unfold covered_body, open_body. destruct (subscript_caller id);
    rewrite app_nil_r; apply by_caller.
Qed.

Definition by_function (group : positive -> func -> list site) :=
  flat_map (fun fn => group (fst fn) (snd fn)) kernel_functions.

Theorem conditional_partition : Permutation direct_calls
    (by_function covered_body ++ by_function open_body).
Proof.
  unfold direct_calls, by_function. generalize kernel_functions.
  intros fs. induction fs as [|[id f] fs IH]; [constructor|].
  cbn [flat_map fst snd].
  eapply Permutation_trans; [apply Permutation_app; [apply split_body|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Example conditional_counts :
  (length direct_calls, length (by_function covered_body), length (by_function open_body)) =
  (956,777,179).
Proof. vm_compute. reflexivity. Qed.

Definition site_ready id f (p : site) env s :=
  In p (proved_calls f) \/ index_bindings env s id.

Lemma prior_ready : forall id f p env s,
  In p (proved_calls f) -> site_ready id f p env s.
Proof. unfold site_ready. tauto. Qed.

Lemma additional_site : forall id f p,
  In p (covered_body id f) -> ~ In p (proved_calls f) ->
  In id subscript_callers /\ In p (effect_calls f).
Proof.
  intros * Member Extra. unfold covered_body in Member.
  apply in_app_iff in Member as [Prior|Rest]; [contradiction|].
  unfold subscript_caller in Rest.
  destruct (existsb _ _) eqn:Here; [|contradiction].
  apply existsb_exists in Here as [j [Known Eq]]. apply Pos.eqb_eq in Eq. now subst j.
Qed.

Theorem conditional_return : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (covered_body id f) ->
  forall E env M n t v, below n M -> site_ready id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros id f i es Member Site E env M n t v B Ready End.
  destruct Ready as [Prior|Bind].
  - exact (permuted_return _ _ _ Prior E env M n t v B End).
  - unfold covered_body in Site. apply in_app_iff in Site as [Prior|Here].
    + exact (permuted_return _ _ _ Prior E env M n t v B End).
    + destruct (subscript_caller id); [|contradiction].
      exact (indexed_completion E id f i es env _ _ _ Member Here Bind End).
Qed.
