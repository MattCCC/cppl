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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The extra conditions belong to the state and environment of the
   actual call site. No vector contents, index or arity is assumed. *)
Inductive index_bindings (env : environment) (s : state) : positive -> Prop :=
| IntegerOperands ty p :
    assoc "operands" env = Some (BObj ty p) -> no_map s p ->
    assoc "std::move" env = None ->
    index_bindings env s (arithmetic_function "normalize_primitive" 0)
| FloatArguments ty p :
    assoc "operands" env = Some (BObj ty p) -> no_map s p ->
    index_bindings env s (float_term_function "normalize_float_primitive" 0)
| TypeArguments ty p :
    assoc "node" env = Some (BRef ty p) -> no_map s (member p F_arguments) ->
    index_bindings env s (context_function "type_of_impl" 0)
| CompareArguments lty lp rty rp :
    assoc "lhs" env = Some (BRef lty lp) -> no_map s lp ->
    assoc "rhs" env = Some (BRef rty rp) -> no_map s rp ->
    index_bindings env s (arithmetic_function "compare_lists" 0)
| FoldArguments ty p atype addr :
    assoc "bits" env = Some (BRef ty p) -> no_map s p ->
    assoc "annotation" env = Some (BRef atype addr) ->
    assoc "std::get" env = None -> assoc "FloatType" env = None ->
    index_bindings env s (float_term_function "fold" 0).

Lemma bindings_cover : forall env s id, index_bindings env s id -> In id subscript_callers.
Proof. intros * B. destruct B; unfold subscript_callers; cbn [In]; tauto. Qed.

Lemma effect_relevant : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (effect_calls f) ->
  In (id,f) relevant_functions.
Proof.
  intros * Member Site. apply filter_In. split; [exact Member|].
  assert (Here : In (i,es) (body_sites f)).
  { eapply Permutation_in; [exact (Permutation_sym (by_caller f))|].
    apply in_app_iff. now right. }
  unfold body_sites in Here. cbn [snd]. destruct (at_heap_level f); [contradiction|reflexivity].
Qed.

Theorem indexed_site_replay : forall E id f i es env s,
  In (id,f) kernel_functions -> In (i,es) (effect_calls f) ->
  index_bindings env s id -> call_replayed E f env es s.
Proof.
  intros * Member Site Bind.
  pose proof (effect_relevant _ _ _ _ Member Site) as Relevant.
  pose proof (actual_indexed_arguments _ _ _ _ Relevant Site) as Index.
  destruct Bind.
  - eapply normalize_plain_order; eassumption.
  - eapply float_plain_order; eassumption.
  - eapply type_plain_order; eassumption.
  - eapply list_plain_order; eassumption.
  - destruct (fold_locals_valid _ Relevant). eapply fold_plain_order; eassumption.
Qed.

Theorem indexed_completion : forall E id f i es env s t v,
  In (id,f) kernel_functions -> In (i,es) (effect_calls f) ->
  index_bindings env s id ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) s (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us s else s) (Returned t v).
Proof.
  intros * Member Site Bind [d Start] us order Perm.
  split; [now apply every_order|].
  intros run Plan. exists d. intros j Large.
  exact (proj2 (indexed_site_replay E _ _ _ _ _ _ Member Site Bind
    i j t v (Start j Large) order Perm) run Plan).
Qed.
