(* Partition in each caller before counting occurrences. The result
   for a validator call therefore uses its own caller's scope. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition guard_site f (p : site) := forallb (guard_read (scope_of f)) (snd p).
Definition guard_calls_read f := filter (guard_site f) (pending_calls f).
Definition effect_calls f := filter (fun p => negb (guard_site f p)) (pending_calls f).
Definition proved_calls f := covered_calls f ++ guard_calls_read f.

Lemma split_guard_calls : forall f,
  Permutation (pending_calls f) (guard_calls_read f ++ effect_calls f).
Proof.
  intros f. unfold guard_calls_read, effect_calls. generalize (pending_calls f).
  intros sites. induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (guard_site f p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem by_caller : forall f, Permutation (body_sites f) (proved_calls f ++ effect_calls f).
Proof.
  intros f. unfold proved_calls, covered_calls, completed_sites. rewrite <- !app_assoc.
  eapply Permutation_trans; [apply classified_sites|].
  apply Permutation_app_head, Permutation_app_head.
  eapply Permutation_trans; [apply split_observed|].
  apply Permutation_app_head, split_guard_calls.
Qed.

Theorem inventory : Permutation direct_calls (sites_in proved_calls ++ sites_in effect_calls).
Proof.
  unfold direct_calls, sites_in. generalize kernel_functions.
  intros funcs. induction funcs as [|[i f] fs IH]; [constructor|].
  cbn [flat_map snd]. eapply Permutation_trans; [apply Permutation_app; [apply by_caller|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Theorem permuted_return : forall f i es, In (i, es) (proved_calls f) -> completed_order f i es.
Proof.
  intros f i es Member. apply in_app_iff in Member as [Prior|New]; [now apply covered_returns|].
  apply filter_In in New as [_ Test].
  intros E env M n t v _ [d Start] us order Perm. split; [now apply every_order|].
  pose proof (guard_roles E f env es Test) as Reads.
  intros run Plan. exists d. intros j Le.
  specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start.
  pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) (kernel E i)
    j (State M n) t v Start) as Source.
  revert Source. destruct (free false us); intros Source.
  - destruct Source as (order' & run' & Plan' & Source).
    pose proof (arranged_reads _ Reads _ _ _ Plan' _ _ _ _ _ Source) as Inspect.
    rewrite (inspect_order _ _ _ _ Plan _ _ Inspect), <- (inspect_order _ _ _ _ Plan' _ _ Inspect).
    exact Source.
  - rewrite (inspect_order _ _ _ _ Plan _ _ (returning_reads _ Reads _ _ _ _ _ _ Source)).
    exact Source.
Qed.

Definition calling i (p : site) := Pos.eqb (fst p) i.

Lemma all_validation_sites :
  filter (calling (check_function "validate_proposition" 0)) (sites_in effect_calls) = [].
Proof. vm_compute. reflexivity. Qed.

Theorem validator_return : forall index f es,
  In (index, f) kernel_functions ->
  In (check_function "validate_proposition" 0, es) (body_sites f) ->
  completed_order f (check_function "validate_proposition" 0) es.
Proof.
  intros index f es Caller Site. apply permuted_return.
  apply (Permutation_in _ (by_caller f)) in Site.
  apply in_app_iff in Site as [Done|Left]; [exact Done|].
  assert (Bad : In (check_function "validate_proposition" 0, es)
    (filter (calling (check_function "validate_proposition" 0)) (sites_in effect_calls))).
  { apply filter_In. split; [|reflexivity]. apply in_flat_map. exists (index, f). auto. }
  rewrite all_validation_sites in Bad. contradiction.
Qed.

Definition tally i group := length (filter (calling i) (sites_in group)).

Example guard_counts :
  (length direct_calls, length (sites_in proved_calls), length (sites_in effect_calls),
   tally (check_function "validate_proposition" 0) proved_calls,
   tally (check_function "check_under" 0) proved_calls,
   tally (check_function "check_under" 0) effect_calls) =
  (971, 761, 210, 19, 21, 3).
Proof. vm_compute. reflexivity. Qed.
