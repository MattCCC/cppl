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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma single_operands : forall A E u (k : list rv -> exec A),
  operands E false [u] k = in_turn false [u] k.
Proof. intros. unfold operands, interfere. cbn [concerned]. destruct (kind u); reflexivity. Qed.

(* A move cast on a read does not itself relocate an object. The
   environment lookup is explicit because EId may name a local. *)
Lemma move_observation : forall E sc env a,
  assoc "std::move" env = None -> guard_read sc a = true ->
  observes (act (fact_arg E sc env (ECall (EId "std::move" []) [a]))).
Proof.
  intros E sc env a Clear Base d s t r Step.
  unfold fact_arg,argument_role in Step. cbn [operand_of act] in Step.
  rewrite eval_call,Clear in Step.
  change (operands E false (fact_args E sc env [a])
    (library_function kernel_layout E "std::move" []) d s = Some (Returned t r)) in Step.
  unfold fact_args,call_roles in Step. cbn [roles_in] in Step.
  destruct (drops_self env a).
  - discriminate Step.
  - rewrite single_operands in Step.
    cbn [in_turn] in Step. apply chain_returned in Step as (u & b & First & End).
    injection End as -> _. exact (guard_observation E sc env a Base d s _ b First).
Qed.

Lemma moved_observes : forall E sc env e,
  assoc "std::move" env = None -> move_read sc e = true ->
  observes (act (fact_arg E sc env e)).
Proof.
  intros E sc env e Clear Test. unfold move_read in Test.
  apply orb_true_iff in Test as [G|M]; [now apply guard_observation|].
  destruct e; try discriminate. destruct e; try discriminate.
  destruct l0; try discriminate. destruct l as [|a []]; try discriminate.
  apply andb_true_iff in M as [Name Arg]. apply String.eqb_eq in Name.
  subst. now apply move_observation.
Qed.

Lemma move_read_roles : forall E f env es,
  assoc "std::move" env = None -> forallb (move_read (scope_of f)) es = true ->
  Forall (fun u => observes (act u)) (entry_roles E (kernel E) f env es).
Proof.
  intros E f env es Clear. unfold entry_roles, call_roles.
  induction es as [|e es IH]; [constructor|].
  intros Test. apply Bool.andb_true_iff in Test as [First Rest].
  cbn [roles_in]. destruct (drops_self env e); [now apply IH|].
  constructor; [exact (moved_observes _ _ _ _ Clear First)|now apply IH].
Qed.

Theorem move_return : forall f i es E env M n t v,
  move_read_site f (i,es) = true -> assoc "std::move" env = None ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros f i es E env M n t v Test Clear [d Start] us order Perm.
  split; [now apply every_order|].
  pose proof (move_read_roles E f env es Clear Test) as Reads.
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
