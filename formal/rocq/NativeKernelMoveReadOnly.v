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

(* A cast forwards the result of its operand. No state or choice is
   consumed by the forwarding, even if a sibling performs an allocation. *)
Lemma moved_fixed : forall E sc env e,
  fields_of_class kernel_names (sc_class sc) = [] ->
  assoc "std::move" env = None -> moved_name e = true ->
  ~ invalid_operand (fact_arg E sc env e) -> fixed_result (fact_arg E sc env e).
Proof.
  intros E sc env e Empty Clear Test Valid.
  destruct e; try discriminate. destruct e;try discriminate.
  destruct l0;try discriminate. destruct l as [|a []];try discriminate.
  apply andb_true_iff in Test as [Name Arg]. apply String.eqb_eq in Name. subst.
  destruct (bare_argument E (kernel E) sc env a Arg Empty) as [_ [_ Fixed]].
  unfold fixed_result,invalid_operand,fact_arg,argument_role in *.
  cbn [operand_of act] in Valid |- *.
  rewrite eval_call,Clear in Valid |- *.
  change (~ forall d s, operands E false (fact_args E sc env [a])
    (library_function kernel_layout E "std::move" []) d s = Some Undefined) in Valid.
  change (exists r, forall d s, operands E false (fact_args E sc env [a])
    (library_function kernel_layout E "std::move" []) d s = Some (Returned s r)).
  unfold fact_args,call_roles in *. cbn [roles_in] in Valid |- *.
  destruct (drops_self env a);[exfalso;apply Valid;intros;reflexivity|].
  rewrite single_operands in Valid |- *. cbn [in_turn] in Valid |- *.
  destruct Fixed as [[r Result]|Bad].
  - exists (match r with RLoc p => RMove p | _ => r end). intros d s.
    unfold chain. rewrite Result. reflexivity.
  - exfalso. apply Valid. intros d s. unfold chain. now rewrite Bad.
Qed.

Lemma paired_action : forall E f i es env,
  assoc "std::move" env = None -> paired_move f (i,es) = true ->
  let us := entry_roles E (kernel E) f env es in
  Forall (fun u => ~invalid_operand u) us -> one_action us.
Proof.
  intros E f i es env Clear Test.
  unfold paired_move in Test. cbn [snd] in Test.
  destruct (fields_of_class kernel_names (sc_class (scope_of f))) eqn:Fields;[|discriminate].
  destruct es as [|a [|b []]];try discriminate.
  unfold entry_roles,call_roles. cbn [roles_in].
  destruct (drops_self env a), (drops_self env b); intros Good;
    try exact I;try solve [right;constructor].
  apply orb_true_iff in Test as [A|B].
  - left. split;[exact (moved_fixed E (scope_of f) env a Fields Clear A (Forall_inv Good))|right;constructor].
  - right. constructor;[exact (moved_fixed E (scope_of f) env b Fields Clear B (Forall_inv (Forall_inv_tail Good)))|constructor].
Qed.

Theorem paired_return : forall f i es E env M n t v,
  paired_move f (i,es) = true -> assoc "std::move" env = None ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros f i es E env M n t v Test Clear [d Start] us order Perm.
  split;[now apply every_order|].
  intros run Plan. exists d. intros j Le.
  specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start.
  pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) (kernel E i)
    j (State M n) t v Start) as Source.
  revert Source. destruct (free false us); intros Source.
  - destruct Source as (order' & run' & Plan' & Source).
    pose proof (paired_action E f i es env Clear Test (no_invalid _ _ _ _ Plan' _ _ _ _ _ Source)) as One.
    rewrite (single_action_order _ _ _ _ Plan One), <- (single_action_order _ _ _ _ Plan' One).
    exact Source.
  - pose proof (paired_action E f i es env Clear Test
       (no_invalid _ _ _ _ (source_order rv us) _ _ _ _ _ Source)) as One.
    now rewrite (single_action_order _ _ _ _ Plan One).
Qed.
