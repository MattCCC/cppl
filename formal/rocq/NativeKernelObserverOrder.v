(* The source evaluation gives a successful, state-preserving read of
   every operand at one state. Permuting these reads therefore cannot
   turn a normal call into a call with a different result. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition observed_argument sc e :=
  simple_argument e ||
    match e with EUn UDeref a => place_path sc a | _ => place_path sc e end.

Lemma observed_evaluation : forall E sc env e,
  observed_argument sc e = true -> observes (act (fact_arg E sc env e)).
Proof.
  intros E sc env e Test d s t r Step.
  apply Bool.orb_true_iff in Test as [Simple|Path].
  - unfold fact_arg in Step. destruct (simple_read kernel_names kernel_global kernel_layout E kernel_tables
      (kernel E) sc env e Simple d s) as [[a Read]|Bad].
    + rewrite Read in Step. now injection Step as -> _.
    + rewrite Bad in Step. discriminate.
  - unfold fact_arg, argument_role in Step. cbn [operand_of act] in Step.
    destruct e; try discriminate Path.
    all: try solve [exact (proj1 (path_place _ _ _ _ Path _ _ _ _ Step))].
    destruct u; try discriminate Path. rewrite eval_unary in Step.
    apply chain_returned in Step as (w & a & Base & End).
    destruct (path_place _ _ _ _ Path _ _ _ _ Base) as [-> [p ->]].
    eapply (dereference_location (kernel E)); [|exact End].
    intros q j u v x Run. exact (proj1 (box_reads E j) q j u v x Run).
Qed.

Definition observed_site f (p : site) := forallb (observed_argument (scope_of f)) (snd p).
Definition observed_calls f := filter (observed_site f) (compound_calls f).
Definition pending_calls f := filter (fun p => negb (observed_site f p)) (compound_calls f).

Lemma observed_roles : forall E f env es,
  forallb (observed_argument (scope_of f)) es = true ->
  Forall (fun u => observes (act u)) (entry_roles E (kernel E) f env es).
Proof.
  intros E f env es. unfold entry_roles, call_roles.
  induction es as [|e es IH]; [constructor|].
  intros Test. apply Bool.andb_true_iff in Test as [First Rest].
  cbn [roles_in]. destruct (drops_self env e); [now apply IH|].
  constructor; [exact (observed_evaluation _ _ _ _ First)|now apply IH].
Qed.

Lemma returning_reads : forall us, Forall (fun u => observes (act u)) us ->
  forall A (k : list rv -> exec A) d s t v,
  in_turn false us k d s = Some (Returned t v) -> Forall (inspection d s) us.
Proof.
  intros us Obs. induction Obs as [|u us One Rest IH]; intros A k d s t v Run; [constructor|].
  cbn [in_turn] in Run. apply chain_returned in Run as (w & a & Step & End).
  pose proof (One _ _ _ _ Step) as Eq. subst w. constructor.
  - left. exists a. exact Step.
  - exact (IH _ _ _ _ _ _ End).
Qed.

Lemma arranged_reads : forall us, Forall (fun u => observes (act u)) us ->
  forall A order run, arranged A us order run -> forall (k : list rv -> exec A) d s t v,
  run k d s = Some (Returned t v) -> Forall (inspection d s) us.
Proof.
  intros us Obs A order run Plan. revert Obs.
  induction Plan as [|left u right rest run P IH]; intros Obs k d s t v Run; [constructor|].
  apply Forall_app in Obs as [L Tail]. inversion Tail as [|x xs One R]; subst.
  cbv beta in Run. apply chain_returned in Run as (w & a & Step & End).
  pose proof (One _ _ _ _ Step) as Eq. subst w.
  pose proof (IH (proj2 (Forall_app _ _ _) (conj L R)) _ _ _ _ _ End) as Rest.
  apply Forall_app in Rest as [RL RR]. apply Forall_app. split; [exact RL|].
  constructor; [left; exists a; exact Step|exact RR].
Qed.

Theorem observed_returns : forall f i es, In (i, es) (observed_calls f) -> completed_order f i es.
Proof.
  intros f i es Member E env M n t v _ [d Start] us order Perm.
  split; [now apply every_order|].
  apply filter_In in Member as [_ Test].
  pose proof (observed_roles E f env es Test) as Reads.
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
