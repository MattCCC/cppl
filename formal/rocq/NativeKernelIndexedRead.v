(* Vector indexing is a read at a represented vector. The same expression
   on an ordered map could insert a row, so the state matters here. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeCxxOrderBridge.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition reads_here (s : state) (m : exec rv) :=
  forall d t r, m d s = Some (Returned t r) -> t = s.

Lemma inspect_here : forall us s,
  Forall (fun u => reads_here s (act u)) us ->
  forall A (k : list rv -> exec A) d t v,
  in_turn false us k d s = Some (Returned t v) -> Forall (inspection d s) us.
Proof.
  intros us s H. induction H as [|u us Head Tail IH]; intros A k d t v Run; [constructor|].
  cbn [in_turn] in Run. apply chain_returned in Run as (w & a & Step & End).
  pose proof (Head _ _ _ Step) as Eq. subst w. constructor.
  - left. exists a. exact Step.
  - exact (IH _ _ _ _ _ End).
Qed.

Lemma arranged_here : forall us s,
  Forall (fun u => reads_here s (act u)) us ->
  forall A order run, arranged A us order run -> forall (k : list rv -> exec A) d t v,
  run k d s = Some (Returned t v) -> Forall (inspection d s) us.
Proof.
  intros us s Reads A order run Plan. revert Reads.
  induction Plan as [|left u right rest run P IH]; intros Reads k d t v Run; [constructor|].
  apply Forall_app in Reads as [L Tail]. inversion Tail as [|x xs Head R]; subst.
  cbv beta in Run. apply chain_returned in Run as (w & a & Step & End).
  pose proof (Head _ _ _ Step) as Eq. subst w.
  pose proof (IH (proj2 (Forall_app _ _ _) (conj L R)) _ _ _ _ End) as Rest.
  apply Forall_app in Rest as [RL RR]. apply Forall_app. split; [exact RL|].
  constructor; [left; exists a; exact Step|exact RR].
Qed.

Lemma roles_read : forall E f env es x,
  Forall (fun e => reads_here x (act (fact_arg E (scope_of f) env e))) es ->
  Forall (fun u => reads_here x (act u)) (entry_roles E (kernel E) f env es).
Proof.
  intros E f env es x H. unfold entry_roles, call_roles.
  induction H as [|e es Head Tail IH]; [constructor|].
  cbn [roles_in]. destruct (drops_self env e); [exact IH|]. constructor; assumption.
Qed.

Lemma replay_memory : forall us s, memory (if free false us then begun us s else s) = memory s.
Proof. intros. unfold begun. destruct (free false us), (interfere us); reflexivity. Qed.

Definition call_replayed E f env es s :=
  forall i d t v,
    call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es d s = Some (Returned t v) ->
    let us := entry_roles E (kernel E) f env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        run (kernel E i) d (if free false us then begun us s else s) = Some (Returned t v).

Lemma replay_readers : forall E f env es s,
  let us := entry_roles E (kernel E) f env es in
  Forall (fun e => reads_here (if free false us then begun us s else s)
    (act (fact_arg E (scope_of f) env e))) es ->
  call_replayed E f env es s.
Proof.
  intros E f env es s us H i d t v Start us' order Perm. split; [now apply every_order|].
  pose proof (roles_read _ _ _ _ _ H) as Reads. fold us in Reads.
  unfold call_with_modes in Start. cbn [argument_units] in Start.
  pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) (kernel E i)
    d s t v Start) as Source.
  intros run Plan. change us' with us in Plan |- *. revert Source Reads.
  destruct (free false us); intros Source Reads.
  - destruct Source as (order' & run' & Plan' & Source).
    pose proof (arranged_here _ _ Reads _ _ _ Plan' _ _ _ _ Source) as Inspect.
    rewrite (inspect_order _ _ _ _ Plan _ _ Inspect), <- (inspect_order _ _ _ _ Plan' _ _ Inspect).
    exact Source.
  - rewrite (inspect_order _ _ _ _ Plan _ _ (inspect_here _ _ Reads _ _ _ _ _ Source)).
    exact Source.
Qed.

Section Indexing.
Variable E : platform.
Variables (sc : scope) (env : environment) (s : state).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Definition vector_base (e : expr) :=
  exists p t vs, (forall d, evaluate e d s = Some (Returned s (RLoc p))) /\
    fetch (memory s) p = Some (VVec t vs).

Lemma vector_index_read : forall a i,
  vector_base a -> guard_read sc i = true -> reads_here s (evaluate (EIndex a i)).
Proof.
  intros a i (p & ty & vs & Base & F) Index d t v Run.
  rewrite eval_index in Run. unfold chain at 1 in Run. rewrite Base in Run.
  apply chain_returned in Run as (w & j & Arg & Access).
  pose proof (guard_observation E sc env i Index d s w j Arg) as Eq. subst w.
  unfold index_any in Access. unfold chain at 1 in Access.
  assert (Reader : read (RLoc p) d s = Some (Returned s (VVec ty vs)))
    by (unfold read, load; rewrite F; reflexivity).
  rewrite Reader in Access.
  apply chain_returned in Access as (w & z & Read & Sub).
  rewrite (observes_read _ _ _ _ _ Read) in Sub.
  exact (observes_subscript _ _ _ _ _ _ Sub).
Qed.

Lemma move_index_read : forall a z,
  assoc "std::move" env = None -> vector_base a ->
  reads_here s (evaluate (ECall (EId "std::move" []) [EIndex a (EInt z SufNone)])).
Proof.
  intros a z Free Base d t v Run. rewrite eval_call, Free in Run.
  change (chain (evaluate (EIndex a (EInt z SufNone)))
    (fun r => NativeCxxMachine.ret (match r with RLoc p => RMove p | _ => r end)) d s =
    Some (Returned t v)) in Run.
  apply chain_returned in Run as (w & j & Arg & Result).
  injection Result as -> _. exact (vector_index_read a (EInt z SufNone) Base eq_refl d t j Arg).
Qed.

Lemma operands_base : forall ty p T vs, assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) -> vector_base (EId "operands" []).
Proof.
  intros ty p T vs A F. exists p, T, vs. split; [|exact F].
  intros d. rewrite eval_name. unfold variable_named. rewrite A. reflexivity.
Qed.

Lemma arguments_base : forall ty p T vs, assoc "node" env = Some (BRef ty p) ->
  fetch (memory s) (member p F_arguments) = Some (VVec T vs) ->
  vector_base (EMember (EId "node" []) "arguments").
Proof.
  intros ty p T vs A F. exists (member p F_arguments), T, vs. split; [|exact F].
  intros d. rewrite eval_member, eval_name. unfold variable_named. rewrite A. reflexivity.
Qed.
End Indexing.
