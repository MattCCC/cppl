From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The address is the reversed list of syntax indices. In particular
   dropping a recursive self argument leaves all sibling addresses
   unchanged. The picker may also inspect the state of this call. *)
Definition picker := list nat -> site -> selection.
Definition may_permute := site -> bool.

Section Tree.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable f : func.
Variable env : environment.

Definition original :=
  eval kernel_names kernel_global kernel_layout E kernel_tables call (scope_of f) env.
Definition operand_at := operand_of kernel_names kernel_global kernel_tables (scope_of f) env.
Definition roles := entry_roles E call f env.

Fixpoint attach_children (child : nat -> expr -> exec rv) j es :=
  match es with
  | [] => []
  | e::tail =>
      let more := attach_children child (S j) tail in
      if drops_self env e then more else operand_at e (child j e) :: more
  end.

Lemma children_retain : forall child es j,
  (forall n e, In e es -> retains (original e) (child n e)) ->
  retains_actions (roles es) (attach_children child j es).
Proof.
  intros child es. induction es as [|e es IH];intros j Good;[constructor|].
  assert (Tail : retains_actions (roles es) (attach_children child (S j) es)).
  { apply IH. intros n x H. apply Good. now right. }
  unfold roles,entry_roles,call_roles. cbn [attach_children roles_in].
  destruct (drops_self env e);[exact Tail|]. constructor;[|exact Tail].
  exact (Good j e (or_introl eq_refl)).
Qed.

Definition permitted (test : may_permute) :=
  forall i es, test (i,es) = true ->
    each_schedule rv (original (ECall (EFunction i) es)) (roles es) (call i).

Lemma source_keeps_order : forall i es,
  retains (original (ECall (EFunction i) es)) (in_turn false (roles es) (call i)).
Proof.
  intros i es d s t v End. unfold original in End. rewrite eval_function in End.
  exact (raw_return _ E _ (passive_arguments _ _ _ _ _ _ _ _ _) _ _ _ _ _ End).
Qed.

Definition run_children (test : may_permute) (pick : picker) path i es (us : list operand) :=
  if test (i,es) then selected (pick path (i,es)) us (call i)
  else in_turn false us (call i).

Theorem children_compose : forall test pick path i es us, permitted test ->
  retains_actions (roles es) us ->
  retains (original (ECall (EFunction i) es)) (run_children test pick path i es us).
Proof.
  intros * Gate Steps. unfold run_children. destruct (test (i,es)) eqn:Enable.
  - exact (select_schedule _ _ _ (schedules_compose _ _ _ _ _ (call i) (Gate _ _ Enable)
      Steps (fun rs => retains_refl _ _)) _).
  - exact (retains_trans _ _ _ _ (source_keeps_order i es)
      (retains_in_turn _ _ _ Steps (call i) (call i) (fun rs => retains_refl _ _))).
Qed.

(* The traversal budget is independent of the interpreter depth. At a
   leaf the original expression runs. At an ineligible parent we run
   the actual arguments left to right, omitting only the trial checks
   already known to have succeeded in the source evaluation. *)
Fixpoint nested_eval (test : may_permute) (pick : picker) fuel path e {struct fuel} : exec rv :=
  match fuel, e with
  | S h, ECall (EFunction i) es =>
    run_children test pick path i es
      (attach_children (fun j => nested_eval test pick h (j::path)) 0 es)
  | _, _ => original e
  end.

Local Opaque original.

Theorem nested_retains : forall test pick, permitted test ->
  forall fuel path e, retains (original e) (nested_eval test pick fuel path e).
Proof.
  intros test pick Gate fuel. induction fuel as [|h IH];intros path e;[apply retains_refl|].
  destruct e;try apply retains_refl.
  match goal with e : expr |- _ => destruct e end;try apply retains_refl.
  cbn [nested_eval]. apply children_compose;[exact Gate|].
  apply children_retain. intros j e InArgs. apply IH.
Qed.

Theorem nested_ends : forall test pick, permitted test ->
  forall fuel path e s t v, ends (original e) s (Returned t v) ->
    ends (nested_eval test pick fuel path e) s (Returned t v).
Proof. intros. eapply retains_ends;[apply nested_retains;assumption|assumption]. Qed.

Theorem pickers_agree : forall test pick pick', permitted test ->
  forall n n' path e d s t v, original e d s = Some (Returned t v) ->
    nested_eval test pick n path e d s = nested_eval test pick' n' path e d s.
Proof.
  intros * Gate n n' path e d s t v End.
  exact (eq_trans (nested_retains test pick Gate n path e _ _ _ _ End)
    (eq_sym (nested_retains test pick' Gate n' path e _ _ _ _ End))).
Qed.
End Tree.
