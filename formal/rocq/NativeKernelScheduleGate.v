From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition fixed_expression f e :=
  direct_field e ||
    match fields_of_class kernel_names (sc_class (scope_of f)) with [] => bare e | _ => false end.

Definition changing_count f es :=
  List.length (filter (fun e => negb (fixed_expression f e)) es).

Definition tree_gate f (p : site) :=
  simple_site p || Nat.leb (changing_count f (snd p)) 1.

Lemma fixed_is_constant : forall E call f env e, fixed_expression f e = true ->
  constant_operand (argument_role kernel_names kernel_global kernel_layout E kernel_tables
    call (scope_of f) env e).
Proof.
  intros * Gate. unfold fixed_expression in Gate. apply orb_true_iff in Gate as [Field|Name].
  - exact (direct_operand E call (scope_of f) env e Field).
  - destruct (fields_of_class kernel_names (sc_class (scope_of f))) eqn:No;[|discriminate].
    exact (bare_argument E call (scope_of f) env e Name No).
Qed.

Lemma fixed_are_constant : forall E call f env es, changing_count f es = 0 ->
  Forall constant_operand (roles E call f env es).
Proof.
  intros E call f env es. unfold roles,entry_roles,call_roles,changing_count.
  induction es as [|e es IH];[constructor|]. cbn [filter roles_in].
  destruct (fixed_expression f e) eqn:Gate;cbn [negb List.length];[|discriminate].
  intros Rest. destruct (drops_self env e);[exact (IH Rest)|].
  constructor;[now apply fixed_is_constant|exact (IH Rest)].
Qed.

Lemma one_changing_expression : forall E call f env es, changing_count f es <= 1 ->
  isolated (roles E call f env es).
Proof.
  intros E call f env es. unfold roles,entry_roles,call_roles,changing_count.
  induction es as [|e es IH];[intros;exact I|]. cbn [filter roles_in].
  destruct (fixed_expression f e) eqn:Gate;cbn [negb List.length];intros Bound.
  - destruct (drops_self env e);[exact (IH Bound)|].
    left. split;[now apply fixed_is_constant|exact (IH Bound)].
  - destruct (drops_self env e);[apply IH;lia|]. right.
    exact (fixed_are_constant E call f env es ltac:(unfold changing_count;lia)).
Qed.

Theorem gate_sound : forall E call f env, permitted E call f env (tree_gate f).
Proof.
  intros E call f env i es Gate order run Plan d s t v Done.
  apply orb_true_iff in Gate as [Read|Bound].
  - destruct (simple_call_order kernel_names kernel_global kernel_layout E kernel_tables call
      (scope_of f) env i es Read order (arrangement_permutation _ _ _ _ Plan)) as [_ Same].
    rewrite (Same _ Plan). exact Done.
  - apply Nat.leb_le in Bound. unfold original in Done. rewrite eval_function in Done.
    exact (isolated_returns _ _ _ (passive_arguments _ _ _ _ _ _ _ _ _)
      (one_changing_expression E call f env es Bound) _ _ _ _ _ Done _ _ Plan).
Qed.

Theorem nested_gate_return : forall E call f env pick fuel path e,
  retains (original E call f env e) (nested_eval E call f env (tree_gate f) pick fuel path e).
Proof. intros. apply nested_retains,gate_sound. Qed.

Theorem nested_gate_success : forall E call f env pick fuel path e s t v,
  ends (original E call f env e) s (Returned t v) ->
  ends (nested_eval E call f env (tree_gate f) pick fuel path e) s (Returned t v).
Proof. intros. eapply retains_ends;[apply nested_gate_return|assumption]. Qed.

Lemma changing_bound : forall f (test : expr -> bool),
  (forall e, test e = true -> fixed_expression f e = true) ->
  forall es, changing_count f es <= List.length (filter (fun e => negb (test e)) es).
Proof.
  intros f test Imp es. unfold changing_count. induction es as [|e es IH];[reflexivity|].
  cbn [filter]. destruct (test e) eqn:A, (fixed_expression f e) eqn:B;
    cbn [negb List.length];try lia. specialize (Imp e A). congruence.
Qed.

Lemma moving_gate : forall f p, move_site p = true -> tree_gate f p = true.
Proof.
  intros f p Move. apply orb_true_iff. right. apply Nat.leb_le.
  eapply Nat.le_trans.
  - apply (changing_bound f direct_field). intros e H. unfold fixed_expression. now rewrite H.
  - now apply Nat.leb_le.
Qed.

Lemma isolated_gate : forall f p, In p (single_calls f) -> tree_gate f p = true.
Proof.
  intros f p Member. unfold single_calls in Member.
  destruct (fields_of_class kernel_names (fn_class f)) eqn:No;[|contradiction].
  apply filter_In in Member as [_ Test]. unfold single_site in Test.
  apply andb_true_iff in Test as [C Free]. apply andb_true_iff in C as [_ Bound].
  apply orb_true_iff. right. apply Nat.leb_le. eapply Nat.le_trans.
  - apply (changing_bound f bare). intros e H. unfold fixed_expression.
    apply orb_true_iff. right. change (fields_of_class kernel_names (sc_class (scope_of f)) = []) in No.
    now rewrite No.
  - exact (proj1 (Nat.leb_le _ _) Bound).
Qed.

Theorem stable_gate : forall f p, In p (stable_sites f) -> tree_gate f p = true.
Proof.
  intros f p Site. unfold stable_sites,isolated_calls in Site.
  repeat rewrite in_app_iff in Site.
  destruct Site as [Simple|[[Bare|Field]|Move]].
  - apply filter_In in Simple as [_ Read]. unfold tree_gate. now rewrite Read.
  - now apply isolated_gate.
  - apply filter_In in Field as [_ Test]. apply moving_gate. exact (proj1 (proj1 (andb_true_iff _ _) Test)).
  - apply filter_In in Move as [_ Test]. now apply moving_gate.
Qed.
