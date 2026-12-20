From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxSparseFailure NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelExactSlots.
From CppL Require Import NativeKernelExactGate NativeKernelTrialTransport.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The probe is restricted to expressions already known to be
   state independent or permanently invalid. A single observed return
   distinguishes these two cases. Its state is never passed on. *)
Section Probes.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable f : func.
Variable env : environment.

Definition evaluated e := argument_role kernel_names kernel_global kernel_layout E kernel_tables
  call (scope_of f) env e.

Definition probe d s e :=
  if fixed_expression f e then
    match original E call f env e d s with Some (Returned _ _) => true | _ => false end
  else false.

Definition probe_changes d s es :=
  List.length (filter (fun e => negb (probe d s e)) es).

Definition probe_gate d s (p : site) :=
  simple_site p || (Nat.leb (probe_changes d s (snd p)) 1 && forallb no_move (snd p)).

Theorem probe_characterization : forall d s e,
  probe d s e = true <-> fixed_expression f e = true /\ fixed_result (evaluated e).
Proof.
  intros d s e. unfold probe. destruct (fixed_expression f e) eqn:Fixed;
    [|split;[discriminate|intros [H _];discriminate]].
  change ((match act (evaluated e) d s with Some (Returned _ _) => true | _ => false end) = true
    <-> true = true /\ fixed_result (evaluated e)).
  split.
  - intros Hit. split;[reflexivity|]. destruct (fixed_is_constant E call f env e Fixed)
      as [_ [_ [Value|Bad]]];[exact Value|].
    change (invalid_operand (evaluated e)) in Bad. rewrite (Bad d s) in Hit. discriminate.
  - intros [_ [r Value]]. now rewrite (Value d s).
Qed.

Theorem probe_independent : forall d s h q e, probe d s e = probe h q e.
Proof.
  intros. apply Bool.eq_true_iff_eq. rewrite !probe_characterization. reflexivity.
Qed.

Lemma probe_count_independent : forall d s h q es, probe_changes d s es = probe_changes h q es.
Proof.
  intros. unfold probe_changes. f_equal. induction es as [|x es IH];[reflexivity|].
  cbn [filter]. now rewrite (probe_independent d s h q x),IH.
Qed.

Theorem probe_gate_independent : forall d s h q p, probe_gate d s p = probe_gate h q p.
Proof. intros. unfold probe_gate. now rewrite (probe_count_independent d s h q). Qed.

Theorem probes_replayable : forall d s p, probe_gate d s p = true -> replayable f p = true.
Proof.
  intros * Gate. apply orb_true_iff in Gate as [Simple|Both];apply orb_true_iff;[now left|right].
  apply andb_true_iff in Both as [Small Free]. apply andb_true_iff. split;[|exact Free].
  apply Nat.leb_le in Small. apply Nat.leb_le. eapply Nat.le_trans;[|exact Small].
  apply (changing_bound f (probe d s)). intros e H. exact (proj1 (proj1 (probe_characterization _ _ _) H)).
Qed.

Lemma static_slots : forall d s es, probe_changes d s es = 0 ->
  Forall fixed_result (roles E call f env es).
Proof.
  intros d s es. unfold roles,entry_roles,call_roles,probe_changes.
  induction es as [|e es IH];[constructor|]. cbn [filter roles_in].
  destruct (probe d s e) eqn:Good;cbn [negb List.length];[|discriminate]. intros Rest.
  destruct (drops_self env e);[now apply IH|].
  constructor;[exact (proj2 (proj1 (probe_characterization _ _ _) Good))|now apply IH].
Qed.

Theorem single_dynamic_slot : forall d s es, probe_changes d s es <= 1 ->
  one_action (roles E call f env es).
Proof.
  intros d s es. unfold roles,entry_roles,call_roles,probe_changes.
  induction es as [|e es IH];[intros;exact I|]. cbn [filter roles_in].
  destruct (probe d s e) eqn:Good;cbn [negb List.length];intros Bound.
  - destruct (drops_self env e);[now apply IH|]. left.
    split;[exact (proj2 (proj1 (probe_characterization _ _ _) Good))|now apply IH].
  - destruct (drops_self env e);[apply IH;lia|]. right.
    exact (static_slots d s es ltac:(unfold probe_changes;lia)).
Qed.

Definition unconditional (test : may_permute) :=
  forall i es, test (i,es) = true ->
    total_orders rv (original E call f env (ECall (EFunction i) es)) (roles E call f env es) (call i).

Theorem reads_unconditional : unconditional simple_site.
Proof.
  intros i es Simple order run Plan d s.
  destruct (simple_call_order kernel_names kernel_global kernel_layout E kernel_tables call
    (scope_of f) env i es Simple order (arrangement_permutation _ _ _ _ Plan)) as [_ Same].
  symmetry. exact (Same _ Plan d s).
Qed.

Theorem probe_unconditional : forall d s, unconditional (probe_gate d s).
Proof.
  intros d s i es Gate. pose proof (probes_replayable _ _ _ Gate) as Allowed.
  apply orb_true_iff in Gate as [Simple|Info];[now apply reads_unconditional|].
  apply andb_true_iff in Info as [Count Free]. apply Nat.leb_le in Count.
  apply orb_true_iff in Allowed as [Simple|Info];[now apply reads_unconditional|].
  apply andb_true_iff in Info as [Changed _]. apply Nat.leb_le in Changed.
  pose proof (sparse_isolated _ (one_changing_expression E call f env es Changed)
    (no_move_spends E call f env es Free)) as Sparse.
  intros order run Plan h q. unfold original. rewrite eval_function.
  rewrite (single_action_order _ _ _ _ Plan (single_dynamic_slot d s es Count)).
  exact (sparse_source _ E _ _ Sparse h q).
Qed.
End Probes.
