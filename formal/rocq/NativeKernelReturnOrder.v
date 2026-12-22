(* A single statement for all resolved direct calls for which the
   interpreter's normal return has been proved in every argument order.
   The two other groups keep their respective proof obligations. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition stable_sites f :=
  filter simple_site (body_sites f) ++ isolated_calls f ++ move_calls f.

Lemma classified_sites : forall f, Permutation (body_sites f)
  (stable_sites f ++ variable_sites f ++ compound_calls f).
Proof.
  intros f. unfold stable_sites, isolated_calls. rewrite <- !app_assoc.
  eapply Permutation_trans; [apply split_body|].
  apply Permutation_app_head, Permutation_app_head.
  eapply Permutation_trans; [apply split_fact_calls|].
  eapply Permutation_trans.
  - apply Permutation_app_head. eapply Permutation_trans; [apply split_field_calls|].
    apply Permutation_app_head, split_move_calls.
  - rewrite !app_assoc. apply Permutation_app_tail.
    rewrite <- (app_assoc (variable_sites f)). apply Permutation_app_comm.
Qed.

Definition sites_in (group : func -> list site) :=
  flat_map (fun fn => group (snd fn)) kernel_functions.

Lemma classified_program : Permutation direct_calls
  (sites_in stable_sites ++ sites_in variable_sites ++ sites_in compound_calls).
Proof.
  unfold sites_in, direct_calls. generalize kernel_functions.
  intros functions. induction functions as [|[i f] fs IH]; [constructor|].
  cbn [flat_map snd]. eapply Permutation_trans; [apply Permutation_app; [apply classified_sites|exact IH]|].
  rewrite <- !app_assoc. apply Permutation_app_head.
  eapply Permutation_trans.
  - rewrite (app_assoc (variable_sites f) (compound_calls f)).
    apply Permutation_app_swap_app.
  - apply Permutation_app_head. rewrite <- !app_assoc.
    apply Permutation_app_head, Permutation_app_swap_app.
Qed.

Definition exact_return platform call f i es env d s t v :=
  let us := entry_roles platform call f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      run (call i) d (if free false us then begun us s else s) = Some (Returned t v).

Theorem stable_returns : forall f i es,
  In (i, es) (stable_sites f) ->
  forall platform call env d s t v,
  eval kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env
    (ECall (EFunction i) es) d s = Some (Returned t v) ->
  exact_return platform call f i es env d s t v.
Proof.
  intros f i es Member platform call env d s t v Model.
  apply in_app_iff in Member as [Read|Rest].
  - apply filter_In in Read as [_ Simple]. intros order Perm.
    destruct (simple_call_order kernel_names kernel_global kernel_layout platform kernel_tables call
      (scope_of f) env i es Simple order Perm) as [Run Same].
    split; [exact Run|]. intros run Plan.
    replace (if free false (entry_roles platform call f env es) then begun (entry_roles platform call f env es) s else s) with s.
    + now rewrite (Same _ Plan).
    + unfold begun, interfere, entry_roles.
      rewrite (proj1 (simple_arguments _ _ _ _ _ _ _ _ _ Simple)).
      match goal with |- context [concerned ?u] => destruct (concerned u) as [|[|]], (free false u) end; reflexivity.
  - apply in_app_iff in Rest as [Single|Move].
    + intros order Perm. destruct (isolated_call_order _ _ _ Single platform call env) as [_ All].
      destruct (All order Perm) as [Exists Same]. split; [exact Exists|].
      intros run Plan.
      rewrite (proj2 (free_unspent _) (proj1 (sparse_control _ (isolated_operands _ _ _ Single platform call env)))).
      now apply (proj2 (Same _ Plan d s t v)).
    + exact (moved_call_returns _ _ _ Move _ _ _ _ _ _ _ Model).
Qed.

Example return_inventory :
  (length direct_calls, length (sites_in stable_sites), length (sites_in variable_sites),
    length (sites_in compound_calls)) = (950, 596, 96, 258).
Proof. vm_compute. reflexivity. Qed.
