(* The helper calls can allocate at different counters. Normal returns
   put the same values into the same argument positions. An exception
   must be a storage failure, and both outcomes preserve the caller. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma argument_values : forall vs rs, NativeCxxPermutations.results (map (@eq rv) vs) rs -> vs = rs.
Proof.
  induction vs as [|v vs IH]; intros rs H; inversion H; subst; [reflexivity|].
  f_equal. now apply IH.
Qed.

Definition argument_guarantee (us : list operand) E M n :=
  ((exists u, In u us /\ invalid_operand u) /\
   forall order run, arranged (list rv) us order run ->
    forall d t vs, run (@NativeCxxMachine.ret (list rv)) d (State M n) <> Some (Returned t vs)) \/
  (exists vs,
    let k := @NativeCxxMachine.ret (list rv) in
    let Q := returns M n (eq vs) in
    let X := returns M n only_allocation in
    wp (operands E false us k) Q X (State M n) /\ all_orders us k Q X (State M n)).

Lemma fact_orders : forall E sc env es M n,
  fields_of_class kernel_names (sc_class sc) = [] -> below n M ->
  fact_expressions es = true -> argument_guarantee (fact_args E sc env es) E M n.
Proof.
  intros E sc env es M n Empty Bound Test.
  destruct (fact_contracts E sc env es M n Empty Bound Test) as [[u [Member Bad]]|[No [vs H]]].
  - left. split; [now exists u|]. intros order run Plan d t rs Run.
    pose proof (no_invalid _ _ _ _ Plan _ _ _ _ _ Run) as Good.
    apply Forall_forall with (x := u) in Good; auto.
  - right. exists vs. eapply argument_orders; [exact H|exact No| |].
    + intros j rs Le R. apply wp_ret. exact (conj eq_refl (conj Le (argument_values _ _ R))).
    + intros j x Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.

Definition variable_sites f :=
  match fields_of_class kernel_names (fn_class f) with
  | [] => filter (fun p => fact_expressions (snd p)) (uncovered_calls f)
  | _ => []
  end.
Definition other_sites f :=
  match fields_of_class kernel_names (fn_class f) with
  | [] => filter (fun p => negb (fact_expressions (snd p))) (uncovered_calls f)
  | _ => uncovered_calls f
  end.

Theorem fact_argument_order : forall f i es,
  In (i, es) (variable_sites f) ->
  forall E env M n, below n M ->
  argument_guarantee (fact_args E (scope_of f) env es) E M n.
Proof.
  intros f i es Member E env M n B.
  unfold variable_sites in Member. destruct (fields_of_class _ _) eqn:NoFields; [|contradiction].
  apply filter_In in Member as [_ Args]. exact (fact_orders E (scope_of f) env es M n NoFields B Args).
Qed.

Lemma split_fact_calls : forall f, Permutation (uncovered_calls f) (variable_sites f ++ other_sites f).
Proof.
  intros f. unfold variable_sites, other_sites.
  destruct (fields_of_class _ _); [|apply Permutation_refl]. generalize (uncovered_calls f).
  intros sites. induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (fact_expressions (snd p)); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Example fact_inventory :
  (length (flat_map (fun fn => variable_sites (snd fn)) kernel_functions),
   length (flat_map (fun fn => other_sites (snd fn)) kernel_functions)) = (96, 326).
Proof. vm_compute. reflexivity. Qed.
