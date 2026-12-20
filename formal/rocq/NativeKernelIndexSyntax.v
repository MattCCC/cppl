From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition index_uses (fn : positive * func) :=
  map (fun p => (fst fn,snd p))
    (filter (fun p => Pos.eqb (fst p) index_id) (body_sites (snd fn))).

Definition index_usage (table : list (positive * func)) := flat_map index_uses table.

Definition offset_args :=
  [EMember (EArrow (EId "variable" []) "index") "value"; EId "amount" []].
Definition binder_args name := [EId name []; EInt 1 SufNone].

Definition index_expected :=
  [(substitution_function "shift" 0,offset_args);
   (substitution_function "shift" 1,binder_args "cutoff");
   (substitution_function "shift" 1,binder_args "cutoff");
   (substitution_function "instantiate" 1,binder_args "depth");
   (substitution_function "instantiate" 1,binder_args "depth")].

Theorem index_usage_exact : index_usage kernel_functions = index_expected.
Proof. vm_compute. reflexivity. Qed.

Theorem index_site_total : length (filter (fun p => Pos.eqb (fst p) index_id) direct_calls) = 5.
Proof. vm_compute. reflexivity. Qed.

Lemma index_owner : forall table i f args,
  In (i,f) table -> In (index_id,args) (body_sites f) -> In (i,args) (index_usage table).
Proof.
  intros * Owner Site. apply in_flat_map. exists (i,f). split; [exact Owner|].
  unfold index_uses. apply in_map_iff. exists (index_id,args). split; [reflexivity|].
  apply filter_In. split; [exact Site|reflexivity].
Qed.

Theorem index_arguments_exhaustive : forall i f args, In (i,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  (i = substitution_function "shift" 0 /\ args = offset_args) \/
  (i = substitution_function "shift" 1 /\ args = binder_args "cutoff") \/
  (i = substitution_function "instantiate" 1 /\ args = binder_args "depth").
Proof.
  intros * Owner Site.
  pose proof (index_owner _ _ _ _ Owner Site) as Use. rewrite index_usage_exact in Use.
  unfold index_expected in Use. cbn [In] in Use.
  destruct Use as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as <- <-; auto.
Qed.

Example binder_simple : simple_site (index_id,binder_args "cutoff") = true /\
  simple_site (index_id,binder_args "depth") = true.
Proof. split; reflexivity. Qed.

Example offset_requires_path : simple_site (index_id,offset_args) = false.
Proof. reflexivity. Qed.
