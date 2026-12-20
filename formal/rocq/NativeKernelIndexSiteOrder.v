From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition index_permutations us M m i n :=
  forall order, Permutation order us ->
  (exists run, arranged rv us order run) /\
  forall run, arranged rv us order run ->
    forall reverse E,
      ends (run (with_index_order reverse E index_id)) (State M m) (index_outcome M m i n).

Theorem index_combined : forall us a b M m i n,
  below m M -> produces_two us (State M m) a b -> index_arguments M a b i n ->
  index_permutations us M m i n.
Proof.
  intros * Below Produce Values order Perm. split; [now apply every_order|].
  intros run Plan reverse E.
  destruct (index_stabilizes reverse E M m a b i n Below Values) as [k Step].
  exists k. intros d Depth.
  rewrite (arrange_two _ _ _ _ Produce _ _ Plan),route_index. now apply Step.
Qed.

Theorem offset_permutations : forall E call sc env M m p q u i n,
  below m M -> offset_ready env M p q u i n ->
  index_permutations (index_operands E call sc env offset_args) M m i n.
Proof.
  intros * Below Ready.
  exact (index_combined _ _ _ _ _ _ _ Below (offset_values E call sc _ _ _ _ _ _ _ Ready m)
    (offset_arguments _ _ _ _ _ _ _ Ready)).
Qed.

Theorem binder_permutations : forall E call sc env M m x p i,
  below m M -> binder_ready env M x p i ->
  index_permutations (index_operands E call sc env (binder_args x)) M m i 1.
Proof.
  intros * Below Ready.
  exact (index_combined _ _ _ _ _ _ _ Below (binder_values E call sc _ _ _ _ _ Ready m)
    (binder_arguments _ _ _ _ _ Ready)).
Qed.

Definition index_precondition env M args i n :=
  (args = offset_args -> exists p q u, offset_ready env M p q u i n) /\
  (forall x, args = binder_args x -> n = 1 /\ exists p, binder_ready env M x p i).

Theorem every_checked_site : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M m i n, below m M -> index_precondition env M args i n ->
  index_permutations (index_operands E call sc env args) M m i n.
Proof.
  intros * Fn Site E call sc env M m i n Below [Offset Binder].
  destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
  - destruct (Offset eq_refl) as [p [q [u Ready]]]. eapply offset_permutations; eassumption.
  - destruct (Binder "cutoff" eq_refl) as [-> [p Ready]]. eapply binder_permutations; eassumption.
  - destruct (Binder "depth" eq_refl) as [-> [p Ready]]. eapply binder_permutations; eassumption.
Qed.

Theorem index_orders_uniform : forall us M m i n,
  index_permutations us M m i n ->
  forall order run order' run', arranged rv us order run -> arranged rv us order' run' ->
  forall reverse E reverse' E',
  exists depth, forall d d', depth <= d -> depth <= d' ->
    run (with_index_order reverse E index_id) d (State M m) =
    run' (with_index_order reverse' E' index_id) d' (State M m).
Proof.
  intros * Good order run order' run' P Q reverse E reverse' E'.
  destruct (proj2 (Good order (arrangement_permutation _ _ _ _ P)) run P reverse E) as [k X].
  destruct (proj2 (Good order' (arrangement_permutation _ _ _ _ Q)) run' Q reverse' E') as [l Y].
  exists (Nat.max k l). intros d d' D D'. rewrite X, Y by lia. reflexivity.
Qed.
