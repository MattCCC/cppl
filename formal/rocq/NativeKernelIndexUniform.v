From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees NativeKernelIndexVariablePath
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Inductive site_run E sc env args : exec rv -> Prop :=
| SourceIndex : site_run E sc env args (direct_index E sc env args)
| ArrangedIndex : forall order run reverse,
    arranged rv (index_operands E (kernel E) sc env args) order run ->
    site_run E sc env args (fun d s =>
      run (with_index_order reverse E index_id) d (begun (index_operands E (kernel E) sc env args) s))
| GroupedIndex : forall reverse, site_run E sc env args (fun d s =>
    grouped_index reverse E (kernel E) (index_operands E (kernel E) sc env args) d
      (begun (index_operands E (kernel E) sc env args) s)).

Lemma begun_cell : forall us M m,
  begun us (State M m) = State M (next (begun us (State M m))) /\ m <= next (begun us (State M m)).
Proof. intros. unfold begun. destruct (interfere us); cbn [memory next]; split; [reflexivity|lia|reflexivity|lia]. Qed.

Lemma both_stable : forall (branch : bool -> exec rv) s o,
  (forall b, ends (branch b) s o) ->
  exists bound, forall b d, bound <= d -> branch b d s = Some o.
Proof.
  intros * Each. destruct (Each true) as [k A],(Each false) as [l B].
  exists (Nat.max k l). intros [] d D; [apply A|apply B]; lia.
Qed.

Lemma stable_arrangements : forall us M m i n E, below m M -> prepared_operands us M i n ->
  exists bound, forall order run, arranged rv us order run ->
    forall reverse d, bound <= d ->
      run (with_index_order reverse E index_id) d (State M m) = Some (index_outcome M m i n).
Proof.
  intros * Below [x [y [a [b [-> [A [B Values]]]]]]].
  assert (Both : produces_two [x;y] (State M m) a b).
  { exists x,y. split; [reflexivity|]. split; intro d; [apply A|apply B]; apply extends_refl. }
  destruct (both_stable (fun rev => ordered_add rev E a b) (State M m) (index_outcome M m i n)
    (fun rev => index_stabilizes rev E M m a b i n Below Values)) as [k Same].
  exists k. intros order run Plan reverse d Depth.
  rewrite (arrange_two _ _ _ _ Both _ _ Plan),route_index. exact (Same reverse d Depth).
Qed.

Theorem common_index_depth : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  exists bound, forall d ev, bound <= d -> site_run E sc env args ev ->
    ev d (State M m) =
      Some (index_outcome M (next (begun (index_operands E (kernel E) sc env args) (State M m))) i n).
Proof.
  intros * Fn Site E sc env M m i n Below Ready.
  pose proof (prepared_at_site E (kernel E) sc env _ _ _ _ _ _ Fn Site Ready) as Us.
  destruct (begun_cell (index_operands E (kernel E) sc env args) M m) as [Eta Later].
  pose proof (below_later _ _ _ Below Later) as Below'.
  destruct (index_source _ _ _ Fn Site E sc env _ _ _ _ Below Ready) as [j Direct].
  destruct (stable_arrangements _ _ _ _ _ E Below' Us) as [k Orders].
  destruct (both_stable (fun rev => grouped_index rev E (kernel E)
    (index_operands E (kernel E) sc env args)) _ _ (group_ends E (kernel E) _ _ _ _ _ Below' Us))
    as [l Groups].
  exists (j+k+l). intros d ev D Run. destruct Run as [|order run reverse Plan|reverse].
  - apply Direct. lia.
  - cbv beta. rewrite Eta. apply (Orders _ _ Plan). lia.
  - cbv beta. rewrite Eta. apply Groups. lia.
Qed.

Theorem changing_index_order : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  forall pick : nat -> state -> exec rv, (forall d s, site_run E sc env args (pick d s)) ->
  ends (fun d s => pick d s d s) (State M m)
    (index_outcome M (next (begun (index_operands E (kernel E) sc env args) (State M m))) i n).
Proof.
  intros * Fn Site E sc env M m i n Below Ready pick Allowed.
  destruct (common_index_depth _ _ _ Fn Site E sc env _ _ _ _ Below Ready) as [bound Uniform].
  exists bound. intros. now apply Uniform.
Qed.

Theorem index_site_defined : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  exists bound, forall d ev, bound <= d -> site_run E sc env args ev ->
    ev d (State M m) <> Some Undefined /\ ev d (State M m) <> Some Terminated /\
    ev d (State M m) <> None.
Proof.
  intros * Fn Site E sc env M m i n Below Ready.
  destruct (common_index_depth _ _ _ Fn Site E sc env _ _ _ _ Below Ready) as [bound Uniform].
  exists bound. intros d ev D Run. rewrite (Uniform d ev D Run). unfold index_outcome.
  destruct (Nat.ltb _ _); repeat split; discriminate.
Qed.
