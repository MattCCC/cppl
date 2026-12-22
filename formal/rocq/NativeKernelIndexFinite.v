From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees NativeKernelIndexVariablePath NativeKernelIndexUniform
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelIndexDepth NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition stable_at (m : exec rv) s :=
  forall d d' o, d <= d' -> m d s = Some o -> m d' s = Some o.

Lemma transfers_at : forall s (ev m : exec rv),
  (forall d, ev d s = m d s) -> persistent m -> stable_at ev s.
Proof.
  intros * Same Stable d d' o Le Done. rewrite Same in Done. rewrite Same.
  exact (Stable _ _ _ _ Le Done).
Qed.

Lemma transfers_from : forall s t (ev m : exec rv),
  (forall d, ev d s = m d t) -> persistent m -> stable_at ev s.
Proof.
  intros * Same Stable d d' o Le Done. rewrite Same in Done. rewrite Same.
  exact (Stable _ _ _ _ Le Done).
Qed.

Lemma prepared_values : forall us M m a b x y, us = [x;y] ->
  unchanged_operand M x a -> unchanged_operand M y b ->
  produces_two us (State M m) a b.
Proof.
  intros * -> A B. exists x,y. split; [reflexivity|]. split; intro d; [apply A|apply B]; apply extends_refl.
Qed.

Lemma grouped_stable : forall E us M m i n,
  below m M -> prepared_operands us M i n -> forall reverse,
  stable_at (grouped_index reverse E (kernel E) us) (State M m).
Proof.
  intros * Below [x [y [a [b [-> [A [B [X [[l [L Y]] _]]]]]]]]] reverse.
  eapply transfers_at; [|exact (ordered_body_persistent reverse E a b)].
  intros d. destruct reverse; cbn [grouped_index].
  - rewrite index_reversed_cells. exact (group_conversion _ _ _ _ _ _ _ _ _ _ Below B A Y d).
  - rewrite index_ordered_cells. exact (group_conversion _ _ _ _ _ _ _ _ _ _ Below A B X d).
Qed.

Theorem site_stable : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n ev, below m M -> index_precondition env M args i n ->
  site_run E sc env args ev -> stable_at ev (State M m).
Proof.
  intros * Fn Site E sc env M m i n ev Below Ready Run.
  pose proof (prepared_at_site E (kernel E) sc env _ _ _ _ _ _ Fn Site Ready) as Us.
  destruct (begun_cell (index_operands E (kernel E) sc env args) M m) as [Eta Later].
  destruct Run as [|order run reverse Plan|reverse].
  - destruct Us as [x [y [a [b [Shape [A [B _]]]]]]].
    pose proof (prepared_values _ _ (next (begun (index_operands E (kernel E) sc env args) (State M m)))
      _ _ _ _ Shape A B) as Both. rewrite <- Eta in Both.
    destruct (index_no_trials _ _ _ Fn Site E (kernel E) sc env _ _ _ Ready) as [Moves Tests].
    apply (transfers_from _ (begun (index_operands E (kernel E) sc env args) (State M m)) _
      (ordered_add false E a b)); [|exact (ordered_call_persistent false E a b)].
    intro d. unfold direct_index. rewrite index_function.
    destruct (operands_arranged rv E _ (kernel E index_id) (State M m) Moves) as (order & run & Plan & Same).
    rewrite Same, (arrange_two _ _ _ _ Both _ _ Plan). reflexivity.
  - destruct Us as [x [y [a [b [Shape [A [B _]]]]]]].
    pose proof (prepared_values _ _ (next (begun (index_operands E (kernel E) sc env args) (State M m)))
      _ _ _ _ Shape A B) as Both. rewrite <- Eta in Both.
    apply (transfers_from _ (begun (index_operands E (kernel E) sc env args) (State M m)) _
      (ordered_add reverse E a b)); [|exact (ordered_call_persistent reverse E a b)].
    intro d. cbv beta. now rewrite (arrange_two _ _ _ _ Both _ _ Plan),route_index.
  - pose proof (grouped_stable E _ _ _ _ _ (below_later _ _ _ Below Later) Us reverse) as Group.
    intros d d' o Le Done. cbv beta in Done |- *. rewrite Eta in Done |- *. exact (Group d d' o Le Done).
Qed.

Theorem finite_index_result : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n ev d o, below m M -> index_precondition env M args i n ->
  site_run E sc env args ev -> ev d (State M m) = Some o ->
  o = index_outcome M (next (begun (index_operands E (kernel E) sc env args) (State M m))) i n.
Proof.
  intros * Fn Site E sc env M m i n ev d o Below Ready Run Done.
  destruct (common_index_depth _ _ _ Fn Site E sc env _ _ _ _ Below Ready) as [k Uniform].
  pose proof (site_stable _ _ _ Fn Site _ _ _ _ _ _ _ _ Below Ready Run
    d (Nat.max d k) o (Nat.le_max_l _ _) Done) as Final.
  rewrite (Uniform _ _ (Nat.le_max_r _ _) Run) in Final. now injection Final.
Qed.

Theorem finite_index_safety : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n ev d, below m M -> index_precondition env M args i n ->
  site_run E sc env args ev ->
  ev d (State M m) <> Some Undefined /\ ev d (State M m) <> Some Terminated.
Proof.
  intros * Fn Site E sc env M m i n ev d Below Ready Run. split; intro Done;
    pose proof (finite_index_result _ _ _ Fn Site _ _ _ _ _ _ _ _ _ _ Below Ready Run Done) as Outcome;
    unfold index_outcome in Outcome; destruct (Nat.ltb _ _) in Outcome; discriminate.
Qed.
