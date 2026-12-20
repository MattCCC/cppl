From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Lemma no_operand_trials : forall A E us s a b, produces_two us s a b ->
  all_spent us = [] -> trials false us = [] ->
  forall (k : list rv -> exec A) d, operands E false us k d s = k [a;b] d s.
Proof.
  intros * [x [y [-> [X Y]]]] NoMoves NoTests k d.
  unfold operands,among,tried. rewrite NoMoves,NoTests.
  destruct (interfere [x;y]); cbn [in_turn]; unfold chain;
    destruct (turn E (next s)); cbn [nth_error]; rewrite X; rewrite Y; reflexivity.
Qed.

Lemma index_no_trials : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M i n, index_precondition env M args i n ->
  let us := index_operands E call sc env args in
  all_spent us = [] /\ trials false us = [].
Proof.
  intros * Fn Site E call sc env M i n [Offset Binder].
  destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
  - destruct (Offset eq_refl) as [p [q [u [_ [[r Amount] _]]]]].
    rewrite (offset_operands _ _ _ _ _ _ Amount). split; reflexivity.
  - destruct (Binder "cutoff" eq_refl) as [_ [p [_ [[r Named] _]]]].
    rewrite (binder_operands _ _ _ _ _ _ _ Named). split; reflexivity.
  - destruct (Binder "depth" eq_refl) as [_ [p [_ [[r Named] _]]]].
    rewrite (binder_operands _ _ _ _ _ _ _ Named). split; reflexivity.
Qed.

Definition direct_index E sc env args :=
  index_expr E (kernel E) sc env (ECall (EFunction index_id) args).

Theorem index_invoked : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M m i n, below m M -> index_precondition env M args i n ->
  forall reverse, (forall a b, call index_id [a;b] = ordered_add reverse E a b) ->
  ends (index_expr E call sc env (ECall (EFunction index_id) args))
    (State M m) (index_outcome M m i n).
Proof.
  intros * Fn Site E call sc env M m i n Below Ready reverse Entry.
  destruct (prepared_at_site E call sc env _ _ _ _ _ _ Fn Site Ready)
    as [x [y [a [b [Shape [A [B Values]]]]]]].
  destruct (index_no_trials _ _ _ Fn Site E call sc env _ _ _ Ready) as [Moves Tests].
  assert (Both : produces_two (index_operands E call sc env args) (State M m) a b).
  { exists x,y. split; [exact Shape|]. split; intro d; [apply A|apply B]; apply extends_refl. }
  destruct (index_stabilizes reverse E M m a b i n Below Values) as [k Step].
  rewrite index_function. exists k. intros d Depth.
  rewrite (no_operand_trials _ _ _ _ _ _ Both Moves Tests),Entry. now apply Step.
Qed.

Theorem index_source : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  ends (direct_index E sc env args) (State M m) (index_outcome M m i n).
Proof.
  intros * Fn Site E sc env M m i n Below Ready.
  eapply (index_invoked _ _ _ Fn Site E (kernel E) _ _ _ _ _ _ Below Ready false).
  intros. reflexivity.
Qed.
