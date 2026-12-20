From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition grouped_index (reverse : bool) E call us :=
  match us with
  | [u;v] =>
    if reverse then grouped_operands E v u (fun q p => index_finish E call p q)
    else grouped_operands E u v (index_finish E call)
  | _ => undefined
  end.

Definition prepared_operands us M i n :=
  exists x y a b, us = [x;y] /\ unchanged_operand M x a /\ unchanged_operand M y b /\
    index_arguments M a b i n.

Theorem group_ends : forall E call us M m i n,
  below m M -> prepared_operands us M i n -> forall reverse,
  ends (grouped_index reverse E call us) (State M m) (index_outcome M m i n).
Proof.
  intros * Below [x [y [a [b [-> [A [B Values]]]]]]] reverse.
  destruct (indexed_body_ends reverse E call M m a b i n Below Values) as [k Run].
  destruct Values as [X [[l [L Y]] _]]. exists k. intros d Depth.
  specialize (Run d Depth). destruct reverse.
  - rewrite index_reversed_cells in Run. cbn [grouped_index].
    rewrite (group_conversion _ _ _ _ _ _ _ _ _ _ Below B A Y). exact Run.
  - rewrite index_ordered_cells in Run. cbn [grouped_index].
    rewrite (group_conversion _ _ _ _ _ _ _ _ _ _ Below A B X). exact Run.
Qed.

Section Expressions.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.
Variable env : environment.

Lemma retained_local : forall M x t p, String.eqb x "std::is_same_v" = false ->
  assoc x env = Some (BObj t p) ->
  unchanged_operand M (index_operand E call sc env (EId x [])) (RLoc p).
Proof.
  intros * Plain Named d s Extension. cbn [index_operand operand_of act]. unfold index_expr.
  rewrite (object_local _ _ _ _ _ _ _ x env t p Plain Named). reflexivity.
Qed.

Lemma retained_offset : forall M p q u i n,
  offset_ready env M p q u i n ->
  prepared_operands (index_operands E call sc env offset_args) M i n.
Proof.
  intros * Ready. pose proof (offset_arguments _ _ _ _ _ _ _ Ready) as Args.
  destruct Ready as [[t LocalVar] [[r Amount] [Load _]]].
  rewrite (offset_operands E call sc env r u Amount).
  eexists; eexists. exists (RLoc (index_path q)),(RLoc u).
  split; [reflexivity|]. split.
  - intros d s Extension. exact (index_read E call sc env t p q d s LocalVar
      (fetch_extends _ _ _ _ Load Extension)).
  - split; [eapply retained_local; [reflexivity|exact Amount]|exact Args].
Qed.

Lemma retained_binder : forall M x p i,
  binder_ready env M x p i ->
  prepared_operands (index_operands E call sc env (binder_args x)) M i 1.
Proof.
  intros * Ready. pose proof (binder_arguments _ _ _ _ _ Ready) as Args.
  destruct Ready as [Plain [[r Named] _]].
  rewrite (binder_operands E call sc env x r p Named).
  eexists; eexists. exists (RLoc p),(RVal (VInt (KI 32) 1)).
  split; [reflexivity|]. split; [eapply retained_local; eassumption|].
  split; [intros d s Extension; reflexivity|exact Args].
Qed.

Theorem prepared_at_site : forall owner f args M i n, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) -> index_precondition env M args i n ->
  prepared_operands (index_operands E call sc env args) M i n.
Proof.
  intros * Fn Site [Offset Binder].
  destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
  - destruct (Offset eq_refl) as [p [q [u Ready]]]. eapply retained_offset; eassumption.
  - destruct (Binder "cutoff" eq_refl) as [-> [p Ready]]. eapply retained_binder; eassumption.
  - destruct (Binder "depth" eq_refl) as [-> [p Ready]]. eapply retained_binder; eassumption.
Qed.

Theorem interleaved_site : forall owner f args M m i n, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) -> below m M -> index_precondition env M args i n ->
  forall reverse, ends (grouped_index reverse E call (index_operands E call sc env args))
    (State M m) (index_outcome M m i n).
Proof.
  intros * Fn Site Below Ready. apply group_ends; [exact Below|].
  exact (prepared_at_site _ _ _ _ _ _ Fn Site Ready).
Qed.
End Expressions.
