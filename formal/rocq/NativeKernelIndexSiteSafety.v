From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees NativeKernelIndexVariablePath NativeKernelIndexUniform
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelIndexDepth NativeKernelIndexFinite NativeKernelIndexSiteFrames CheckedSubstitution NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition index_guarantee E sc env args s o :=
  (forall d ev r, site_run E sc env args ev -> ev d s = Some r -> r = o) /\
  (exists bound, forall d ev, bound <= d -> site_run E sc env args ev -> ev d s = Some o).

Theorem index_guaranteed : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  index_guarantee E sc env args (State M m)
    (index_outcome M (next (begun (index_operands E (kernel E) sc env args) (State M m))) i n).
Proof.
  intros * Fn Site E sc env M m i n Below Ready. split.
  - intros d ev r Run Done.
    exact (finite_index_result _ _ _ Fn Site E sc env M m i n ev d r Below Ready Run Done).
  - exact (common_index_depth _ _ _ Fn Site _ _ _ _ _ _ _ Below Ready).
Qed.

Theorem binders_guaranteed : forall E sc env x M m i,
  x = "cutoff" \/ x = "depth" -> below m M -> fits_index i ->
  let t := extended (State M m) (V_index i) in
  index_guarantee E sc (binder_env env x m) (binder_args x) t
    (index_outcome (memory t) (S m) i 1).
Proof.
  intros * Name Low Fit t. destruct (binder_in_source _ Name) as [o [f [Fn Site]]].
  destruct (build_binder_frame _ _ env _ _ Name Low Fit) as [Fresh Ready].
  pose proof (index_guaranteed _ _ _ Fn Site E sc _ _ _ _ _ Fresh Ready) as Rule.
  rewrite (binder_operands E (kernel E) sc (binder_env env x m) x index_type (at_cell m)) in Rule
    by (unfold binder_env; cbn [assoc]; now rewrite String.eqb_refl).
  exact Rule.
Qed.

Theorem variable_guaranteed : forall E sc env M m p i n, below m M ->
  fetch M p = Some (enc_of_term (Var i)) -> term_fits (Var i) -> fits_index n ->
  exists q,
    (forall d, inspect_variable p d (State M m) = Some (Returned (State M m) (RVal (VPtr (Some q))))) /\
    let s := variable_store M m n q in
    index_guarantee E sc (variable_env env m) offset_args s
      (index_outcome (memory s) (S (S (S m))) i n).
Proof.
  intros * Low Term Fits Amount. destruct offset_in_source as [f [Fn Site]].
  destruct (build_variable_frame _ _ _ _ _ env Low Term Fits Amount) as [q [Read [Fresh Ready]]].
  exists q. split; [exact Read|].
  pose proof (index_guaranteed _ _ _ Fn Site E sc _ _ _ _ _ Fresh Ready) as Rule.
  rewrite (offset_operands E (kernel E) sc (variable_env env m) index_type (at_cell m)) in Rule
    by reflexivity.
  exact Rule.
Qed.

Definition computed_index (s : state) (j : option nat) : outcome state rv :=
  let t := State (memory s) (S (S (S (S (next s))))) in
  match j with Some k => Returned t (RVal (V_index k)) | None => Raised t SubstitutionFailure end.

Lemma index_by_checked : forall M m i n,
  index_outcome M m i n = computed_index (State M m) (checked_index_add index_bound i n).
Proof. intros. unfold index_outcome,checked_index_add. destruct (Nat.ltb _ _); reflexivity. Qed.

Theorem shift_at_cutoff : forall E sc env M m p i n c, below m M ->
  fetch M p = Some (enc_of_term (Var i)) -> term_fits (Var i) -> fits_index n ->
  n <> 0 -> c <= i ->
  exists q j,
    (forall d, inspect_variable p d (State M m) = Some (Returned (State M m) (RVal (VPtr (Some q))))) /\
    checked_shift index_bound n c (Var i) = option_map Var j /\
    let s := variable_store M m n q in
    index_guarantee E sc (variable_env env m) offset_args s (computed_index (State (memory s) (S (next s))) j).
Proof.
  intros * Low Term Fits Amount Nonzero Cut.
  destruct (variable_guaranteed E sc env M m p i n Low Term Fits Amount) as [q [Hit Rule]].
  exists q,(checked_index_add index_bound i n). split; [exact Hit|]. split.
  - rewrite checked_shift_var by assumption. rewrite (proj2 (Nat.ltb_ge _ _) Cut).
    destruct (checked_index_add index_bound i n); reflexivity.
  - cbn zeta in Rule. rewrite index_by_checked in Rule. exact Rule.
Qed.
