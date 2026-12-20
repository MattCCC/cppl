From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees NativeKernelIndexVariablePath NativeKernelIndexUniform
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelIndexDepth NativeKernelIndexFinite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Lemma find_use : forall table i args, In (i,args) (index_usage table) ->
  exists f, In (i,f) table /\ In (index_id,args) (body_sites f).
Proof.
  intros * Inside. apply in_flat_map in Inside as [[k f] [InTable Site]].
  apply in_map_iff in Site as [[j es] [Eq Chosen]]. cbn [fst snd] in Eq.
  injection Eq as -> ->. apply filter_In in Chosen as [Call Match].
  cbn [fst snd] in Match. apply Pos.eqb_eq in Match. subst j. now exists f.
Qed.

Theorem offset_in_source : exists f, In (substitution_function "shift" 0,f) kernel_functions /\
  In (index_id,offset_args) (body_sites f).
Proof. apply find_use. rewrite index_usage_exact. now left. Qed.

Theorem binder_in_source : forall x, x = "cutoff" \/ x = "depth" ->
  exists owner f, In (owner,f) kernel_functions /\ In (index_id,binder_args x) (body_sites f).
Proof.
  intros x [-> | ->].
  - exists (substitution_function "shift" 1). apply find_use. rewrite index_usage_exact. now right; left.
  - exists (substitution_function "instantiate" 1). apply find_use. rewrite index_usage_exact.
    now right; right; right; left.
Qed.

Lemma below_extended : forall s v, below (next s) (memory s) ->
  below (next (extended s v)) (memory (extended s v)).
Proof.
  intros * Fresh. cbn [extended next memory]. apply below_cons; [eapply below_later; [exact Fresh|lia]|lia].
Qed.

Definition variable_env env m :=
  ("variable",BObj RAny (at_cell (S m)))::("amount",BObj index_type (at_cell m))::env.

Definition variable_store M m n q :=
  extended (extended (State M m) (V_index n)) (VPtr (Some q)).

Theorem build_variable_frame : forall M m p i n env, below m M ->
  fetch M p = Some (enc_of_term (Var i)) -> term_fits (Var i) -> fits_index n ->
  exists q,
    (forall d, inspect_variable p d (State M m) = Some (Returned (State M m) (RVal (VPtr (Some q))))) /\
    below (S (S m)) (memory (variable_store M m n q)) /\
    index_precondition (variable_env env m) (memory (variable_store M m n q)) offset_args i n.
Proof.
  intros * Low VarAt Good Bound.
  destruct (inspect_variable_success _ _ _ VarAt) as [q [Read [_ Index]]].
  exists q. split; [intros; apply Read|].
  pose proof (below_extended (State M m) (V_index n) Low) as First.
  split; [exact (below_extended _ (VPtr (Some q)) First)|].
  split; [|intros x H; discriminate].
  intros _. exists (at_cell (S m)),q,(at_cell m).
  split; [exists RAny; reflexivity|]. split; [exists index_type; reflexivity|].
  split.
  - apply fetch_here.
  - split.
    + eapply fetch_extends; [exact Index|].
      eapply extends_trans; [exact (parameter_extends M m (V_index n) Low)|].
      exact (parameter_extends _ _ _ First).
    + split.
      * eapply fetch_extends; [|exact (parameter_extends _ _ _ First)]. apply fetch_here.
      * exact (conj Good Bound).
Qed.

Definition binder_env env (x : string) m := (x,BObj index_type (at_cell m))::env.

Lemma build_binder_frame : forall M m env x i,
  x = "cutoff" \/ x = "depth" -> below m M -> fits_index i ->
  let t := extended (State M m) (V_index i) in
  below (S m) (memory t) /\ index_precondition (binder_env env x m) (memory t) (binder_args x) i 1.
Proof.
  intros * Name Low Ready t. split; [exact (below_extended (State M m) _ Low)|].
  apply binder_site_ready with (at_cell m). split; [destruct Name as [-> | ->]; reflexivity|].
  split.
  - exists index_type. unfold binder_env. cbn [assoc]. now rewrite String.eqb_refl.
  - split; [apply fetch_here|assumption].
Qed.
