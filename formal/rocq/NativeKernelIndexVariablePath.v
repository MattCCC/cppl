From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition variable_payload i :=
  VObj C_Var [(F_index,VObj C_VarIndex [(F_value,V_index i)])].

Lemma read_variable_node : forall M p i,
  fetch M p = Some (enc_of_term (Var i)) ->
  fetch M (member p F_node) = Some (VAlt 0 (variable_payload i)).
Proof. intros * Term. eapply fetch_member; [exact Term|reflexivity]. Qed.

Lemma read_variable_index : forall M q i, fetch M q = Some (variable_payload i) ->
  fetch M (index_path q) = Some (V_index i).
Proof.
  intros * Payload.
  assert (Field : fetch M (member q F_index) = Some (VObj C_VarIndex [(F_value,V_index i)])).
  { eapply fetch_member; [exact Payload|reflexivity]. }
  eapply fetch_member; [exact Field|reflexivity].
Qed.

Definition inspect_variable p := get_if (RClass C_Var) (RVal (VPtr (Some (member p F_node)))).

Theorem inspect_variable_success : forall M p i,
  fetch M p = Some (enc_of_term (Var i)) ->
  exists q,
    (forall d m, inspect_variable p d (State M m) = Some (Returned (State M m) (RVal (VPtr (Some q))))) /\
    fetch M q = Some (variable_payload i) /\ fetch M (index_path q) = Some (V_index i).
Proof.
  intros * Term. pose proof (read_variable_node _ _ _ Term) as Node.
  set (r := member p F_node) in *.
  assert (Valid : exists c, lookup (root r) M = Some c /\ current r c = true).
  { unfold fetch in Node. destruct (lookup (root r) M) as [c|]; [|discriminate].
    destruct (current r c) eqn:Now; [exists c; now split|discriminate]. }
  destruct Valid as [c [Hit Current]]. exists (extend (generation c) r (PAlt 0)).
  assert (Payload : fetch M (extend (generation c) r (PAlt 0)) = Some (variable_payload i)).
  { eapply fetch_extend; [exact Hit|exact Node|reflexivity]. }
  split; [|exact (conj Payload (read_variable_index _ _ _ Payload))].
  intros d m. unfold inspect_variable. fold r.
  pose proof (loaded_at (VAlt 0 (variable_payload i)) (State M m) r d eq_refl Node) as Loaded.
  unfold get_if,chain. cbn [read NativeCxxMachine.ret]. rewrite Loaded.
  change (has_type (RClass C_Var) (variable_payload i)) with true.
  cbn beta iota. unfold part. cbn [memory]. now rewrite Hit,Current.
Qed.

Theorem variable_site_ready : forall M p i q n env a u,
  fetch M p = Some (enc_of_term (Var i)) ->
  (exists d m, inspect_variable p d (State M m) = Some (Returned (State M m) (RVal (VPtr (Some q))))) ->
  (exists t, assoc "variable" env = Some (BObj t a)) ->
  (exists t, assoc "amount" env = Some (BObj t u)) ->
  fetch M a = Some (VPtr (Some q)) -> fetch M u = Some (V_index n) ->
  fits_index i -> fits_index n -> index_precondition env M offset_args i n.
Proof.
  intros * Term [d [m Got]] A B Pointer Amount I N.
  destruct (inspect_variable_success _ _ _ Term) as [r [Read [_ Index]]].
  rewrite Read in Got. injection Got as ->.
  split.
  - intros _. exists a,q,u. unfold offset_ready. auto 8.
  - intros x Bad. discriminate.
Qed.

Lemma binder_site_ready : forall env M x p i, binder_ready env M x p i ->
  index_precondition env M (binder_args x) i 1.
Proof.
  intros * Good. split; [discriminate|]. intros y Eq. injection Eq as ->. eauto.
Qed.
