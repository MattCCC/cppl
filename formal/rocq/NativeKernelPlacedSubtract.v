(* Check storage using the original input count, before the local
   tree exists. A positive check removes the no-layout alternative.
   Requests can still be refused by the platform. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelOrderedTableCopy NativeKernelLinearState NativeKernelLinear
  NativeKernelSubtractCopy NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelNodeCapacity NativeKernelImageStorage NativeKernelImageNodes
  NativeKernelExpressionRead NativeKernelCallerHistory NativeKernelImageExecution
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelSubtractComparison
  NativeKernelObservedSubtract.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma copied_count : forall t R, rows t = enc_terms R -> length (cells t) = length R.
Proof. intros t R H. rewrite cells_length, H. unfold enc_terms. apply length_map. Qed.

Definition placed_run E pre im sc env b u V m R D x y payload s t' :=
  let k := next s in let start := install_tree (memory s) k t' in
  let checker := install_map (memory (install_map V m u)) (S m) t' in
  (exists ps, place_nodes E (allocations im) (length R) = Some ps /\
    length ps = length (cells t') /\ physical E (allocations im) ps) /\
  matching_runs E (enclosing pre im D) sc env k (S m) b m 0 u
    (memory start) (S k) (memory checker) (S (S m)) R D x y payload.

Lemma place_before_copy : forall E pre im sc env b u V m R D x y payload s t',
  suffix_check E (allocations im) (length R) = true -> rows t' = enc_terms R ->
  compared_copy E pre im sc env b u V m R D x y payload s t' ->
  placed_run E pre im sc env b u V m R D x y payload s t'.
Proof.
  intros E pre im sc env b u V m R D x y payload s t' Space Rows Compare.
  destruct (suffix_capacity _ _ _ Space) as [ps Plan].
  unfold compared_copy in Compare. rewrite (copied_count _ _ Rows), Plan in Compare.
  destruct Compare as (Len & Layout & Both). split; [|exact Both].
  exists ps. rewrite (copied_count _ _ Rows). auto.
Qed.

Theorem placed_subtraction : forall start E low under pre post im M n a b t u
    V m R D x y lhs rhs depth returned payload sc env,
  history (State [] start) (State V m) ->
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  inspect_expression V lhs = Some (R,x) -> inspect_expression V rhs = Some (D,y) ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> rows t = enc_terms R -> rows u = enc_terms D ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  suffix_check E (allocations im) (length R) = true ->
  builder_subtract E lhs rhs depth (State V m) = Some (Returned returned (expression_success payload)) ->
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      placed_run E pre im sc env b u V m R D x y payload s t')
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros start E low under pre post im M n a b t u V m R D x y lhs rhs depth returned payload sc env
    History Read Left L H T U B Rows Donor Ready Space Done.
  destruct (observed_subtraction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    History Read Left L H T U B Rows Donor) as (o & _ & Unique & _ & Compare).
  destruct (Compare returned payload (eq_sym (Unique depth _ Done))) as [_ [_ Copy]].
  eapply wp_mono; [exact (Copy sc env Ready)| |].
  - intros s r (t' & Ret & Tree & Terms & Run).
    exists t'. split; [exact Ret|]. split; [exact Tree|]. split; [exact Terms|].
    eapply place_before_copy; eassumption.
  - intros s e Bad. exact Bad.
Qed.
