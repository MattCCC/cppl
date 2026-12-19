(* Compare the captured call with a projection derived from its
   arguments. The donor checker map is a fresh local projection of
   the observed rows. No pre-existing map cell or guessed free list
   is needed. A successful abstract copy may still lack a layout. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelObjects NativeKernelLinearState NativeKernelLinear
  NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelNodeSearch NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeKernelAutomaticSubtract NativeKernelImageStorage
  NativeKernelExpressionImage NativeKernelImageNodes NativeKernelImageSubtract
  NativeKernelSubtractDecision NativeKernelSubtractComparison.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma local_donor : forall V m u D,
  below m V -> rows u = enc_terms D ->
  let donor := memory (install_map V m u) in
  below (S m) donor /\
  lookup m donor = Some (Cell 0 (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))).
Proof.
  intros V m u D B Rows donor. unfold donor, install_map. cbn [memory].
  split; [apply below_cons; [eapply below_le; [exact B|lia]|lia]|now rewrite Rows, lookup_cons_eq].
Qed.

Definition compared_copy E pre im sc env b u V m R D x y payload s t' :=
  match place_nodes E (allocations im) (length (cells t')) with
  | None => ~ exists ps, length ps = length (cells t') /\ physical E (allocations im) ps
  | Some ps =>
      let k := next s in let start := install_tree (memory s) k t' in
      let checker := install_map (memory (install_map V m u)) (S m) t' in
      length ps = length (cells t') /\ physical E (allocations im) ps /\
      matching_runs E (enclosing pre im D) sc env k (S m) b m 0 u
        (memory start) (S k) (memory checker) (S (S m)) R D x y payload
  end.

Lemma compare_copy : forall E pre im sc env n b u V m R D x y payload s t',
  increasing R -> increasing D -> difference_fits R D x y ->
  payload = enc_expression (subtract_rows D R) (x-y) ->
  copy_space E im (length (cells t')) ->
  place_nodes E (map (donor_map pre im D u) (cells u) ++ enclosing pre im D) (length (cells t')) =
    place_nodes E (allocations im) (length (cells t')) ->
  copy_result E (enclosing pre im D) sc env n (donor_map pre im D u) b m 0 u
    (memory (install_map V m u)) (S m) R D x y t' s ->
  compared_copy E pre im sc env b u V m R D x y payload s t'.
Proof.
  intros E pre im sc env n b u V m R D x y payload s t' I J Fit Value Space Plan Result.
  unfold copy_space in Space. unfold copy_result in Result. cbv zeta in Result.
  rewrite Plan in Result. unfold compared_copy.
  destruct (place_nodes E (allocations im) (length (cells t'))) as [ps|]; [|exact Space].
  destruct Result as [_ [_ [_ Run]]]. split; [exact (proj1 Space)|].
  split; [exact (proj2 Space)|]. eapply managed_comparison; eassumption.
Qed.

Theorem successful_image_subtraction : forall E low under pre post im sc env M n a b t u
    V m R D x y lhs rhs F returned payload,
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> rows t = enc_terms R -> rows u = enc_terms D ->
  below m V -> gives V lhs (enc_expression R x) -> gives V rhs (enc_expression D y) ->
  ends (builder_subtract F lhs rhs) (State V m) (Returned returned (expression_success payload)) ->
  memory returned = V /\ m <= next returned /\
  payload = enc_expression (subtract_rows D R) (x-y) /\
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      compared_copy E pre im sc env b u V m R D x y payload s t')
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under pre post im sc env M n a b t u V m R D x y lhs rhs F returned payload
    Read Left Ready T U B Rows Donor BV L H Success.
  pose proof (live_increasing _ _ _ _ T Rows) as I.
  pose proof (live_increasing _ _ _ _ U Donor) as J.
  destruct (image_storage _ _ _ _ _ Read) as [W _]. rewrite Forall_forall in W.
  destruct (expression_written _ _ _ _ (W _ Left)) as [FR X].
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as [FD [Y _]].
  destruct (captured_result _ _ _ _ _ _ _ _ _ _ _ BV L H FR I X FD J Y Success)
    as [Keep [Clock [Value Fit]]].
  split; [exact Keep|]. split; [exact Clock|]. split; [exact Value|].
  destruct (local_donor _ _ _ _ BV Donor) as [More Map].
  eapply wp_mono; [exact (subtract_image E low under pre post im sc env M n a b t u m 0
    (memory (install_map V m u)) (S m) R D x y Read Left Ready T U B More Rows Donor Map)| |].
  - intros s r (t' & Ret & Copy & Terms & Space & Plan & Run).
    exists t'. split; [exact Ret|]. split; [exact Copy|]. split; [exact Terms|].
    exact (compare_copy E pre im sc env n b u V m R D x y payload s t' I J Fit Value Space Plan Run).
  - intros s e Bad. exact Bad.
Qed.
