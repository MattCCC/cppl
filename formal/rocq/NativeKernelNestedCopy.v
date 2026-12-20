(* Execute subtraction through two interior references, allowing
   their owners to coincide. Install the projected donor map locally.
   Both placement and the no-space result concern the entire image. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelObjects NativeKernelLinearState NativeKernelLinear
  NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelNodeSearch NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeKernelAutomaticSubtract NativeKernelImageStorage
  NativeKernelExpressionImage NativeKernelImageNodes NativeKernelImageSubtract
  NativeKernelSubtractDecision NativeKernelSubtractComparison NativeKernelImageExecution
  NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelNestedDonor
  NativeKernelImagePacking NativeKernelPlacedSubtract NativeKernelNodeCapacity.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition nested_run E pos im sc env b u V m R D x y payload s t' :=
  match place_nodes E (allocations im) (length (cells t')) with
  | None => ~ exists ps, length ps = length (cells t') /\ physical E (allocations im) ps
  | Some ps =>
      let k := next s in let start := install_tree (memory s) k t' in
      let checker := install_map (memory (install_map V m u)) (S m) t' in
      length ps = length (cells t') /\ physical E (allocations im) ps /\
      matching_runs E (surrounding im pos D) sc env k (S m) b m 0 u
        (memory start) (S k) (memory checker) (S (S m)) R D x y payload
  end.

Lemma placed_nested_run : forall E pos im sc env b u V m R D x y payload s t',
  suffix_check E (allocations im) (length R) = true -> rows t' = enc_terms R ->
  nested_run E pos im sc env b u V m R D x y payload s t' ->
  let k := next s in let start := install_tree (memory s) k t' in
  let checker := install_map (memory (install_map V m u)) (S m) t' in
  (exists ps, place_nodes E (allocations im) (length R) = Some ps /\
    length ps = length (cells t') /\ physical E (allocations im) ps) /\
  matching_runs E (surrounding im pos D) sc env k (S m) b m 0 u
    (memory start) (S k) (memory checker) (S (S m)) R D x y payload.
Proof.
  intros * Space Rows Compare.
  destruct (suffix_capacity _ _ _ Space) as [ps Plan].
  unfold nested_run in Compare. rewrite (copied_count _ _ Rows), Plan in Compare.
  destruct Compare as (Len & Layout & Both). split; [|exact Both].
  exists ps. rewrite (copied_count _ _ Rows). auto.
Qed.

Theorem successful_nested_subtraction : forall E low under args im sc env M n a b t u
    V m R D x y p q left pos F returned payload,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (enc_expression R x) -> borrowed_offsets under V p = Some left ->
  fetch V q = Some (enc_expression D y) -> borrowed_offsets under V q = Some pos ->
  forallb (accommodates E) (nested_nodes im pos D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> rows t = enc_terms R -> rows u = enc_terms D -> below m V ->
  ends (builder_subtract F (RLoc p) (RLoc q)) (State V m) (Returned returned (expression_success payload)) ->
  memory returned = V /\ m <= next returned /\
  payload = enc_expression (subtract_rows D R) (x-y) /\
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      nested_run E pos im sc env b u V m R D x y payload s t')
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under args im sc env M n a b t u V m R D x y p q left pos F returned payload
    Read L AtL H At Ready T U B Rows Donor BV Success.
  pose proof (live_increasing _ _ _ _ T Rows) as I.
  pose proof (live_increasing _ _ _ _ U Donor) as J.
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read L AtL) as (_ & _ & FR & X & _).
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read H At) as (_ & _ & FD & Y & _).
  destruct (captured_result _ (RLoc p) (RLoc q) _ _ _ _ _ _ _ _
    BV L H FR I X FD J Y Success) as [Keep [Clock [Value Fit]]].
  split; [exact Keep|]. split; [exact Clock|]. split; [exact Value|].
  destruct (local_donor _ _ _ _ BV Donor) as [More Map].
  destruct (nested_table E low under V args im q pos D y u M n b m 0 (memory (install_map V m u)) (S m)
    Read H At Ready U B Donor Map) as [Rep [All Perm]].
  eapply wp_mono; [exact (copy_automatic E (surrounding im pos D) sc env
    (nested_mapping im pos D u) M n a b t u m 0 (memory (install_map V m u)) (S m)
    R D x y T Rep All More Rows FR Donor FD X Y)| |].
  - intros s r (t' & Ret & Copy & Terms & Managed).
    exists t'. split; [exact Ret|]. split; [exact Copy|]. split; [exact Terms|].
    pose proof (image_space E _ im (length (cells t')) All Perm) as Space.
    unfold copy_space in Space. unfold copy_result in Managed. cbv zeta in Managed.
    rewrite (packing_permutation _ E _ _ Perm) in Managed. unfold nested_run.
    destruct (place_nodes E (allocations im) (length (cells t'))) as [ps|]; [|exact Space].
    destruct Managed as [_ [_ [_ Run]]]. split; [exact (proj1 Space)|].
    split; [exact (proj2 Space)|]. eapply managed_comparison; eassumption.
  - intros s e Bad. exact Bad.
Qed.
