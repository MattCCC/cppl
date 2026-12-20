(* The extra check against the original donor cannot turn a grant
   into a refusal while those exact blocks are also in the active set.
   The search order can still affect which address is selected. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelNestedDonor
  NativeKernelSubtractComparison NativeKernelImageSubtract NativeKernelImagePacking
  NativeKernelImageExecution NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedCheck NativeKernelNestedReplay NativeKernelSubtractionInputs
  NativeKernelCallerLifetime NativeKernelExpressionExit NativeKernelTablePairRead
  NativeKernelExpressionImage NativeKernelNestedReservations NativeKernelStackPlacement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma repeated_reservation : forall E work donor rest p,
  room_for E ((work ++ donor) ++ donor ++ rest) p =
  room_for E ((work ++ donor) ++ rest) p.
Proof.
  intros. unfold room_for. rewrite <- !app_assoc.
  rewrite !available_append, !forallb_app.
  repeat match goal with
    | |- context [available ?e ?k ?v work p] => destruct (available e k v work p)
    | |- context [forallb ?test donor] => destruct (forallb test donor)
    end; reflexivity.
Qed.

Theorem resident_room : forall E work donor rest original p,
  Permutation (donor ++ rest) original ->
  room_for E ((work ++ donor) ++ original) p = room_for E ((work ++ donor) ++ rest) p.
Proof.
  intros * Blocks. rewrite <- (room_permutation E _ _ p (Permutation_app_head (work ++ donor) Blocks)).
  apply repeated_reservation.
Qed.

Lemma resident_grant : forall E work donor rest original j,
  Permutation (donor ++ rest) original ->
  let active := work ++ donor in
  (serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) active
     (automatic E original active)) j = None <->
   serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) active
     (automatic E rest active)) j = None).
Proof.
  intros * Blocks active. rewrite !automatic_complete.
  unfold active. fold (room_for E). split; intros [Granted [p Room]]; split; [exact Granted|exists p|exact Granted|exists p].
  - now rewrite (resident_room E _ _ _ _ p Blocks) in Room.
  - now rewrite (resident_room E _ _ _ _ p Blocks).
Qed.

Theorem nested_grant : forall E im pos D work j,
  let donor := nested_nodes im pos D in
  let active := work ++ donor in
  (serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) active
     (automatic E (allocations im) active)) j = None <->
   serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) active
     (automatic E (surrounding im pos D) active)) j = None).
Proof.
  intros. apply (resident_grant E work donor). apply reserve_interval.
Qed.

Definition guarded_request E im step :=
  exists active,
    let addr := automatic E (allocations im) active in
    allocator step = node_allocator E (RInt (KU 32)) (RInt (KI 128)) active addr /\
    forall j, (serves_node (allocator step) j = None <->
      serves_node E j = None /\ exists z, room_for E (active ++ allocations im) z = true) /\
    (serves_node (allocator step) j = None ->
      room_for E (active ++ allocations im) (addr j) = true /\
      (aligned (node_request E) | addr j)%Z /\
      forall p n b, nth_error (window (allocations im) p n) b <> None ->
        exists old, nth_error (window (allocations im) p n) b = Some old /\
          separate (node_at E (addr j)) old = true).

Lemma guarded_charge : forall E im a c b d h u i step,
  charge E (allocations im) a c b d h u i step -> guarded_request E im step.
Proof.
  intros * (f & g & t & z & s & w & Pair & Cursor & Policy & All).
  exists (active_nodes f t u). split; [exact Policy|]. intros j.
  split; [exact (proj1 (All j))|]. intros Grant.
  destruct (proj2 (All j) Grant) as [Fit [Aligned Keep]].
  split.
  - rewrite Policy in Grant. exact (proj2 (proj1 (automatic_placement E (allocations im) (active_nodes f t u) j) Grant)).
  - split; [exact Aligned|]. intros p n k Present.
    destruct (nth_error (window (allocations im) p n) k) as [old|] eqn:At; [|contradiction].
    exists old. split; [reflexivity|].
    pose proof (subrange_safe _ _ _ _ (window_contained _ p n) Keep) as AllOld.
    rewrite Forall_forall in AllOld. apply AllOld. eapply nth_error_In; eassumption.
Qed.

Theorem guarded_steps : forall E im a c b d h u steps,
  (forall i step, nth_error steps i = Some step -> charge E (allocations im) a c b d h u i step) ->
  Forall (guarded_request E im) steps.
Proof.
  intros * Charge. rewrite Forall_forall. intros step Member.
  apply In_nth_error in Member as (i & At). exact (guarded_charge _ _ _ _ _ _ _ _ _ _ (Charge i step At)).
Qed.
