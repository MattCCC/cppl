(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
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
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Erasures can rebalance the tree. Retire precisely the lost cells
   without assuming that either traversal order was preserved. *)
Lemma split_survivors : forall ys xs : list nat, NoDup ys -> incl ys xs ->
  exists gone, Permutation xs (gone ++ ys).
Proof.
  induction ys as [|y ys IH];intros xs Unique Sub.
  - exists xs. now rewrite app_nil_r.
  - inversion Unique as [|z zs Fresh Tail];subst.
    destruct (in_split y xs (Sub y (or_introl eq_refl))) as (a & b & ->).
    assert (Rest : incl ys (a ++ b)).
    { intros z Member. specialize (Sub z (or_intror Member)).
      rewrite in_app_iff in Sub |- *. cbn [In] in Sub. intuition congruence. }
    destruct (IH _ Tail Rest) as [gone Parts].
    exists gone. eapply Permutation_trans;[symmetry;apply Permutation_middle|].
    eapply Permutation_trans;[apply perm_skip;exact Parts|]. apply Permutation_middle.
Qed.

Lemma no_duplicate_cells : forall h lower tag loc xs, booked h lower tag loc xs -> NoDup xs.
Proof.
  intros * Frame. apply (NoDup_map_inv tag). exact (proj1 (booked_unique _ _ _ _ _ Frame)).
Qed.

Theorem retired_members : forall h lower tag loc xs ys gone,
  booked h lower tag loc xs -> Permutation xs (gone ++ ys) ->
  forall x, In x gone <-> In x xs /\ ~ In x ys.
Proof.
  intros * Frame Parts x.
  pose proof (Permutation_NoDup Parts (no_duplicate_cells _ _ _ _ _ Frame)) as Unique.
  apply nodup_app_iff in Unique as [_ [_ Apart]]. split.
  - intros Member. split;[|exact (Apart _ Member)].
    apply (Permutation_in _ (Permutation_sym Parts)). apply in_or_app. now left.
  - intros [Old Out]. pose proof (Permutation_in _ Parts Old) as Member.
    apply in_app_iff in Member. tauto.
Qed.

Theorem retire_cells : forall heap lower reserve tag loc t u last gone,
  two_tables heap lower reserve tag loc t u ->
  Permutation (cells t) (gone ++ cells last) ->
  exists full, replay_events heap (relinquish (tickets tag loc gone)) = Some full /\
    serial full = serial heap /\
    two_tables full lower reserve tag loc last u /\
    Forall (retired full) (map tag gone) /\
    Forall (keeps (map fst lower)) (relinquish (tickets tag loc gone)).
Proof.
  intros * [Frame Donor] Order.
  assert (Parts : Permutation (tickets tag loc (cells t))
    (tickets tag loc gone ++ tickets tag loc (cells last))).
  { unfold tickets. rewrite <- map_app. now apply Permutation_map. }
  destruct (release_selected _ _ _ _ _ Frame Parts) as (full & Run & Left & Gone).
  exists full. split;[exact Run|]. split;[exact (release_serial _ _ _ Run)|].
  split;[exact (conj Left Donor)|]. split;[now rewrite ticket_ids in Gone|].
  exact (still_live_not_dropped _ _ _ _ (proj1 Frame) Run (prefix_member _ _ _ Left)).
Qed.

Definition erased_inventory heap lower reserve tag loc t u last count :=
  exists gone full, Permutation (cells t) (gone ++ cells last) /\ length gone = count /\
    replay_events heap (relinquish (tickets tag loc gone)) = Some full /\
    serial full = serial heap /\ two_tables full lower reserve tag loc last u /\
    Forall (retired full) (map tag gone) /\
    Forall (keeps (map fst lower)) (relinquish (tickets tag loc gone)).

Theorem shrink_inventory : forall heap lower reserve tag loc t u last count,
  two_tables heap lower reserve tag loc t u ->
  NoDup (cells last) -> incl (cells last) (cells t) ->
  length (rows last) + count = length (rows t) ->
  erased_inventory heap lower reserve tag loc t u last count.
Proof.
  intros * Frame Unique Sub Size.
  destruct (split_survivors _ _ Unique Sub) as [gone Parts].
  pose proof (Permutation_length Parts) as Count.
  rewrite length_app,!cells_length in Count.
  destruct (retire_cells _ _ _ _ _ _ _ _ _ Frame Parts) as [full Log].
  exists gone,full. split;[exact Parts|]. split;[lia|exact Log].
Qed.

Theorem erased_capacity : forall heap lower reserve tag loc t u last count,
  erased_inventory heap lower reserve tag loc t u last count ->
  exists gone full, length gone = count /\
    replay_events heap (relinquish (tickets tag loc gone)) = Some full /\
    Permutation (active_nodes loc last u ++ reserve) (inventory full).
Proof.
  intros * (gone & full & _ & Size & Run & _ & Frame & _).
  exists gone,full. exact (conj Size (conj Run (two_inventory _ _ _ _ _ _ _ Frame))).
Qed.

Theorem logged_erasure : forall E tk tv f dom less ltb a c b d o g h t u M n V m args heap lower reserve tag,
  two_tables heap lower reserve tag f t u ->
  steady less -> strict_weak dom less ltb ->
  (forall x, dom x -> native_key tk x) ->
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  incl args (borrowed_keys u) ->
  wp (run_keys (fun q => table_run E tk tv less tb_erase [RLoc (at_cell a); RLoc q]) (map fst args))
    (fun s results => n <= next s /\ touches (a :: cells t) M (memory s) /\
      wp (run_keys (map_erase kernel_layout less (at_cell c)) (map snd args))
        (fun v answers => next v = m /\ touches [c] V (memory v) /\
          exists bs last,
            length bs = length args /\ results = booleans bs /\ answers = counts bs /\
            length (rows last) + count_occ Bool.bool_dec bs true = length (rows t) /\
            incl (cells last) (cells t) /\
            paired_tables E tk tv f dom ltb a c b d o (g + count_occ Bool.bool_dec bs true) h last u s v /\
            erased_inventory heap lower reserve tag f t u last (count_occ Bool.bool_dec bs true) /\
            Forall (external_key tk dom (memory s) a last) (borrowed_keys u))
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c b d o g h t u M n V m args heap lower reserve tag
    Frame Clock Order Scalar Pair Keys.
  eapply wp_mono;[exact (erase_borrowed E tk tv f dom less ltb a c b d o g h t u M n V m args
    Clock Order Scalar Pair Keys)| |intros ? ? Bad;exact Bad].
  intros s results [Time [Touched Runs]]. split;[exact Time|]. split;[exact Touched|].
  eapply wp_mono;[exact Runs| |intros ? ? Bad;exact Bad].
  intros v answers (Size & Changed & bs & last & Len & Left & Right & Many & Sub & After & Again).
  split;[exact Size|]. split;[exact Changed|]. exists bs,last.
  split;[exact Len|]. split;[exact Left|]. split;[exact Right|]. split;[exact Many|].
  split;[exact Sub|]. split;[exact After|]. split;[|exact Again].
  pose proof After as [_ [_ [_ [[_ _ Resident _] _]]]].
  exact (shrink_inventory _ _ _ _ _ _ _ _ _ Frame
    (placed_unique E tk tv _ (ex_intro _ f Resident)) Sub Many).
Qed.
