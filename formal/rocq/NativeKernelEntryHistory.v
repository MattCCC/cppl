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
From CppL Require Import NativeKernelOpenInventory.
From CppL Require Import NativeKernelLoggedSubscript.
From CppL Require Import NativeKernelBookedEntry.
From CppL Require Import NativeKernelTicketDelta.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions :=
  exists opened x mid additions releases,
    actions = additions ++ releases /\
    open_log E reserve n t u heap tag f (has_key v R) x (below_count v R)
      opened mid tag' loc' additions /\
    replay_events heap additions = Some mid /\
    two_tables mid lower reserve tag' loc' opened u /\
    refund mid lower reserve tag' loc' opened u (below_count v R) x last full releases.

Lemma history_end : forall E reserve lower heap tag f t u n R v full tag' loc' last actions,
  cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions ->
  replay_events heap actions = Some full /\ two_tables full lower reserve tag' loc' last u.
Proof.
  intros * (opened & x & mid & adds & drops & -> & _ & Run & _ & Finish & Frame & _).
  split;[now rewrite replay_append,Run|exact Frame].
Qed.

Definition served_entry A (hit : bool) (event : option (nat * nat)) :=
  match event with
  | None => hit = true
  | Some (_,j) => hit = false /\ serves_node A j = None
  end.

Definition booked_exit E reserve lower heap tag f t u n M V m a c b d h R v y s w event how full actions :=
  match how with
  | Failed e =>
    actions = [] /\ full = heap /\ memory s = M /\ w = State V (S m) /\
    only_allocation e /\ has_key v R = false /\
    exists j, event = Some (m,j) /\ serves_node (charged_policy E reserve f t u) j = Some e /\
      (serves_node E j <> None \/ ~space_for E (inventory heap) 1)
  | _ =>
    served_entry (charged_policy E reserve f t u) (has_key v R) event /\
    exists tag' loc' g' last,
      cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions /\
      settled_entry E a c b d h u R v y s w (match how with Continue => true | _ => false end) g' last loc'
  end.

Theorem exit_entry : forall E reserve lower heap tag f t u n M V m a c b d h R v y s w event how full actions,
  booked_exit E reserve lower heap tag f t u n M V m a c b d h R v y s w event how full actions ->
  entry_exit E a c b d h u R v y s w how /\ replay_events heap actions = Some full.
Proof.
  intros * Exit. destruct how;
    [| |destruct Exit as (-> & -> & _ & _ & Storage & Miss & _);exact (conj (conj Storage Miss) eq_refl)].
  all: destruct Exit as (_ & tag' & loc' & g' & last & History & Settled);
    split;[exact (settled_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Settled)|
           exact (proj1 (history_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History))].
Qed.

Lemma history_serial : forall E reserve lower heap tag f t u n R v full tag' loc' last actions,
  cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions ->
  serial full = (if has_key v R then serial heap else S (serial heap)).
Proof.
  intros * (opened & x & mid & adds & drops & _ & Open & _ & _ & End).
  rewrite (refund_serial _ _ _ _ _ _ _ _ _ _ _ _ End).
  exact (proj1 (open_log_serial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open)).
Qed.

Theorem history_charge : forall E reserve lower heap tag f t u n R v full tag' loc' last actions,
  cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions ->
  grant_count actions = (if has_key v R then 0 else 1).
Proof.
  intros * History. pose proof (proj1 (history_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History)) as Run.
  pose proof (history_serial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History) as Time.
  rewrite (serial_exact _ _ _ Run) in Time. destruct (has_key v R);lia.
Qed.

Theorem logged_entry : forall E f a c b d g h t u M n V m R i z v y heap lower reserve tag,
  two_tables heap lower reserve tag f t u ->
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  nth_error (cells u) i = Some z -> nth_error (rows u) i = Some (V_index v,wide y) ->
  fits_index v -> fits_wide y ->
  let A := charged_policy E reserve f t u in
  exists event s w how full actions,
    advances m n s w event /\
    ends (source_entry E A a z) (State M n) (exit_at s how) /\
    (forall F, routed F (Trial A event) -> ends (map_entry E F c d h i) (State V m) (exit_at w how)) /\
    booked_exit E reserve lower heap tag f t u n M V m a c b d h R v y s w event how full actions.
Proof.
  intros E f a c b d g h t u M n V m R i z v y heap lower reserve tag Frame Pair BV Rows Inc Fit C Row Iv Y A.
  destruct (donor_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair C Row) as (_ & _ & _ & Borrow).
  pose proof Pair as [_ [_ [_ [[_ _ _ Map] [U _ _ Right]]]]].
  rewrite Rows in Map.
  pose proof (load_index _ m _ _ _ _ _ _ Right Row) as Key.
  pose proof (table_keys _ _ _ _ _ U) as Keys.
  apply Forall_forall with (x := (V_index v,wide y)) in Keys; [|exact (nth_error_In _ _ Row)].
  change (index_domain (V_index v)) in Keys.
  destruct (open_booked E f a c b d g h t u M n V m R v z heap lower reserve tag Pair Frame BV Rows Inc Borrow)
    as [[s r|s e| |] [Source Post]]; try contradiction.
  2: { destruct Post as [Keep [Miss [j [Time [Fail [Storage [Replay Reason]]]]]]].
       exists (Some (m,j)),s,(State V (S m)),(Failed e),heap,[].
       split; [split; [cbn [next]; lia|exact Time]|].
       split; [eapply interrupted_chain; exact Source|]. split.
       - intros F Route. eapply completed_chain; [exact Key|]. eapply interrupted_chain.
         eapply replay_row; [exact Keys|exact Inc|exact Map| |exact Replay].
         intros _. unfold serves_row at 2. rewrite node_view_request. exact Route.
       - split;[reflexivity|]. split;[reflexivity|]. split;[exact Keep|]. split;[reflexivity|].
         split;[exact Storage|]. split;[exact Miss|]. exists j. exact (conj eq_refl (conj Fail Reason)). }
  destruct Post as [Ns [P [p [Grant [-> [[w checkref| | |] [Run Post]]]]]]]; try contradiction.
  destruct Post as [Time Ready].
  destruct Ready as (opened & q & mid & tag' & loc' & adds & Loc & -> & At & Terms & Bound &
    Priced & Log & Enter & Live).
  unfold node_mapped,member,at_cell in Loc. injection Loc as <-.
  destruct (paid_delta E a c b d h u R v s w i z y loc' (subscript_generation (has_key v R) g)
    opened p mid lower reserve tag' At Terms Bound Priced Live Inc Fit Iv Y C Row)
    as (s' & w' & done & Left & RightRun & Later & Next & gen & last & full & drops & End & After).
  assert (Policy : exists event, served_entry A (has_key v R) event /\ advances m n s' w' event /\
    forall F, routed F (Trial A event) -> has_key v R = false -> serves_row F m = serves_row P m).
  { unfold replay_for in Grant. destruct (has_key v R) eqn:Found.
    - exists None. split;[reflexivity|]. split; [cbn [advances subscript_generation] in *; lia|intros; discriminate].
    - destruct Grant as [j [[Lo Hi] [Permit ->]]].
      assert (B : p < next s).
      { pose proof Priced as [_ [_ [_ [[T SourceBound _ _] _]]]].
        exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ T) SourceBound (nth_error_In _ _ At)). }
      exists (Some (m,j)). split;[exact (conj eq_refl Permit)|]. split; [cbn [advances subscript_generation] in *; lia|].
      intros F Route _. unfold serves_row at 2. rewrite node_view_request. exact Route. }
  destruct Policy as [event [Served [Clock Route]]].
  exists event,s',w',(if done then Continue else Overflow),full,(adds ++ drops). split; [exact Clock|].
  split.
  - eapply completed_chain; [exact Source|]. destruct done; exact Left.
  - split.
    + intros F Use. eapply completed_chain; [exact Key|].
      eapply completed_chain; [eapply replay_row; [exact Keys|exact Inc|exact Map|exact (Route F Use)|exact Run]|].
      destruct done; exact RightRun.
    + assert (History : cell_history E reserve lower heap tag f t u n R v full tag' loc' last (adds ++ drops)).
      { exists opened,p,mid,adds,drops. exact (conj eq_refl (conj Log (conj Enter (conj Live End)))). }
      destruct done;split;[exact Served| |exact Served|];
        exists tag',loc',gen,last; exact (conj History After).
Qed.
