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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition open_transition E reserve n t u heap lower tag loc a c b d g h s r w y :=
  exists i z t' found full tag' loc' actions,
    r = RLoc (node_mapped z) /\ y = RLoc (mapped_place c (subscript_generation found g) i) /\
    nth_error (cells t') i = Some z /\
    term_pair E loc' a c b d (subscript_generation found g) h t' u s w /\
    open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions /\
    replay_events heap actions = Some full /\ two_tables full lower reserve tag' loc' t' u.

Theorem subscript_transition : forall E F f a c b d g h t u M n V m x s r w y heap lower reserve tag,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  two_tables heap lower reserve tag f t u ->
  let A := charged_policy E reserve f t u in
  result_for A F index_domain index_less (RInt (KU 32)) (RInt (KI 128)) a c None g t M n V m
    x (wide 0) s r w y ->
  table_rep A (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u s w ->
  open_transition E reserve n t u heap lower tag f a c b d g h s r w y.
Proof.
  intros * Pair Frame A Result Right.
  assert (Priced : term_pair A f a c b d g h t u (State M n) (State V m)) by now apply reprice_pair.
  destruct (subscript_placement A F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Priced Result Right)
    as (i & z & t' & found & Loc & Ref & CellAt & Place).
  destruct found.
  - destruct Place as [-> Same]. exists i,z,t,true,heap,tag,f,[].
    split;[exact Loc|]. split;[exact Ref|]. split;[exact CellAt|]. split.
    + eapply restore_pair. exact Same.
    + split;[unfold open_log;now repeat split|]. exact (conj eq_refl Frame).
  - destruct Place as (Fresh & Changed & Put).
    destruct (charge_new_cell E f a c b d g h t u M n V m heap lower reserve tag z i t' Pair Frame Fresh Changed)
      as (full & actions & tag' & new & Fits & Log).
    exists i,z,t',false,full,tag',(put_block f z new),actions.
    split;[exact Loc|]. split;[exact Ref|]. split;[exact CellAt|]. split.
    + eapply restore_pair. exact (proj2 (Put new Fits)).
    + split;[exact Log|]. exact (open_log_replay E reserve n t u heap tag f false z i t' full tag' (put_block f z new) actions lower Frame Log).
Qed.

Definition indexed_open E reserve M n t u heap lower tag loc a c b d g h v V m s r :=
  let A := charged_policy E reserve loc t u in
  n <= next s /\ exists F i found z,
    subscript_at A index_domain index_less natural_order
      (* The source cursor and position are supplied by the borrowed lookup. *)
      M a t (V_index v) (wide 0) n s r (State V m) i found /\
    r = RLoc (node_mapped z) /\ replay_for A n m found z F /\
    wp (checker_subscript F c v)
      (fun w y => open_transition E reserve n t u heap lower tag loc a c b d g h s r w y)
      (fun _ _ => False) (State V m).

Theorem logged_subscript : forall E f a c b d g h t u M n V m v z heap lower reserve tag,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  two_tables heap lower reserve tag f t u ->
  In (node_key z,V_index v) (borrowed_keys u) ->
  wp (term_subscript (charged_policy E reserve f t u) a z)
    (indexed_open E reserve M n t u heap lower tag f a c b d g h v V m)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Pair Frame Borrow. pose (A := charged_policy E reserve f t u).
  assert (Priced : term_pair A f a c b d g h t u (State M n) (State V m)) by now apply reprice_pair.
  eapply wp_mono;[exact (borrowed_replay A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (node_key z)
    (V_index v) (wide 0) index_steady index_order scalar_key Priced Borrow eq_refl)| |intros ? ? Bad;exact Bad].
  intros s r (Time & F & i & found & q & Pos & Loc & Policy & Check).
  split;[exact Time|]. exists F,i,found,q. split;[exact Pos|].
  split;[exact Loc|]. split;[exact Policy|].
  eapply wp_mono;[exact Check| |intros ? ? Bad;exact Bad].
  intros w y [Result Right].
  exact (subscript_transition E F f a c b d g h t u M n V m (V_index v) s r w y heap lower reserve tag Pair Frame Result Right).
Qed.
