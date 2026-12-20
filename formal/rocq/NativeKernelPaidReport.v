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
From CppL Require Import NativeKernelEntryHistory.
From CppL Require Import NativeKernelTableLedger.
From CppL Require Import NativeKernelPaidTraversal.
From CppL Require Import NativeKernelPaidLoop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition paid_pair E lower reserve heap tag f t sc env a c b d h u M n V m R D x y :=
  exists steps pre view how s w,
    let j := after_clock how (next pre) in let k := after_clock how (next view) in
    let F := exit_policy E steps k j x y how in
    logged_end E lower reserve u heap tag f t steps a c b d h pre view (after_constant x y how) s w /\
    intervals m n steps /\ bounded_log m n (next view) (next pre) steps /\
    Forall (routed F) steps /\
    (forall site, phase x y how = Some site -> text_request F k site = text_request E j site) /\
    (exists z, n <= z /\ managed E (automatic E reserve) a c b d h u 0 (State M z) (State V m) steps) /\
    walk_result E a c b d h u R D steps pre view how /\
    j <= next s /\ k <= next w /\
    (phase x y how <> None -> j < next s /\ k < next w) /\
    ends (reported E E sc env x y (release_terms a) (source_loop E a b steps)) (State M n)
      (delivered E j x y how s) /\
    ends (reported E F sc env x y (free_cell c) (checker_loop E F c d h)) (State V m)
      (delivered E j x y how w) /\
    output_ok E a c b d h u R D x y j how s w.


Theorem paid_report : forall E lower reserve heap tag sc env f a c b d g h t u M n V m R D x y,
  two_tables heap lower reserve tag f t u ->
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  paid_pair E lower reserve heap tag f t sc env a c b d h u M n V m R D x y.
Proof.
  intros E lower reserve heap tag sc env f a c b d g h t u M n V m R D x y Frame Pair BV Rows Fit Donor Good X Y.
  pose proof Pair as [_ [_ [_ [[T _ _ _] _]]]].
  destruct (paid_loop E lower reserve heap tag f a c b d g h t u M n V m R D Frame Pair BV Rows
    (live_increasing _ _ _ _ T Rows) Fit Donor Good)
    as (steps & [N l] & [W p] & how & Logged & Times & Bounds & Src & Left & Right & Post).
  cbn [next] in Bounds.
  pose (j := after_clock how l). pose (k := after_clock how p).
  pose (F := exit_policy E steps k j x y how).
  destruct (one_exit_policy E _ _ _ _ _ x y how Times Bounds) as [Route [Text Same]].
  destruct Logged as (actions & full & tag' & f' & last & g' & Trail & Final).
  pose proof Final as [_ [_ [_ [[_ B _ _] _]]]].
  assert (BW : below p W).
  { destruct how.
    - exact (proj1 (proj2 Post)).
    - destruct Post as (? & ? & ? & ? & _ & _ & Bound & _). exact Bound.
    - destruct Post as (? & ? & ? & ? & _ & _ & _ & _ & Bound & _). exact Bound. }
  pose (N' := drop a (dropped last N)). pose (W' := drop c W).
  assert (Clean : forall z, l <= z ->
    ends (release_terms a) (State N z) (Returned (State N' z) tt)).
  { intros z Time. exact (proj1 (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final Time))). }
  assert (Free : forall z, p <= z ->
    ends (free_cell c) (State W z) (Returned (State W' z) tt)).
  { intros z Time. exact (proj1 (proj2 (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (later_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z Final (le_n l))))). }
  destruct (delivery E E sc env x y _ _ _ _ _ _ how B Y Left Clean) as (l' & Lo & More & A).
  destruct (delivery E F sc env x y _ _ _ _ _ _ how BW Y (Right F Route) Free) as (p' & Hi & Next & C).
  exists steps,(State N l),(State W p),how,
    (State (kept (after_constant x y how) N N') l'),(State (kept (after_constant x y how) W W') p').
  cbn [next]. split.
  { exists actions,full,tag',f',last,g'. exact (conj Trail (conj Final (conj eq_refl eq_refl))). }
  split; [exact Times|]. split; [exact Bounds|]. split; [exact Route|].
  split; [exact Text|]. split; [exact Src|]. split; [exact Post|].
  split; [exact Lo|]. split; [exact Hi|]. split; [intros H; auto|].
  split; [exact A|]. split; [rewrite <- Same; exact C|].
  split; [|intros; apply diagnostic_status].
  destruct (after_constant x y how) as [| |e] eqn:Decision.
  - destruct how; try discriminate. cbn [after_constant] in Decision.
    destruct (in_kind (KI 128) (x-y)) eqn:OK; [|discriminate].
    destruct Post as (_ & _ & f0 & g0 & t0 & P & Output & Fit').
    split; [now apply wide_in_kind|]. split; [exact Fit'|]. exists f0,g0,t0.
    split; [|exact Output]. eapply later_stores; [exact P|cbn [next after_clock] in Lo; lia].
  - destruct (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final) as (_ & _ & Kept & Map & _).
    exact (conj Kept (conj Map I)).
  - destruct (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final) as (_ & _ & Kept & Map & _).
    split; [exact Kept|]. split; [exact Map|].
    destruct how; cbn [after_constant] in Decision; try discriminate.
    + destruct (in_kind (KI 128) (x-y)); discriminate.
    + injection Decision as ->. destruct Post as (? & ? & ? & ? & _ & _ & Kind & _). exact Kind.
Qed.

Theorem paid_managed : forall E lower reserve heap tag f t sc env a c b d h u M n V m R D x y,
  paid_pair E lower reserve heap tag f t sc env a c b d h u M n V m R D x y ->
  managed_pair E (automatic E reserve) sc env a c b d h u M n V m R D x y.
Proof.
  intros * (steps & pre & view & how & s & w & Log & Managed).
  exists steps,pre,view,how,s,w. exact Managed.
Qed.

Theorem paid_origin : forall E lower reserve heap tag f t sc env a c b d h u M n V m R D x y,
  paid_pair E lower reserve heap tag f t sc env a c b d h u M n V m R D x y ->
  two_tables heap lower reserve tag f t u.
Proof.
  intros * (steps & pre & view & how & s & w &
    (actions & full & tag' & loc' & last & g' & Trail & _) & _).
  exact (trail_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail).
Qed.
