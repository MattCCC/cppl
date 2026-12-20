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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition paid_walk E lower reserve heap tag f t a c b d h u i R work s w :=
  exists steps s' w' how,
    (exists actions full tag' loc' last g',
      table_log E lower reserve u heap tag f t steps actions full tag' loc' last /\
      term_pair E loc' a c b d g' h last u s' w') /\
    intervals (next w) (next s) steps /\
    bounded_log (next w) (next s) (next w') (next s') steps /\
    managed E (automatic E reserve) a c b d h u i s w steps /\
    ends (source_rows E a steps (option_map at_cell (nth_error (cells u) i))) s (exit_at s' how) /\
    (forall F, Forall (routed F) steps ->
       ends (checker_rows E F c d h i (length work)) w (exit_at w' how)) /\
    walk_result E a c b d h u R work steps s' w' how.

Theorem paid_rows : forall work E lower reserve heap tag f a c b d g h t u M n V m i R,
  two_tables heap lower reserve tag f t u ->
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  skipn i (rows u) = enc_terms work -> rows_fit work ->
  paid_walk E lower reserve heap tag f t a c b d h u i R work (State M n) (State V m).
Proof.
  induction work as [|[v y] work IH]; intros E lower reserve heap tag f a c b d g h t u M n V m i R Frame Pair BV Rows Inc Fit Suffix Good.
  - assert (Last : nth_error (cells u) i = None).
    { apply nth_error_None. rewrite cells_length.
      pose proof (f_equal (@length _) Suffix) as Len. rewrite length_skipn, length_terms in Len.
      cbn [length] in Len. lia. }
    exists [],(State M n),(State V m),Continue. split.
    { exists [],heap,tag,f,t,g. split;[now constructor|exact Pair]. }
    rewrite Last.
    split; [exact I|]. split; [repeat constructor|]. split; [exact Last|]. split; [exists 0; reflexivity|].
    split; [intros; exists 0; reflexivity|].
    split; [reflexivity|]. split; [exact BV|]. exists f,g,t. auto.
  - assert (Donor : nth_error (rows u) i = Some (V_index v,wide y)).
    { rewrite <- (Nat.add_0_r i), <- nth_error_skipn. rewrite Suffix. reflexivity. }
    assert (Rest : skipn (S i) (rows u) = enc_terms work).
    { replace (S i) with (1+i) by lia. rewrite <- skipn_skipn, Suffix. reflexivity. }
    destruct (nth_error (cells u) i) as [z|] eqn:C.
    2: { apply nth_error_None in C. rewrite cells_length in C.
         rewrite (proj2 (nth_error_None _ _) C) in Donor. discriminate. }
    destruct Good as [[Iv Y] Good].
    pose (A := charged_policy E reserve f t u).
    destruct (logged_entry E f a c b d g h t u M n V m R i z v y heap lower reserve tag Frame Pair BV Rows Inc Fit C Donor Iv Y)
      as (event & [M' n'] & [V' m'] & how & mid & changes & Time & Run & Replay & Paid).
    pose proof (proj1 (exit_entry E reserve lower heap tag f t u n M V m a c b d h R v y _ _ event how mid changes Paid)) as Exit.
    pose (step := Trial A event).
    assert (Head : forall tail,
      (match tail with
       | [] => True
       | _ => exists n2,
           ends (source_entry E A a z) (State M n) (Returned (State M' n') true) /\
           ends (successor E z) (State M' n')
             (Returned (State M' n2) (RVal (VPtr (option_map at_cell (nth_error (cells u) (S i)))))) /\
           managed E (automatic E reserve) a c b d h u (S i) (State M' n2) (State V' m') tail
       end) ->
      managed E (automatic E reserve) a c b d h u i (State M n) (State V m) (step::tail)).
    { intros tail Tail. exists f,g,t,z. split; [exact Pair|]. split; [exact C|]. split; [reflexivity|].
      destruct tail; [exact I|]. destruct Tail as [k [X [Z W]]].
      exists M',n',k,(State V' m'). auto. }
    destruct how as [| |e].
    + destruct Paid as (Served & tag1 & f' & g' & t' & History & Bound & After & Rows' & Fit').
      pose proof (proj2 (history_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History)) as New.
      pose proof After as [_ [_ [_ [_ [U B _ _]]]]].
      destruct (successor_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M' n' b u _ _ i z U B C)
        as [[[N n2] r| | |] [Next Post]]; try contradiction.
      destruct Post as [Mem [Later ->]]. cbn [memory next] in Mem, Later. subst N.
      destruct (IH E lower reserve mid tag1 f' a c b d g' h t' u M' n2 V' m' (S i) (subtract_row v y R) New
        (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ After Later) Bound Rows'
        (increasing_subtract_row _ _ _ Inc) Fit' Rest Good)
        as (steps & out & check & how & Final & Times & Bounds & Src & Runs & Replays & Result).
      exists (step::steps),out,check,how. split.
      { destruct Final as (actions & full & code & loc & last & gen & Trail & End).
        exists (changes ++ actions),full,code,loc,last,gen. split;[|exact End].
        exact (NextCell E lower reserve u heap tag f t n R v mid tag1 f' t' changes event
          steps actions full code loc last Frame Served History Trail). }
      split; [eapply advance_intervals; [exact Time|exact Later|exact Times]|].
      split; [eapply extend_log; [exact Time|exact Later|exact Bounds]|].
      split; [apply Head; destruct steps; [exact I|exists n2; auto]|].
      split.
      * rewrite C. cbn [option_map source_rows root at_cell].
        eapply completed_chain; [exact Run|]. eapply completed_chain; [exact Next|exact Runs].
      * split; [|exact (extend_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result)].
        intros F Policy. apply Forall_cons_iff in Policy as [Use Tail].
        cbn [checker_rows length]. eapply completed_chain; [exact (Replay F Use)|now apply Replays].
    + exists [step],(State M' n'),(State V' m'),Overflow. split.
      { destruct Paid as (Served & tag1 & f' & g' & t' & History & Bound & After & Error).
        exists (changes ++ []),mid,tag1,f',t',g'. split;[|exact After].
        pose proof (proj2 (history_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History)) as New.
        exact (NextCell E lower reserve u heap tag f t n R v mid tag1 f' t' changes event
          [] [] mid tag1 f' t' Frame Served History (NoWork _ _ _ _ _ _ _ _ New)). }
      split; [eapply advance_intervals; [exact Time|apply Nat.le_refl|exact I]|].
      split; [eapply extend_log; [exact Time|apply Nat.le_refl|repeat constructor]|].
      split; [apply Head; exact I|]. split.
      * rewrite C. cbn [option_map source_rows root at_cell].
        eapply completed_chain; [exact Run|exists 0; reflexivity].
      * split.
        -- intros F Policy. cbn [length checker_rows].
           eapply completed_chain; [exact (Replay F (Forall_inv Policy))|exists 0; reflexivity].
        -- exists [],v,y,work. split; [reflexivity|]. split; [reflexivity|exact Exit].
    + destruct Paid as (NoOps & Unchanged & Keep & Eq & Storage & Miss & j & Ev & Fail & Reason).
      cbn [memory] in Keep. injection Eq as -> ->. subst M'.
      assert (Restored : term_pair E f a c b d g h t u (State M n') (State V (S m))).
      { destruct Pair as [AB [CD [L [[T B X Map] [U _ Y' Right]]]]].
        assert (B' : below n' M) by (eapply below_le;[exact B|rewrite Ev in Time;cbn [advances next] in Time |- *;lia]).
        split;[exact AB|]. split;[exact CD|]. split;[exact L|]. split;constructor;assumption. }
      exists [step],(State M n'),(State V (S m)),(Failed e). split.
      { exists [],heap,tag,f,t,g. split;[|exact Restored]. unfold step. rewrite Ev.
        exact (NoGrant E lower reserve u heap tag f t m j e Frame Fail Reason). }
      split; [eapply advance_intervals; [exact Time|apply Nat.le_refl|exact I]|].
      split; [eapply extend_log; [exact Time|apply Nat.le_refl|repeat constructor]|].
      split; [apply Head; exact I|]. split.
      * rewrite C. cbn [option_map source_rows root at_cell]. eapply interrupted_chain. exact Run.
      * split.
        -- intros F Policy. cbn [length checker_rows]. eapply interrupted_chain. exact (Replay F (Forall_inv Policy)).
        -- exists [],v,y,work. split; [reflexivity|]. split; [reflexivity|].
           split; [exact Storage|]. split; [exact Miss|].
           split; [eapply below_le; [exact BV|cbn; lia]|].
           rewrite Ev in Time. cbn [advances next] in Time.
           exists f,g,t. split.
           ++ exact Restored.
           ++ split; [exact Rows|]. exists [],A,m,j. unfold step. rewrite Ev. repeat split; auto; cbn; lia.
Qed.
