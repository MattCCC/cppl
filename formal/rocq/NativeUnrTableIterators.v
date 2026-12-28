(* Materialize an iterator in a fresh slot, execute the marked member
   and release the slot before the caller resumes. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxSemantics NativeCxxHeap NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSites NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrSpecialSource NativeUnrTableCallbacks
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialCode NativeUnrTableRead.
From CppL Require ResourceCall NativeUnrSource NativeKernelCells NativeCxxLogic NativeKernelOrderedTableRotate.
From CppL Require Import NativeUnrTableQueries.
From CppL Require NativeUnrRun NativeUnrMarks NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,running cmd K own h)) : NativeUnrBufferEndpoint.point).

Definition iterator_result (id : positive) t index node :=
  match id with
  | 123%positive => HLoc (Slot (NativeCxxValue.member (at_cell node) s_row))
  | 124%positive => HVal (VPtr (Some (NativeCxxValue.member (at_cell node) s_row)))
  | _ => HVal (NativeUnrTableTree.iterator (nth_error (cells t) (S index)))
  end.

Lemma iterator_text : forall E id T B m op j cq gq t index node M c,
  let h := HStore (State [] c) (State M c) (State B m) op j in
  let it := NativeUnrTableTree.iterator (Some node) in
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  NativeCxxLogic.below m B -> table_in B cq gq t -> nth_error (cells t) index = Some node ->
  NativeUnrTableLogic.reach E kernel_special (TRunning (cursor_call T id m) [] (placed it h))
    (fun ns y => ns = [] /\ exists d,
      y = lands TReturn [] (HStore (State [] c) (State M d) (State B (S m)) op j)
                          (Normal (iterator_result id t index node))).
Proof.
  intros * Id Low (_ & Nodes & Unique & _) Here.
  assert (Get : lookup m (memory (blocks (placed it h))) = Some (Cell 0 it)).
  { unfold placed,h. cbn [blocks next memory lookup]. now rewrite Nat.eqb_refl. }
  assert (Drop : NativeUnrTableMachine.dropped m (placed it h) =
     Some (HStore (State [] c) (State M c) (State B (S m)) op j)).
  { unfold NativeUnrTableMachine.dropped,placed,h.
    cbn [blocks memory remove_cell next]. rewrite Nat.eqb_refl. reflexivity. }
  destruct Id as [-> | [-> | ->]]; unfold cursor_call.
  - eapply table_called; [reflexivity|apply enters_123|exact (deref_does E false T _ m 0 node Get)|].
    intros ns final r (-> & -> & ->). eapply reach_drop; [exact Drop|].
    apply NativeUnrTableLogic.reach_here. split; [reflexivity|exists c; reflexivity].
  - eapply table_called; [reflexivity|apply enters_124|exact (arrow_does E false T _ m 0 node Get)|].
    intros ns final r (-> & -> & ->). eapply reach_drop; [exact Drop|].
    apply NativeUnrTableLogic.reach_here. split; [reflexivity|exists c; reflexivity].
  - pose proof (NativeKernelOrderedTableRotate.nodes_in_cons _ _ _ _ (Cell 0 it) Nodes Low) as More.
    pose proof (proj2 (proj1 (NoDup_cons_iff _ _) Unique)) as Distinct.
    eapply table_called; [reflexivity|apply enters_125|
      exact (next_does E false T _ _ _ _ _ _ _ m 0 t index node Get More Distinct Here)|].
    intros ns final r (-> & -> & d & Bound & ->).
    cbn [update Pos.eqb placed h blocks memory next]. rewrite ?Nat.eqb_refl.
    eapply reach_load; [cbn [spot_fetch memory blocks]; exact (NativeCxxLogic.fetch_here _ _ _ [] _)| |].
    + destruct (nth_error _ _); reflexivity.
    + eapply reach_drop.
      * unfold NativeUnrTableMachine.dropped. cbn [blocks memory remove_cell]. rewrite Nat.eqb_refl. reflexivity.
      * apply NativeUnrTableLogic.reach_here. split; [reflexivity|exists d; reflexivity].
Qed.

Definition iterator_arg (id : positive) x q index :=
  if Pos.eqb id 124 then RLoc x else RVal (VIter q index).

Definition iterator_reply (id : positive) q index :=
  if Pos.eqb id 125 then RVal (VIter q (S index)) else RLoc (NativeUnrSource.row_at q index).

Definition waiting_iterator id x p cq g t index A k K own h :=
  Waiting (NativeUnrBufferHost.Pending id [iterator_arg id x (stamped g p) index] k K own h)
    p cq g (List.length (cells t)) (Some A).

Lemma dispatch_iterator : forall E sigma T rs p cq A B m op j g id k K own h M c t gq index node x,
  let q := stamped g p in let arg := iterator_arg id x q index in
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  table_in B cq gq t -> nth_error (cells t) index = Some node ->
  (id = 124%positive -> fetch M x = Some (VIter q index)) ->
  view NativeUnrBufferSource.kernel_anatomy own h = State M c ->
  dispatch_site (Site p cq A (State B m) op j) (E,(sigma,running (Invoke id [arg] k) K own h)) =
    Some (waiting_iterator id x p cq g t index A k K own h,
      TRunning (iterator_member T id node) [] (HStore (State [] c) (State M c) (State B m) op j)).
Proof.
  intros * Id Size Mp Table Here ReadIt View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  cbn [memory] in Read,CellAt. destruct T as [kt vt ord]. unfold arg,iterator_arg. destruct Id as [-> | [-> | ->]].
  all: unfold dispatch_site; cbn [snd Pos.eqb]; unfold iterator_site;
    cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held slot receiver node_store memory];
    rewrite View; cbn [memory]; try rewrite (ReadIt eq_refl).
  all: rewrite CellAt,Read,(read_table_exact _ _ _ _ Table);
    cbn [map_value i_order i_key i_value generation]; unfold q;
    rewrite NativeKernelCells.same_place_refl,Here,Size; reflexivity.
Qed.

Lemma iterator_back : forall E sigma id x p cq g t index node A k K own h B m op j M c gq,
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  table_in B cq gq t -> nth_error (cells t) index = Some node ->
  receive_site E sigma (waiting_iterator id x p cq g t index A k K own h)
    (exit_state (HStore (State [] c) M (State B (S m)) op j) (Normal (iterator_result id t index node))) =
    Some (Site p cq A (State B (S m)) op j,
      response_point E sigma own (at_clock h c) k K (Normal (iterator_reply id (stamped g p) index)) 0).
Proof.
  intros * Id Table Here.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  cbn [receive_site exit_state]. unfold resume_site. cbn [read_end waiting_iterator saved_call
      NativeUnrBufferHost.p_index header blocks memory].
  rewrite (read_table_exact _ _ _ _ Table).
  destruct Id as [-> | [-> | ->]]; cbn [iterator_result NativeCxxValue.member at_cell root version NativeCxxValue.path
     Pos.eqb orb app].
  1,2: rewrite (ResourceCall.index_of_nth _ _ _ Unique Here); reflexivity.
  assert (Range : S index <= List.length (cells t)) by
    (apply (proj1 (nth_error_Some _ _)); rewrite Here; discriminate).
  rewrite (read_iterator_exact t (stamped g p) _ _ Unique (HandedIterator _ _ _ Range)). reflexivity.
Qed.

Lemma scheduled_iterator : forall i u sigma T rs g p M c id x index,
  let q := stamped g p in let arg := iterator_arg id x q index in
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  map_at T rs g (State M c) p ->
  (id = 124%positive -> fetch M x = Some (VIter q index)) ->
  carries i u sigma (Running (run_entry id [arg]) [] (State M c)) []
    (sigma,Stopped (Returned (State M c) (iterator_reply id q index))).
Proof.
  intros * Id Map Read. destruct Id as [-> | [-> | ->]].
  - assert (Mark : NativeUnrMarks.table_at NativeUnrRun.kernel_marks 123 =
        Some NativeUnrMarks.Reads) by (vm_compute; reflexivity).
    rewrite (NativeUnrRun.kernel_tabled _ _ _ Mark).
    eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
  - assert (Mark : NativeUnrMarks.table_at NativeUnrRun.kernel_marks 124 =
        Some NativeUnrMarks.Follows) by (vm_compute; reflexivity).
    rewrite (NativeUnrRun.kernel_tabled _ _ _ Mark).
    specialize (Read eq_refl).
    change (carries i u sigma
      (Running (NativeUnrSource.arrow (arrows kernel_tables) (RLoc x) Return) [] (State M c)) []
      (sigma,Stopped (Returned (State M c) (RLoc (NativeUnrSource.row_at q index))))).
    do 2 (eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|];
      [cbn [NativeUnrSource.arrow pointee read load sequel step NativeUnrMachine.perform memory];
       rewrite Read; reflexivity|]).
    pose proof (map_stamped _ _ _ _ _ Map) as Stamp.
    pose proof (map_fetch _ _ _ _ _ Stamp) as At.
    destruct (map_current _ _ _ _ _ Stamp) as (cell & Look & Cur & Gen).
    eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
    + cbn [load sequel step NativeUnrMachine.perform]. unfold q. rewrite At. reflexivity.
    + eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
      * cbn [map_value part sequel done step NativeUnrMachine.perform]. unfold q.
        rewrite Look,Cur. reflexivity.
      * rewrite Gen,(row_extended _ _ _ _ _ index Stamp).
        eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
  - assert (Mark : NativeUnrMarks.table_at NativeUnrRun.kernel_marks 125 =
        Some NativeUnrMarks.Advances) by (vm_compute; reflexivity).
    rewrite (NativeUnrRun.kernel_tabled _ _ _ Mark).
    eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Theorem iterator_segment : forall i u sigma T rs g p M c id t cq gq A B m op j k K own h x index node,
  let s := Site p cq A (State B m) op j in
  let q := stamped g p in let arg := iterator_arg id x q index in
  let cmd := Invoke id [arg] k in
  let start := (sigma,Running cmd K (State M c)) in
  let r := Normal (iterator_reply id q index) in
  let finish := (sigma,ends k K (State M c) r) in
  let after := response_point (actual i) sigma own (at_clock h c) k K r 0 in
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  NativeCxxLogic.below m B -> table_in B cq gq t -> nth_error (cells t) index = Some node ->
  (id = 124%positive -> fetch M x = Some (VIter q index)) ->
  NativeUnrBufferEndpoint.client_at i (at_host i sigma own h cmd K) start ->
  exists fs es,
    walk segment event segment_step (AtSite s (at_host i sigma own h cmd K)) fs (AtClient (Site p cq A (State B (S m)) op j) after) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    NativeUnrBufferEndpoint.client_at i after finish.
Proof.
  intros * Id Size Map Low Table Here Read At.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  destruct (scheduled_iterator i u sigma T rs g p M c id x index Id Map Read) as (es & Run & Cost).
  destruct (scheduled_invocation i u sigma id [arg] (State M c) es sigma (State M c) r Run k K)
    as [Through Restore].
  destruct (iterator_text (actual i) id T B m op j cq gq t index node M c Id Low Table Here)
    as (fs & ns & y & Steps & Defined & -> & d & ->).
  exists (Action Construct :: fs ++ [exit_event (Normal (iterator_result id t index node))]),(Action Control :: es).
  split.
  - set (base := if Pos.eqb id 124 then x else q).
    eapply after_launch with (ctx := Context (root base) t M base base g).
    + unfold launch_site,s,cmd,arg,q. rewrite (dispatch_iterator (actual i) sigma T rs p cq A B m op j g id k K own h M c
          t gq index node x Id Size Map Table Here Read View). reflexivity.
    + unfold s,context_at,waiting_iterator,iterator_arg,base,q.
      cbn [node_store slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
           NativeUnrBufferHost.p_held].
      rewrite (read_table_exact _ _ _ _ Table), View.
      destruct (Pos.eqb id 124); reflexivity.
    + exact (runs_table_text _ _ _ _ _ Steps _ c sigma).
    + exact (iterator_back (actual i) sigma id x p cq g t index node A k K own h B m op j (State M d) c gq Id Table Here).
  - split; [constructor; [exact I|apply Forall_app; split; [exact Defined|constructor; [exact I|constructor]]]|].
    split.
    + exact (eq_trans (exit_requests fs (Normal (iterator_result id t index node)) 0)
        (truns_questions _ _ _ _ _ _ Steps)).
    + split; [exact Cost|]. split; [exact Through|].
      exact (read_back _ _ _ _ _ _ _ _ _ _ _ _ _ At (le_n c) Restore).
Qed.
