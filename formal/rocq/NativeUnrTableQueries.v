(* OrderedTable::empty, begin and end do not call the comparator or
   allocate nodes. Their local iterators run through the same member
   machine as find, including the constructor of const_iterator. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxSemantics NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSites NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrSpecialSource NativeUnrTableCallbacks
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialCode NativeUnrTableRead NativeUnrTableRegistrationConstrain.
From CppL Require NativeUnrBufferJoin NativeUnrSource NativeKernelCells.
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

Definition query_result (id : positive) t g p :=
  let n := List.length (cells t) in
  if Pos.eqb id 132 then RVal (VBool (Nat.eqb n 0))
  else RVal (VIter (stamped g p) (if Pos.eqb id 133 then 0 else n)).

Definition waiting_query id p cq g t A k K own h :=
  Waiting (NativeUnrBufferHost.Pending id [RLoc p] k K own h)
    p cq g (List.length (cells t)) (Some A).

Lemma dispatch_query : forall E sigma T rs p cq A B op j g id k K own h M c t,
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  view NativeUnrBufferSource.kernel_anatomy own h = State M c ->
  dispatch_site (Site p cq A B op j) (E,(sigma,running (Invoke id [RLoc p] k) K own h)) =
    Some (waiting_query id p cq g t A k K own h,
      TRunning (TCall false T id [HLoc (Slot (at_cell cq))] TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Id Size Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  destruct T as [kt vt ord]. destruct Id as [-> | [-> | ->]];
    unfold dispatch_site; cbn [snd]; unfold query_site; rewrite View,CellAt,Read;
    cbn [map_value i_order i_key i_value receiver]; rewrite NativeKernelCells.same_place_refl, Size;
    unfold borrow_args; cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]; rewrite View; reflexivity.
Qed.

Definition query_value (id : positive) t :=
  if Pos.eqb id 132 then HVal (VBool (Nat.eqb (List.length (cells t)) 0))
  else HVal (NativeUnrTableTree.iterator
      (nth_error (cells t) (if Pos.eqb id 133 then 0 else List.length (cells t)))).

Lemma query_text : forall E id T B m op j cq gq t M c,
  let h := HStore (State [] c) (State M c) (State B m) op j in
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  table_in B cq gq t ->
  NativeUnrTableLogic.reach E kernel_special (TRunning (TCall false T id [HLoc (Slot (at_cell cq))] TReturn) [] h)
    (fun ns y => ns = [] /\ exists h', aged h h' /\ y = lands TReturn [] h' (Normal (query_value id t))).
Proof.
  intros * [-> | [-> | ->]] (Header & Nodes & _).
  - eapply table_called; [reflexivity|apply enters_132|exact (empty_does E false T h cq gq t Header)|].
    intros ns h' r (-> & -> & ->). apply NativeUnrTableLogic.reach_here. split; [reflexivity|].
    exists h. split; [apply aged_refl|].
    unfold query_value. destruct t; [reflexivity|]. cbn [Pos.eqb cells]. rewrite length_app. cbn [List.length].
    rewrite Nat.add_succ_r. reflexivity.
  - eapply table_called; [reflexivity|apply enters_133|
      exact (begin_does E false T _ _ _ _ _ _ _ cq gq t Header Nodes)|].
    intros ns h' r (-> & Age & ->). apply NativeUnrTableLogic.reach_here. split; [reflexivity|].
    exists h'. split; [exact Age|]. rewrite leftmost_first. reflexivity.
  - eapply table_called; [reflexivity|apply enters_134|exact (end_does E false T _ _ _ _ _ _ _)|].
    intros ns h' r (-> & Age & ->). apply NativeUnrTableLogic.reach_here. split; [reflexivity|].
    exists h'. split; [exact Age|]. unfold query_value. cbn [Pos.eqb].
    rewrite (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)). reflexivity.
Qed.

Lemma query_back : forall E sigma id p cq g t A k K own h B m op j M c gq,
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  table_in B cq gq t ->
  receive_site E sigma (waiting_query id p cq g t A k K own h)
    (exit_state (HStore (State [] c) M (State B m) op j) (Normal (query_value id t))) =
    Some (Site p cq A (State B m) op j,
      response_point E sigma own (at_clock h c) k K (Normal (query_result id t g p)) 0).
Proof.
  intros * Id Table.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  cbn [receive_site exit_state]. unfold resume_site. cbn [read_end waiting_query saved_call
      NativeUnrBufferHost.p_index header blocks memory].
  rewrite (read_table_exact _ _ _ _ Table).
  destruct Id as [-> | [-> | ->]]; [reflexivity| |].
  all: unfold query_value,query_result; cbn [Pos.eqb].
  - rewrite (read_iterator_exact t (stamped g p) 0 _ Unique
      (HandedIterator _ _ _ (Nat.le_0_l _))). reflexivity.
  - rewrite (read_iterator_exact t (stamped g p) _ _ Unique
      (HandedIterator _ _ _ (le_n _))). reflexivity.
Qed.

Local Ltac open_query mark :=
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ mark));
  unfold NativeUnrSource.table_program; change (NativeUnrSource.forms []) with (@nil bool);
  rewrite mark,Pos.eqb_refl.

Lemma scheduled_query : forall i u sigma T rs g p M c id t,
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  carries i u sigma (Running (run_entry id [RLoc p]) [] (State M c)) []
    (sigma,Stopped (Returned (State M c) (query_result id t g p))).
Proof.
  intros * Id Size Map.
  pose proof (map_fetch _ _ _ _ _ Map) as Read.
  destruct (map_current _ _ _ _ _ Map) as (cl & Look & Cur & Gen).
  assert (Empty : NativeUnrMarks.table_entry NativeUnrRun.kernel_marks (NativeUnrMarks.Calls "empty") [] =
    Some 132%positive) by (vm_compute; reflexivity).
  pose proof (proj1 (proj2 (proj2 range_marks))) as BeginMark.
  pose proof (proj1 (proj2 (proj2 (proj2 range_marks)))) as EndMark.
  destruct Id as [-> | [-> | ->]].
  1: open_query Empty.
  2: open_query BeginMark.
  3: open_query EndMark.
  1: change (carries i u sigma (Running (call_method kernel_layout MEmpty (RLoc p) [] Return) [] (State M c)) []
      (sigma,Stopped (Returned (State M c) (query_result 132 t g p)))).
  2: change (carries i u sigma (Running (call_method kernel_layout MBegin (RLoc p) [] Return) [] (State M c)) []
      (sigma,Stopped (Returned (State M c) (query_result 133 t g p)))).
  3: change (carries i u sigma (Running (call_method kernel_layout MEnd (RLoc p) [] Return) [] (State M c)) []
      (sigma,Stopped (Returned (State M c) (query_result 134 t g p)))).
  all: eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  all: try solve [cbn [call_method located read load sequel step NativeUnrMachine.perform]; rewrite Read; reflexivity].
  1: { unfold query_result. rewrite <- Size. eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here]. }
  all: eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  all: try solve [cbn [map_value given size_of NativeUnrLibrary.iterator anchor sequel done step NativeUnrMachine.perform];
                  rewrite Look,Cur; reflexivity].
  all: destruct Map as (_ & _ & [Ver|Ver] & _);
       unfold query_result; rewrite Gen,Ver,<-Size.
  all: eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Lemma read_back : forall i sigma own h id args k K M c d r tau,
  let start := (sigma,Running (Invoke id args k) K (State M c)) in
  let target := (tau,ends k K (State M d) r) in
  client_at i (at_host i sigma own h (Invoke id args k) K) start -> c <= d ->
  (forall held G, NativeUnrBufferJoin.led i G start -> NativeUnrBufferEndpoint.accounts held G ->
    exists H, NativeUnrBufferJoin.led i H target /\ NativeUnrBufferEndpoint.accounts held H) ->
  client_at i (response_point (actual i) tau own (at_clock h d) k K r 0) target.
Proof.
  intros * At Later Restore.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (Tidy & View & Tags & G & Led & Accounts).
  destruct (digits_preserve h (d-c)) as (_ & End & Last).
  specialize (End (actual i) own Tidy). specialize (Last own).
  rewrite digits_store in End, Last. rewrite View in Last.
  assert (Clock : next (client h) + (d-c) = d).
  { rewrite <- (NativeUnrBufferHost.view_next own h), View. cbn [next]. lia. }
  rewrite Clock in End, Last. cbn [memory] in Last.
  exact (returning _ _ _ _ _ _ _ _ _ End Last Tags (Restore own G Led Accounts)).
Qed.

Theorem query_segment : forall i u sigma T rs g p M c id t cq gq A B m op j k K own h,
  let s := Site p cq A (State B m) op j in
  let cmd := Invoke id [RLoc p] k in
  let start := (sigma,Running cmd K (State M c)) in
  let r := Normal (query_result id t g p) in
  let finish := (sigma,ends k K (State M c) r) in
  let after := response_point (actual i) sigma own (at_clock h c) k K r 0 in
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  table_in B cq gq t ->
  NativeUnrBufferEndpoint.client_at i (at_host i sigma own h cmd K) start ->
  exists fs es,
    walk segment event segment_step (AtSite s (at_host i sigma own h cmd K)) fs (AtClient s after) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    NativeUnrBufferEndpoint.client_at i after finish.
Proof.
  intros * Id Size Map Table At.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  destruct (scheduled_query i u sigma T rs g p M c id t Id Size Map) as (es & Run & Cost).
  destruct (scheduled_invocation i u sigma id [RLoc p] (State M c) es sigma (State M c) r Run k K)
    as [Through Restore].
  destruct (query_text (actual i) id T B m op j cq gq t M c Id Table)
    as (fs & ns & y & Steps & Defined & -> & full & Age & ->).
  destruct (aged_inv _ _ _ _ _ _ _ Age) as (f & _ & ->).
  exists (fs ++ [exit_event (Normal (query_value id t))]),(Action Control :: es).
  split.
  - eapply member_complete.
    + exact (dispatch_query (actual i) sigma T rs p cq A (State B m) op j g id k K own h M c t Id Size Map View).
    + unfold s,context_at,waiting_query.
      cbn [node_store slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
           NativeUnrBufferHost.p_held].
      rewrite (read_table_exact _ _ _ _ Table), View. reflexivity.
    + exact (runs_table_text _ _ _ _ _ Steps _ c sigma).
    + exact (query_back (actual i) sigma id p cq g t A k K own h B m op j (State M f) c gq Id Table).
  - split; [apply Forall_app; split; [exact Defined|constructor; [exact I|constructor]]|].
    split.
    + exact (eq_trans (exit_requests fs (Normal (query_value id t)) 0)
        (truns_questions _ _ _ _ _ _ Steps)).
    + split; [exact Cost|]. split; [exact Through|].
      exact (read_back _ _ _ _ _ _ _ _ _ _ _ _ _ At (le_n c) Restore).
Qed.
