(* Every range marked by the source loads the map once, then uses
   begin and end. The continuation of a dereference advances only
   for the two controls that iterate. *)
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
From CppL Require Import NativeUnrTableIterators NativeUnrTableBirth NativeUnrTableRegistrationConstrain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,running cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation row_iter q j := (RVal (VIter q j)).
Local Abbreviation range_loop := (NativeUnrSource.turns_over 123 125).

(* Concatenation records the actual walks and retains their events.
   The table and caller invariants are supplied at the member boundaries. *)
Local Abbreviation point := NativeUnrBufferEndpoint.point.
Inductive physical_path : point -> list event -> point -> Prop :=
| physical_client : forall p es q,
    walk point event non_table_step p es q -> physical_path p es q
| physical_member : forall s p es s' q,
    walk segment event segment_step (AtSite s p) es (AtClient s' q) -> physical_path p es q
| physical_join : forall p es q fs r,
    physical_path p es q -> physical_path q fs r -> physical_path p (es ++ fs) r.

Definition turn_cont q index n remaining body (ret : control -> command) (ctl : control) :=
  (match ctl with
   | CBreak => done CNext
   | CReturn r => done (CReturn r)
   | CNext | CContinue => it <- NativeUnrSource.call 125 [row_iter q index] ;
       range_loop remaining it (row_iter q n) body
   end)%prog ret.

Lemma caller_clock : forall i sigma own h cmd K M c,
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M c)) -> at_clock h c = h.
Proof.
  intros * ((_ & Seen) & _). cbn [snd] in Seen.
  assert (View : NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h = State M c)
    by (inversion Seen; reflexivity).
  assert (Eq : next (client h) = c) by (rewrite <- (NativeUnrBufferHost.view_next own h),View; reflexivity).
  rewrite <- Eq. destruct h as [[C d] A B op j]. reflexivity.
Qed.

Theorem range_read : forall i u A sigma own h K M c T rs g p B m op part cq gq t index node remaining body ret,
  let q := stamped g p in let n := List.length rs in
  let cmd := range_loop (S remaining) (row_iter q index) (row_iter q n) body ret in
  let run := body (NativeUnrSource.row_at q index) (turn_cont q index n remaining body ret) in
  let start := (sigma,Running cmd K (State M c)) in
  let finish := (sigma,Running run K (State M c)) in
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  NativeCxxLogic.below m B -> table_in B cq gq t -> nth_error (cells t) index = Some node ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists fs es,
    walk segment event segment_step (AtSite (Site p cq A (State B m) op part) (at_host i sigma own h cmd K))
      fs (AtClient (Site p cq A (State B (S m)) op part) (at_host i sigma own h run K)) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    client_at i (at_host i sigma own h run K) finish.
Proof.
  intros * Size Map Small Table Here At.
  pose proof (caller_clock _ _ _ _ _ _ _ _ At) as Same.
  assert (Before : (index =? n) = false).
  { apply Nat.eqb_neq. unfold n. rewrite Size. assert (index < List.length (cells t))
      by (apply nth_error_Some; rewrite Here; discriminate). lia. }
  set (resume := fun x => (match x with
     | RLoc l => body l
     | _ => fault Control end) (turn_cont q index n remaining body ret)).
  assert (Eq : cmd = Invoke 123 [row_iter q index] resume).
  { unfold cmd. cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot]. rewrite Before. reflexivity. }
  unfold start in *. rewrite Eq in At |- *.
  pose proof (iterator_segment i u sigma T rs g p M c 123 t cq gq A B m op part resume K own h p index node
    (or_introl eq_refl) Size Map Small Table Here ltac:(discriminate) At) as Steps.
  rewrite Same in Steps. exact Steps.
Qed.

Theorem range_continue : forall i u A sigma own h K M c T rs g p B m op part cq gq t index node remaining body ret ctl,
  let q := stamped g p in let n := List.length rs in
  let cmd := turn_cont q index n remaining body ret ctl in
  let run := range_loop remaining (row_iter q (S index)) (row_iter q n) body ret in
  let start := (sigma,Running cmd K (State M c)) in
  let finish := (sigma,Running run K (State M c)) in
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  NativeCxxLogic.below m B -> table_in B cq gq t -> nth_error (cells t) index = Some node ->
  ctl = CNext \/ ctl = CContinue ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists fs es,
    walk segment event segment_step (AtSite (Site p cq A (State B m) op part) (at_host i sigma own h cmd K))
      fs (AtClient (Site p cq A (State B (S m)) op part) (at_host i sigma own h run K)) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    client_at i (at_host i sigma own h run K) finish.
Proof.
  intros * Size Map Small Table Here More At.
  pose proof (caller_clock _ _ _ _ _ _ _ _ At) as Same.
  set (resume := fun it => range_loop remaining it (row_iter q n) body ret).
  assert (Eq : cmd = Invoke 125 [row_iter q index] resume).
  { unfold cmd. destruct More as [-> | ->]; reflexivity. }
  unfold start in *. rewrite Eq in At |- *.
  pose proof (iterator_segment i u sigma T rs g p M c 125 t cq gq A B m op part resume K own h p index node
    (or_intror (or_intror eq_refl)) Size Map Small Table Here ltac:(discriminate) At) as Steps.
  rewrite Same in Steps. exact Steps.
Qed.

Lemma loaded_map : forall i sigma own h K M c T rs g p k,
  let cmd := Load p k in let ready := k (map_value T rs) in
  map_at T rs g (State M c) p ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M c)) ->
  non_table_step (at_host i sigma own h cmd K) =
    Some (Action Access, at_host i sigma own h ready K) /\
  (forall a, stepping i a (sigma,Running cmd K (State M c)) =
    Some (Action Access,(sigma,Running ready K (State M c)))) /\
  client_at i (at_host i sigma own h ready K) (sigma,Running ready K (State M c)).
Proof.
  intros * Map At. pose proof (map_fetch _ _ _ _ _ Map) as Read.
  assert (Plain : ordinary cmd K (State M c)).
  { split; [reflexivity|]. intros held Tags. split; [exact I|].
    exact (reads_value _ _ _ _ Tags Read ltac:(intros; discriminate)). }
  assert (Fixed : fixed cmd K (State M c) (Action Access) ready K (State M c)).
  { intros E pick. unfold cmd. cbn [NativeUnrMachine.step NativeUnrMachine.perform]. rewrite Read. reflexivity. }
  destruct (host_head _ _ _ _ _ _ _ _ _ _ _ Plain Fixed At) as (h' & Step & Rest).
  assert (h' = h).
  { apply non_table_step_exact in Step as [_ Step].
    unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace,cmd in Step.
    cbn [fst snd NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform] in Step.
    destruct (NativeUnrBufferHost.whole own p); [discriminate|].
    destruct (resolve _ own h p) as [l|]; [|discriminate].
    destruct (spot_fetch h l) as [v|]; [|discriminate].
    destruct v; try discriminate; now injection Step. }
  subst h'. exact (conj Step Rest).
Qed.

Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Definition subscript (p : point) :=
  match snd (snd p) with
  | running (Invoke 138 _ _) _ _ _ => true
  | _ => false end.

Theorem range_begin : forall i u (A : state) sigma own h K M c T rs g p B (m op part : nat) cq gq t sc e body ret,
  let q := stamped g p in let n := List.length rs in
  let cmd := NativeUnrSource.range_from NativeUnrRun.kernel_marks sc e (RLoc p) body ret in
  let run := range_loop n (row_iter q 0) (row_iter q n) body ret in
  let start := (sigma,Running cmd K (State M c)) in
  let finish := (sigma,Running run K (State M c)) in
  NativeUnrMarks.table_here NativeUnrRun.kernel_marks sc e = true ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  table_in B cq gq t ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists fs es,
    let s := Site p cq A (State B m) op part in
    physical_path (at_host i sigma own h cmd K) fs (at_host i sigma own h run K) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    client_at i (at_host i sigma own h run K) finish /\
    exists first past begin_events end_events,
      fs = Action Access :: begin_events ++ end_events /\
      non_table_step (at_host i sigma own h cmd K) = Some (Action Access,first) /\
      walk segment event segment_step (AtSite s first) begin_events (AtClient s past) /\
      walk segment event segment_step (AtSite s past) end_events (AtClient s (at_host i sigma own h run K)) /\
      subscript first = false /\ subscript past = false.
Proof.
  intros i u A sigma own h K M c T rs g p B m op part cq gq t sc e body ret q n cmd run start finish
    Here Size Map Table At.
  pose proof (caller_clock _ _ _ _ _ _ _ _ At) as Same.
  destruct range_marks as (_ & _ & First & Past & Star & Next).
  set (k := fun it => Invoke 134 [RLoc p] (fun last => range_loop n it last body ret)).
  set (beg := Invoke 133 [RLoc p] k).
  assert (Head : non_table_step (at_host i sigma own h cmd K) =
      Some (Action Access, at_host i sigma own h beg K) /\
    (forall a, stepping i a start = Some (Action Access,(sigma,Running beg K (State M c)))) /\
    client_at i (at_host i sigma own h beg K) (sigma,Running beg K (State M c))).
  { unfold start,cmd,NativeUnrSource.range_from in At |- *. rewrite Here,First,Past,Star,Next in At |- *.
    cbn [sequel load] in At |- *. exact (loaded_map _ _ _ _ _ _ _ _ _ _ _ _ Map At). }
  destruct Head as (Host & Source & Ready).
  destruct (query_segment i u sigma T rs g p M c 133 t cq gq A B m op part k K own h
    (or_intror (or_introl eq_refl)) Size Map Table Ready)
    as (fs & es & Begin & Clean & Free & Empty & ToPast & End).
  rewrite Same in Begin,End.
  set (last := fun it => range_loop n (row_iter q 0) it body ret).
  destruct (query_segment i u sigma T rs g p M c 134 t cq gq A B m op part last K own h
    (or_intror (or_intror eq_refl)) Size Map Table End)
    as (gs & ds & Stop & Clear & No & Free' & ToBody & Back).
  assert (EndIt : query_result 134 t g p = row_iter q n).
  { unfold query_result,n. rewrite Size. reflexivity. }
  rewrite Same,EndIt in Stop,Back. rewrite EndIt in ToBody.
  exists (Action Access :: fs ++ gs),(Action Access :: es ++ ds). split.
  - eapply physical_join with (es := [Action Access]).
    + apply physical_client. econstructor; [exact Host|constructor].
    + eapply physical_join; [exact (physical_member _ _ _ _ _ Begin)|exact (physical_member _ _ _ _ _ Stop)].
  - split; [constructor; [exact I|apply Forall_app; now split]|].
    split; [change (requests (fs ++ gs) = []); unfold requests in *; rewrite flat_map_app,Free,No; reflexivity|].
    split; [change (requests (es ++ ds) = []); unfold requests in *; rewrite flat_map_app,Empty,Free'; reflexivity|].
    split.
    + apply keep_course; [|intros [Bad|Bad]; discriminate].
      econstructor; [exact (Source _)|]. eapply course_app; [exact (proj1 ToPast)|exact (proj1 ToBody)].
    + split; [exact Back|]. do 2 eexists. exists fs,gs.
      split; [reflexivity|]. split; [exact Host|]. split; [exact Begin|].
      split; [exact Stop|now split].
Qed.

Lemma range_stop : forall q index n remaining body ret r,
  turn_cont q index n remaining body ret CBreak = ret CNext /\
  turn_cont q index n remaining body ret (CReturn r) = ret (CReturn r) /\
  range_loop remaining (row_iter q n) (row_iter q n) body ret = ret CNext.
Proof.
  intros. split; [reflexivity|]. split; [reflexivity|].
  destruct remaining; cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot]; rewrite Nat.eqb_refl; reflexivity.
Qed.
