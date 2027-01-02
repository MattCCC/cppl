From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require Import NativeUnrTableChecking NativeUnrTableRevisit NativeUnrTableBufferFrame.
From CppL Require NativeUnrTableBuilder NativeUnrOpaque NativeUnrBufferAgreement NativeUnrTableLoanGuard.
From CppL Require Import NativeUnrTableChangedStep.
From CppL Require Import NativeUnrTableLastCache.
From CppL Require NativeKernelOrderedTableCopy NativeUnrTableSubtractText.
From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableRowAccess NativeUnrTableSumRequest
  NativeUnrTableSumCalls NativeUnrTableRequests NativeUnrTableSorted NativeUnrTableRangeSteps
  NativeUnrTableClientPath NativeUnrTableBirth NativeUnrTableLogic NativeUnrTableBuildTruthEntry
  NativeUnrTableBuildTruthLiteral NativeUnrTableFinishText NativeUnrTableFinishInvocation
  NativeUnrTableSubtractReference NativeUnrTableRegistrationConstrain NativeUnrTablePathStep NativeUnrTableSearch
  NativeUnrTableScaleText NativeUnrTableSubtractText NativeUnrTableArguments NativeUnrLibrary NativeCxxSyntax
  NativeUnrTableBuilderFrame NativeUnrTableBuildFacts.
From CppL Require NativeUnrTableCacheTag NativeUnrBufferEndpoint NativeUnrBufferHost.
From CppL Require Import NativeUnrTableRecorded NativeUnrTableQueries NativeUnrTablePathRanges
  NativeUnrTableBuildConstrain NativeUnrTableBuildBoundsReturn NativeUnrTableBuildSameSign
  NativeUnrTableBuildEither NativeUnrTableBuildLiteral NativeUnrTableRegistrationBound
  NativeUnrTablePathConvertText NativeUnrTablePathReturn NativeUnrTableSearch
  NativeUnrTableCacheMiss NativeUnrTableInitialBuilder NativeUnrTableExpressionFrame.
Import BodySteps ListNotations.

Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Definition previous_write i init (es : list event) :=
  exists prefix entry e rest tau own h K id args k,
    let cmd := Invoke id args k in let p := at_host i tau own h cmd K in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix entry /\
    calling (snd entry) = Some p /\ mutates cmd = true.

Lemma write_prefix : forall i init pre tail,
  previous_write i init pre -> previous_write i init (pre ++ tail).
Proof.
  intros * (fs & x & e & post & tau & own & h & K & id & args & k & -> & Prior).
  exists fs,x,e,(post ++ tail),tau,own,h,K,id,args,k. split;[now rewrite <- app_assoc|exact Prior].
Qed.

(* A completed reader restores the entire table store. No detached
   nonempty tree can predate the first mutating member. *)
Lemma reads_from_launch : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall es z p, runs (initial i init) es z -> List.length es <= n -> at_client z p ->
  previous_write i init es \/ (empty_tables (fst (fst z)) /\ exists site, snd z = (A.outside false site p,0)).
Proof.
  intros * Ready Ow Fit Earlier Prior es. remember (List.length es) as m.
  revert es Heqm. induction m as [m IH] using lt_wf_ind.
  intros es Len z p Run Bound Target. subst m.
  assert (Clean : forall x first front site rest,
      es = front ++ rest -> runs (initial i init) front x -> runs x rest z ->
      snd x = (A.outside false site first,0) -> empty_tables (fst (fst x)) ->
      copying (fst x) (snd x) = None -> before_dispatch x rest ->
      empty_tables (fst (fst z)) /\ exists site, snd z = (A.outside false site p,0)).
  { intros * Cut Pre Tail Place Empty Idle Quiet.
    split.
    - exact (proj1 (no_tables_yet _ _ _ Ready Ow Fit Earlier Prior _ _ _ Tail front site first
        Pre ltac:(now rewrite <- length_app,<- Cut) Place Quiet Empty Idle)).
    - destruct (unarmed_prefix _ _ _ Tail _ _ Place Quiet) as (last & _ & End).
      destruct Target as (other & At). rewrite End in At.
      change (AtClient site last = AtClient other p) in At. injection At as -> ->. now exists other. }
  destruct (last_request _ _ _ Run) as [Quiet|(pre & [u v] & old & e & w & tail & Parts & Start & Call & Step & Rest & Quiet)].
  { right. exact (Clean (initial i init) (B.initial i init) [] (Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0)
      es eq_refl (Stay _ _ _ _) Run eq_refl (conj (Forall_nil _) eq_refl) eq_refl Quiet). }
  assert (Lt : List.length pre < List.length es) by (rewrite Parts,length_app;cbn [List.length];lia).
  destruct (IH _ Lt pre eq_refl (u,v) old Start ltac:(lia) (calling_client _ _ Call))
    as [Before|[Empty _]].
  { left. rewrite Parts. now apply write_prefix. }
  destruct (after_member_client _ _ _ _ _ _ _ Step Rest Quiet Call Target)
    as (s & fs & x & post & out & q & num & Found & Cut & Head & Tail & Text & At & Saved &
        Idle & _ & Time & Private).
  destruct (prior_call (storage_at_launch NativeUnrTableCacheTag.launched_cache) _ _ _
    Ready Ow Fit Earlier Prior pre u v old ltac:(lia) Start Call)
    as (pi & tau & own & h & K & id & args & k & -> & _ & View & _ & Link).
  destruct (mutates (Invoke id args k)) eqn:Change.
  { left. exists pre,(u,v),e,tail,tau,own,h,K,id,args,k. exact (conj Parts (conj Start (conj Call Change))). }
  destruct (read_flags i tau own h K id args k Change) as [Off No].
  specialize (Time No). subst num. rewrite Off in At.
  assert (Free : delivered false (AtClient out q) = false)
    by (unfold delivered;destruct (snd (snd q));reflexivity).
  rewrite Free in At.
  right. refine (Clean x q (pre ++ fs) out post ltac:(now rewrite Parts,Cut,app_assoc)
    (routed_join _ _ _ _ _ Start Head) Tail At _ _ Private).
  2: { unfold copying. now rewrite Idle. }
  rewrite Saved. cbn [fst snd] in Empty,Found,Link.
  destruct (src own h) as [M c] eqn:Client.
  pose proof (proj2 (numbered_run _ _ _ _ _ Start)) as Small.
  destruct (space (fst u)) as [D m] eqn:Heap.
  cbn [memory next] in Link.
  pose proof (read_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Heap Small Link Change Found Text) as Eq.
  destruct Empty as [All Loose]. rewrite Heap in All.
  split;[cbn [save space];now rewrite Eq|exact Loose].
Qed.

Lemma unarmed_reader : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r flag site p events z dest,
  let x := (r,(A.outside flag site p,0)) in
  List.length pre <= n -> runs (initial i init) pre x -> runs x events z ->
  host_walk p events dest -> effects events = [] -> calling (snd z) = Some dest ->
  flag = false.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Bound Start Tail Walk No Call.
  destruct flag;[|reflexivity].
  destruct (payment_in_run _ _ _ Ready Ow Fit Earlier Prior pre r site p events z dest Bound Start Tail
    (proj1 (client_gap _ _ _ Walk (r,(A.outside true site p,0)) true site z eq_refl Tail)) Call)
    as (gap & t & tau & own & h & K & k & g & j & value & w & post & Cut & _).
  rewrite Cut in No. unfold effects in No. rewrite flat_map_app in No.
  apply app_eq_nil in No. destruct No as [_ Bad]. discriminate.
Qed.

Lemma range_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K p k M c T rows g done rho held mem cmd J,
  let first := at_host i tau own h (Invoke 133 [RLoc p] k) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e::rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest ->
  src own h = State M c -> map_at T rows g (State M c) p -> outside_vector p ->
  (exists next, k (RVal (VIter (stamped g p) 0)) = Invoke 134 [RLoc p] next /\
     next (RVal (VIter (stamped g p) (List.length rows))) = done) ->
  read_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix live site,
    let last := at_host i tau own live done K in
    List.length prefix <= List.length pre /\
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site last,0) /\ client_at i last (tau,Running done K (State M c)) /\
    read_transfer (fst entry) (fst y) /\
    headers (fst (fst y)) = headers (fst (fst entry)) /\
    memory (space (fst (fst y))) = memory (space (fst (fst entry))) /\
    (suffix = [] -> reads_again M 134 [RLoc p] [] done (State M c) = false).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map Outside Resume.
  pose proof (map_fetch _ _ _ _ _ Map) as Get. cbn [memory] in Get.
  destruct entry as [u v].
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior prefix u v e rest z dest tau own h K
    133 [RLoc p] k M c p T rows Lt Beg Here Tail End Source eq_refl eq_refl Get)
    as (At & site & slot & tag & fs & x & post & out & back & tree & Split & Head & Rest & Found & Text &
      Returned & Saved & Done & Addr & Stored & Count & _ & Blocks).
  destruct (query_back i (fst u) tau own h K p T 133 k M c g slot tag site fs out back rows tree
    (or_intror (or_introl eq_refl)) At Addr Stored Found Text Count Map)
    as (saved & Same & Seen).
  destruct Resume as (cb & Step & Finish).
  change (k (query_result 133 tree g p) = Invoke 134 [RLoc p] cb) in Step.
  subst back. rewrite Step in Returned,Seen,Text,Done.
  set (next := at_host i tau own saved (Invoke 134 [RLoc p] cb) K).
  assert (Call : calling (snd x) = Some next) by (rewrite Returned;reflexivity).
  destruct post as [|j tail].
  - assert (Eq : x = z) by now inversion Rest. subst z.
    assert (Link : Some dest = Some next) by exact (eq_trans (eq_sym End) Call).
    unfold dest,next in Link. injection Link as E1 E2 E3 E4 E5. subst rho cmd J held mem.
    left. split;[|reflexivity]. refine (same_reader i init prefix u v tau own h K 133 [RLoc p] k site fs out next
      x [] x false out (turn (actual i)) tau own saved (Invoke 134 [RLoc p] cb) K
      (List.length es) Lt Beg Here Found Text Done Returned Saved Head Rest _ _ Returned eq_refl _).
    + intros [|] * Parts;discriminate.
    + rewrite Cut,Split,!length_app. lia.
    + unfold reads_again.
      change (match NativeCxxValue.path p with PIdx _ :: _ => false | _ => same_place p p && true end = true).
      rewrite NativeKernelCells.same_place_refl. unfold outside_vector in Outside.
      destruct (NativeCxxValue.path p) as [|[] more];try reflexivity;contradiction.
  - assert (View : src own saved = State M c).
    { destruct Seen as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
    destruct x as [data state].
    pose proof (routed_join _ _ _ _ _ Beg Head) as Start.
    assert (Short : List.length (prefix ++ fs) < List.length es)
      by (rewrite Cut,Split,!length_app;cbn [List.length];lia).
    destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior (prefix ++ fs) data state j tail z dest
      tau own saved K 134 [RLoc p] cb M c p T rows Short Start Call Rest End View eq_refl eq_refl Get)
      as (Here0 & s0 & slot0 & tag0 & gs & y & suffix & ret & q & tree0 & Parts & Begin & More & Place &
        Body & After & Save0 & Done0 & Header & Tree & Count0 & Transfer & Blocks0).
    destruct (query_back i (fst data) tau own saved K p T 134 cb M c g slot0 tag0 s0 gs ret q rows tree0
      (or_intror (or_intror eq_refl)) Here0 Header Tree Place Body Count0 Map) as (live & Eq & Last).
    rewrite Count0 in Finish. change (cb (query_result 134 tree0 g p) = done) in Finish.
    subst q. rewrite Finish in After,Last,Body,Done0.
    pose proof (routed_join _ _ _ _ _ Start Begin) as Until.
    assert (Length : es = ((prefix ++ fs) ++ gs) ++ suffix) by now rewrite Cut,Split,Parts,!app_assoc.
    assert (Keep : headers (fst (fst y)) = headers (fst u) /\
      memory (space (fst (fst y))) = memory (space (fst u))).
    { change (fst data = save (fst u) out) in Saved. rewrite Save0.
      change (headers (fst data) = headers (fst u) /\ memory (node_store ret) = memory (space (fst u))).
      rewrite Blocks0,Saved. exact (conj eq_refl Blocks). }
    assert (Kept : read_transfer u (fst y)).
    { destruct Transfer as [Out Silent]. split;[|exact Silent].
      change (fst data = save (fst u) out) in Saved. now rewrite Out,Saved. }
    assert (Readers : only_reads i init prefix ((prefix ++ fs) ++ gs)).
    { refine (through_join _ _ _ (prefix ++ fs) _ _ _ _).
      - exact (through_member _ _ _ _ _ _ _ _ _ _ _ _ _ 133 _ _ _ Beg Here eq_refl (or_introl eq_refl) Found Text).
      - exact (through_member _ _ _ _ _ _ _ _ _ _ _ _ _ 134 _ _ _ Start Call eq_refl (or_introl eq_refl) Place Body). }
    destruct suffix as [|j' suffix].
    + destruct (reads_again M 134 [RLoc p] [] done (State M c)) eqn:Test.
      * assert (Equal : y = z) by now inversion More. subst z.
        assert (Hit : Some dest = Some (at_host i tau own live done K)).
        { rewrite After in End. change ((if at_table (at_host i tau own live done K)
            then Some (at_host i tau own live done K) else None) = Some dest) in End.
          destruct (at_table _);[symmetry;exact End|discriminate]. }
        unfold dest in Hit. injection Hit as Rho Op Stack Held Mem. subst rho cmd J held mem.
        left. split.
        2: { unfold reads_again in Test. destruct done;try reflexivity.
             unfold mutates.
             repeat match goal with |- context [match ?j with _ => _ end] => destruct j;try reflexivity end.
             all: match goal with |- true = false =>
               match type of Test with context [Invoke _ ?args _] =>
                 destruct args as [|[| |] [|v' tl]];discriminate Test end end. }
        refine (same_reader i init (prefix ++ fs) data state tau own saved K 134 [RLoc p] cb
          s0 gs ret _ y [] y false ret (turn (actual i)) tau own live done K
          (List.length es) Short Start Call Place Body Done0 After Save0 Begin More _ _ After eq_refl _).
        -- intros [|] * Parts';discriminate.
        -- rewrite Length,!length_app. lia.
        -- assert (View' : src own live = State M c).
           { destruct Last as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
           now rewrite View,View'.
      * right. exists ((prefix ++ fs) ++ gs),y,[],live,ret.
        split;[rewrite !length_app;lia|].
        split;[exact Readers|]. split;[exact Length|]. split;[exact Until|]. split;[exact More|]. split;[exact After|].
        split;[exact Last|]. split;[exact Kept|]. exact (conj (proj1 Keep) (conj (proj2 Keep) (fun _ => eq_refl))).
    + right. exists ((prefix ++ fs) ++ gs),y,(j'::suffix),live,ret.
      split;[rewrite !length_app;lia|].
      split;[exact Readers|]. split;[exact Length|]. split;[exact Until|]. split;[exact More|]. split;[exact After|].
      split;[exact Last|]. split;[exact Kept|]. split;[exact (proj1 Keep)|]. split;[exact (proj2 Keep)|]. discriminate.
Qed.

Lemma empty_range_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K p k M c T done rho held mem cmd J,
  let first := at_host i tau own h (Invoke 133 [RLoc p] k) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e::rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M p = Some (map_value T []) -> outside_vector p ->
  (forall g, let val := RVal (VIter (stamped g p) 0) in
     exists next, k val = Invoke 134 [RLoc p] next /\ next val = done) ->
  read_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix live,
    let last := at_host i tau own live done K in
    List.length prefix <= List.length pre /\
    only_reads i init prefix pre /\
    (forall a, reads_from i init a (List.length prefix) -> reads_from i init a (List.length pre)) /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    (exists site, snd y = (A.outside false site last,0)) /\ client_at i last (tau,Running done K (State M c)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Empty Outside Resume.
  destruct T as [key value order].
  destruct (fetched_rows (State M c) p _ _ _ [] Empty) as (g & Map).
  destruct (range_in_run i init es z Ready Ow Fit Earlier Prior prefix entry e rest tau own h K p k
    M c _ [] g done rho held mem cmd J Cut Beg Tail Here End Source Map Outside (Resume g))
    as [Done|(pre & y & suffix & live & site & Later & Readers & Length & Start & Path & Back & At & _)].
  - now left.
  - right. exists pre,y,suffix,live. split;[exact Later|]. split;[exact Readers|].
    split;[exact (reads_preserved _ _ _ _ Readers)|]. split;[exact Length|].
    split;[exact Start|]. split;[exact Path|].
    split;[now exists site|exact At].
Qed.

Lemma finish_impossible : forall E M n a k K tag H old cs,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let L := building d 1 N 0 [] 0 in
  let F := scale_stack d (impossible_result a n) (impossible_frames n k K) in
  let out := constraint_heap E M a tag (with_disjunctions H old) cs (constraint_value [] 1) f in
  a < n -> lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  NativeCxxLogic.below (S (S d)) L ->
  passage E [(S f,0,insert_constraint cs)]
    (Running (finish_ret d (at_cell n) CNext) F (State L (S (S d))))
    (ends k K (State out (S (S f))) (pushed_constraint E cs f)).
Proof.
  intros * Early Get Low.
  assert (Read : fetch L (constant_field (at_cell n)) = Some (V_wide 0)).
  { unfold L,building,N,factor_memory.
    do 3 rewrite NativeCxxLogic.fetch_there by (unfold d;cbn;lia).
    assert (Obj : fetch (impossible_heap M n) (at_cell n) = Some (enc_expression [] 0))
      by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    exact (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Obj eq_refl). }
  pose proof (end_finish E N (S (S d)) d (at_cell n) 0 [] 0 1 (impossible_result a n)
    (impossible_frames n k K) Low Read ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia)) as Finish.
  exact (passage_join E [] _ _ _ _ Finish (impossible_insert E M n a k K tag H old cs Early Get)).
Qed.

Definition pending_expression i init es z :=
  exists prefix entry suffix tau own h K k dest,
    let start := at_host i tau own h (Begin (enc_expression [] 0) k) K in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    on_client entry start /\ host_walk start suffix dest /\ calling (snd z) = Some dest /\
    effects suffix = [] /\ previous_write i init prefix /\ detached (fst (fst entry)) <> Leaf.

Definition constraint_at i init es z a size own k K M n :=
  exists prefix entry suffix tau h tag H old cs,
    let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
    let out := constraint_heap (actual i) M a tag (with_disjunctions H old) cs (constraint_value [] 1) f in
    let value := pushed_constraint (actual i) cs f in
    let last := response_point (actual i) tau own h k K value 0 in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    size <= List.length prefix /\
    (forall before, List.length before = size -> only_reads i init before prefix) /\
    (reads_from i init a size -> reads_from i init a (List.length prefix)) /\
    (exists site, snd entry = (A.outside false site last,0)) /\
    client_at i last (tau,ends k K (State out (S (S f))) value) /\
    lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) /\ a < n.

Definition resumed_constraint i init es z a :=
  exists size own k K M n, constraint_at i init es z a size own k K M n.

Lemma scan_return : forall i init es z a dest,
  calling (snd z) = Some dest ->
  forall prefix x post tau own h K k M n tag H old cs,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let L := building d 1 N 0 [] 0 in let c := finish_ret d (at_cell n) CNext in
  let F := scale_stack d (impossible_result a n) (impossible_frames n k K) in
  let first := at_host i tau own h c F in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  (exists site, snd x = (A.outside false site first,0)) -> client_at i first (tau,Running c F (State L (S (S d)))) ->
  lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) -> a < n ->
  constraint_at i init es z a (List.length prefix) own k K M n.
Proof.
  intros * Call. intros * f L c F first Cut Beg Tail [site Here] At Obj Early.
  pose proof (finish_impossible (actual i) M n a k K tag H old cs Early Obj
    (running_below _ _ _ _ _ _ _ _ At)) as Finish.
  set (out := constraint_heap (actual i) M a tag (with_disjunctions H old) cs (constraint_value [] 1) f).
  set (value := pushed_constraint (actual i) cs f).
  set (origin := (tau,Running c F (State L (S (S d))))).
  destruct (client_progress i origin [] (turn (actual i)) tau own h c F L (S (S d))
    k K (State out (S (S f))) value [(S f,0,insert_constraint cs)]
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Finish)
    as (qs & events & held & _ & _ & Walk & _ & Done).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail ltac:(exists site;now rewrite Here) Call)
    as (y & suffix & Parts & Skip & Rem & There).
  exists (prefix ++ events),y,suffix,tau,held,tag,H,old,cs.
  split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Skip)|].
  split;[exact Rem|]. split;[rewrite length_app;lia|].
  assert (On : on_client x first) by (exists site;now rewrite Here).
  split.
  { intros before Same. unfold only_reads,through_calls. rewrite Same.
    exact (through_client _ _ _ _ _ _ _ _ Beg On Walk). }
  split;[intro Reads;rewrite length_app;exact (client_reads _ _ _ _ _ _ _ _ Beg On Walk Reads)|].
  split;[exists site;exact (unarmed_gap _ _ _ Walk _ _ _ Here Skip)|].
  exact (conj Done (conj Obj Early)).
Qed.

Definition terms_query i (z : NativeUnrTableRouting.point) :=
  exists tau own h K a k, calling (snd z) =
    Some (at_host i tau own h (Invoke 133 [RLoc (terms_member (at_cell a))] k) K).

Definition pending_query i init es z :=
  pending_expression i init es z /\ terms_query i z.

Definition incoming_tree i init es a :=
  exists opening at_open tail tau own h K k,
    let start := at_host i tau own h (Begin (enc_expression [] 0) k) K in
    es = opening ++ tail /\ runs (initial i init) opening at_open /\
    on_client at_open start /\ a < NativeUnrTableRouting.clock at_open /\
    detached (fst (fst at_open)) <> Leaf.

Lemma impossible_at_call : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post arm site tau own h K k L n rho cmd J held mem,
  let c := impossible_call a k in let first := at_host i tau own h c K in
  let entry := (tau,Running c K (State L n)) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> snd x = (A.outside arm site first,0) -> runs x post z ->
  client_at i first entry ->
  calling (snd z) = Some dest ->
  (exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St) ->
  read_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  (pending_query i init es z /\ incoming_tree i init es a) /\ (reads_from i init a (List.length prefix) ->
    reads_from i init a (List.length es)) \/ constraint_at i init es z a (List.length prefix) own k K L n.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Place Tail At Call
    (ds & limits & G & budget & St & Builder).
  assert (On : on_client x first) by (exists site;now rewrite Place).
  destruct (impossible_scan (actual i) L n a k K) as (resume & cont & Enter & Text & Get & Resume).
  set (d := S (S (S n))).
  set (N := building d 1 (factor_memory (S n) 1 (impossible_heap L n)) 0 [] 0).
  set (F := scale_stack d (impossible_result a n) (impossible_frames n k K)).
  set (start := Begin (enc_expression [] 0) resume).
  set (l := terms_member (at_cell n)).
  set (call := Invoke 133 [RLoc l] cont).
  destruct (client_progress i entry [] (turn (actual i)) tau own h c K L n (fun _ => start)
    (Caller k::K) (State L n) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Enter)
    as (pre & out & live & _ & _ & Walk & _ & Seen).
  set (where_ := at_host i tau own live start (Caller k::K)).
  change (host_walk first out where_) in Walk.
  destruct (read_only_walk i tau own live start (Caller k::K) L n call F N (S (S d)) Seen Text)
    as (events & final & Move & Safe & StateAt).
  assert (Addr : n = next (client live)).
  { destruct Seen as ([_ Base] & _). cbn [snd response_point] in Base.
    inversion Base. reflexivity. }
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call) as (pt & rest & Parts & Head & After & AtBegin).
  pose proof (routed_join _ _ _ _ _ Start Head) as Before.
  assert (Length : es = (prefix ++ out) ++ rest) by now rewrite Split,Parts,app_assoc.
  destruct (client_gap _ _ _ Walk _ _ _ _ Place Head) as (_ & flag & s & Where).
  set (request := at_host i tau own final call F).
  destruct (to_next_call _ _ _ Move _ _ _ _ After AtBegin Call)
    as (y & suffix & Cut & Prefix & Rest & There).
  destruct (client_gap _ _ _ Move _ _ _ _ Where Prefix) as (_ & armed & active & Here).
  assert (Hit : calling (snd y) = Some request) by (rewrite Here;reflexivity).
  destruct suffix as [|j tail].
  2: { destruct (empty_range_in_run _ _ _ _ Ready Ow Fit Earlier Prior
        ((prefix ++ out) ++ events) y j tail tau own final F l cont N (S (S d)) T_terms
        (finish_ret d (at_cell n) CNext) rho held mem cmd J
        ltac:(now rewrite Length,Cut,app_assoc)
        (routed_join _ _ _ _ _ Before Prefix) Rest Hit Call StateAt Get I Resume)
       as [Done|(front & entry0 & suffix & live0 & Later & ThroughRange & Readers & Parts0 & Run & Keep & Start0 & Seen0)].
       - now left.
       - destruct (ready_bounds _ _ _ _ _ _ _ Builder) as (tag & H & old & cs & Obj).
         right. right. destruct (scan_return i init es z a dest Call front entry0 suffix tau own live0 K k L n
           tag H old cs Parts0 Run Keep Start0 Seen0 Obj (running_below _ _ _ _ _ _ _ _ At _ _ Obj))
           as (pre0 & next0 & tail0 & picks & held0 & gen & obj & rows & values & Eq & Beg & Rest0 & Len & ThroughFinish & Through & Last).
         exists pre0,next0,tail0,picks,held0,gen,obj,rows,values.
         split;[exact Eq|]. split;[exact Beg|]. split;[exact Rest0|]. split;[rewrite !length_app in Later;lia|].
         split.
         { intros before LenBefore. unfold only_reads,through_calls. rewrite LenBefore.
           exact (through_join _ _ _ _ _ _
             (through_client _ _ _ _ _ _ _ _ Start On Walk)
             (through_join _ _ _ _ _ _
               (through_client _ _ _ _ _ _ _ _ Before AtBegin Move)
               (through_join _ _ _ _ _ _ ThroughRange (ThroughFinish front eq_refl)))). }
         split;[|exact Last]. intro Reads. apply Through,Readers. rewrite length_app.
         refine (client_reads _ _ _ _ _ _ _ _ Before AtBegin Move _).
         rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Start On Walk Reads). }
  rewrite app_nil_r in Cut. subst rest.
  assert (Eq : y = z) by now inversion Rest. subst y.
  assert (Same : Some dest = Some request) by exact (eq_trans (eq_sym Call) Hit).
  unfold dest,request in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  destruct pt as [u0 v0]. cbn [snd] in Where. subst v0.
  assert (Short : List.length (prefix ++ out) <= List.length es) by (rewrite Length,!length_app;lia).
  pose proof (unarmed_reader _ _ _ Ready Ow Fit Earlier Prior (prefix ++ out) u0 flag s where_
    events z _ Short Before Prefix Move Safe Call) as Off. subst flag.
  destruct (detached (fst u0)) as [|left0 q key val height right0] eqn:Clean.
  2: { right. left. split.
       2: { intro Reads. rewrite Length,length_app.
            refine (client_reads _ _ _ _ _ _ _ _ Before AtBegin Move _).
            rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Start On Walk Reads). }
       split.
       2: { exists (prefix ++ out),(u0,(A.outside false s where_,0)),events,tau,own,live,(Caller k::K),resume.
            refine (conj Length (conj Before (conj AtBegin (conj _ _)))).
            - destruct (ready_bounds _ _ _ _ _ _ _ Builder) as (tag & H & old & cs & Obj).
              change (a < next (client live) + 0). rewrite Nat.add_0_r,<- Addr.
              exact (running_below _ _ _ _ _ _ _ _ At _ _ Obj).
            - change (detached (fst u0) <> Leaf). congruence. }
       split.
       2: { exists tau,own,final,F,n,cont. exact Hit. }
       exists (prefix ++ out),(u0,(A.outside false s where_,0)),events,tau,own,live,
         (Caller k::K),resume,(at_host i tau own final call F).
       split;[exact Length|]. split;[exact Before|]. split;[exact Prefix|]. split;[exact AtBegin|].
       split;[exact Move|]. split;[exact Call|]. split;[exact Safe|]. split.
       - destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Before Short AtBegin)
           as [Write|[[_ Empty] _]];[exact Write|]. change (detached (fst u0) = Leaf) in Empty. congruence.
       - change (detached (fst u0) <> Leaf). congruence. }
  left. split;[|reflexivity].
  assert (History : indexed_history i init (List.length es) (fst (fst z)) (src own final) l T_terms []).
  { unfold l. rewrite Addr.
    refine (kept_expression_at _ _ _ Ready Ow Fit Earlier (prefix ++ out) u0 s tau own live resume (Caller k::K)
      events z armed active (turn (actual i)) tau call F own final _ _ Before Prefix Move Safe eq_refl _ Clean _).
    - now rewrite Length,!length_app.
    - exact (eq_trans (surjective_pairing z) (f_equal (pair (fst z)) Here)).
    - rewrite <- Addr,StateAt. exact Get. }
  do 6 right. exists l. split;[reflexivity|]. right. exists l,T_terms,[].
  split;[exact (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl)|now left].
Qed.

Theorem impossible_with_reads : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post arm site tau own h K k L n r b st u rho cmd J held mem,
  let c := impossible_call a k in let first := at_host i tau own h c K in
  let entry := (tau,Running c K (State L n)) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> snd x = (A.outside arm site first,0) -> runs x post z ->
  client_at i first entry ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> at_table dest = true ->
  (exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St) ->
  read_origin i init (List.length es) (fst r) cmd (src held mem) \/
  (pending_query i init es z /\ incoming_tree i init es a) /\ (reads_from i init a (List.length prefix) ->
    reads_from i init a (List.length es)) \/ constraint_at i init es z a (List.length prefix) own k K L n.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg At Tail View End Table Model.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (impossible_at_call _ _ _ _ _ Ready Ow Fit Earlier Prior prefix x post arm site tau own h K k L n
    rho cmd J held mem Cut Beg At Tail View Call Model) as [Done|Other].
  - rewrite End in Done. now left.
  - now right.
Qed.

Theorem impossible_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post arm site tau own h K k L n r b st u rho cmd J held mem,
  let c := impossible_call a k in let first := at_host i tau own h c K in
  let entry := (tau,Running c K (State L n)) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> snd x = (A.outside arm site first,0) -> runs x post z ->
  client_at i first entry ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> at_table dest = true ->
  (exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St) ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  pending_expression i init es z \/ constraint_at i init es z a (List.length prefix) own k K L n.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg At Tail View End Table Model.
  destruct (impossible_with_reads _ _ _ _ _ Ready Ow Fit Earlier Prior
    prefix x post arm site tau own h K k L n r b st u rho cmd J held mem Cut Beg At Tail View End Table Model)
    as [[Done _]|[[[[Wait _] _] _]|Back]];[now left|right;now left|right;now right].
Qed.
