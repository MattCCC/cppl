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
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime NativeUnrTableFirstLookup
  NativeUnrTableTruthLookup.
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
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

(* Before the first dispatch even a detached header must be empty.
   The caller may have already created and moved expression objects. *)
Definition headers_only (M : NativeCxxLogic.heap) :=
  Forall (fun entry => snd entry = Cell 0 (table_object Leaf)) M.

Definition empty_tables (R : heap) :=
  headers_only (memory (space R)) /\ detached R = Leaf.

Lemma headers_drop : forall M a,
  headers_only M -> headers_only (NativeCxxHeapLogic.drop a M).
Proof.
  intros * All. induction All as [|[b c] tail CellAt Cells IH];[constructor|].
  cbn [NativeCxxHeapLogic.drop]. destruct (Nat.eqb a b);[exact Cells|]. now constructor.
Qed.

Lemma header_read : forall M q t, headers_only M -> read_table M q = Some t -> t = Leaf.
Proof.
  intros * All Hit. unfold read_table in Hit.
  destruct (lookup q M) as [c|] eqn:Found;[|discriminate].
  apply NativeUnrBufferAgreement.lookup_in in Found.
  unfold headers_only in All. rewrite Forall_forall in All. specialize (All _ Found). cbn [snd] in All. subst c.
  destruct (List.length M);injection Hit as <-;reflexivity.
Qed.

Lemma empty_reclaim : forall entries M a, headers_only M ->
  headers_only (fold_left (reclaim a) entries M).
Proof.
  induction entries as [|[p q] entries IH];intros M a All;[exact All|].
  cbn [fold_left]. apply IH. unfold reclaim.
  destruct (Nat.eqb (root p) a);[|exact All].
  destruct (read_table M q) as [t|] eqn:Read;[|exact All].
  rewrite (header_read _ _ _ All Read). destruct (same_place p _);now apply headers_drop.
Qed.

Lemma empty_start : forall R p, empty_tables R -> empty_tables (install R p).
Proof. intros * (All & Out). split;[constructor;[reflexivity|exact All]|exact Out]. Qed.

Lemma empty_begin : forall R a v, empty_tables R -> empty_tables (begin_cell R a v).
Proof.
  intros * Clear. pose proof Clear as (All & Out).
  unfold begin_cell. destruct (expression (at_cell a) v) as [[p fresh]|].
  - unfold take_tree. unfold detached in Out. destruct (outgoing R) as [t|].
    + subst t. split;[constructor;[reflexivity|exact All]|reflexivity].
    + destruct fresh;[now apply empty_start|exact Clear].
  - destruct v;try exact Clear.
    + destruct (Pos.eqb _ _);[|exact Clear]. split;[|exact Out].
      do 4 (constructor;[reflexivity|]). exact All.
    + destruct rows;[now apply empty_start|exact Clear].
Qed.

Lemma empty_moved : forall v R p, empty_tables R -> empty_tables (moved R p v).
Proof.
  fix IH 1. intros v R p Clear. destruct v;try exact Clear.
  - destruct o;[cbn [moved];apply IH;exact Clear|exact Clear].
  - destruct good;[cbn [moved];apply IH;exact Clear|exact Clear].
  - unfold moved,vacate. destruct (addresses R _) as [q|];[|exact Clear].
    destruct (read_table _ _) as [t|] eqn:Read;[|exact Clear].
    split;[apply headers_drop;exact (proj1 Clear)|exact (header_read _ _ _ (proj1 Clear) Read)].
Qed.

Lemma cannot_copy_empty : forall R s p x ds,
  shaped R -> NativeCxxLogic.below (next (space R)) (memory (space R)) ->
  empty_tables R -> ~ own_copy R s p x ds.
Proof.
  intros * Shape Low (All & _) (rs & Read & Owner & Many & Cost).
  destruct (located_donor _ _ _ _ _ _ Shape Low Read Owner Many Cost)
    as (h & l & t & rows & Spot & _ & _ & _ & (Nodes & _ & _ & Enc & _) & _ & Storage & _).
  destruct t as [|lt a key val ht rt].
  - destruct rows;[discriminate Storage|discriminate Enc].
  - destruct Nodes as ((g & CellAt) & _).
    apply NativeUnrBufferAgreement.lookup_in in CellAt.
    unfold headers_only in All. rewrite Forall_forall in All.
    specialize (All _ CellAt). discriminate All.
Qed.

Lemma empty_client_event : forall R p e,
  empty_tables R -> empty_tables (client_event R p e).
Proof.
  intros * Clear. unfold client_event. destruct (snd (snd p));try exact Clear.
  all: destruct e;try exact Clear;try now apply empty_begin.
  all: first [split;[apply empty_reclaim;exact (proj1 Clear)|exact (proj2 Clear)] |
      destruct b;[exact Clear|now apply empty_moved]].
Qed.

Lemma no_tables_yet : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall x es z, runs x es z ->
  forall pre site p, runs (initial i init) pre x ->
  List.length pre + List.length es <= n ->
  snd x = (A.outside false site p,0) -> before_dispatch x es ->
  empty_tables (fst (fst x)) -> copying (fst x) (snd x) = None ->
  empty_tables (fst (fst z)) /\ copying (fst z) (snd z) = None.
Proof.
  intros i init n Ready Ow Fit Earlier Prior x es z Run.
  induction Run as [x|[u v] e [r w] tail z Step Run IH];
    intros pre site p Prefix Len Start Quiet Empty Idle;[now split|].
  cbn [snd] in Start. subst v.
  pose proof (Quiet [] _ e tail eq_refl (Stay _ _ _ _)) as No.
  cbn [snd calling A.outside] in No.
  assert (Off : at_table p = false) by (destruct (at_table p);[discriminate|reflexivity]).
  destruct (picked _ _ _ _ _ Step) as (v & Chosen & Next).
  unfold NativeUnrTableRouting.select in Chosen. cbn [calling A.outside] in Chosen. rewrite Off in Chosen.
  injection Chosen as <-.
  assert (To : exists q, w = (A.outside false site q,0)).
  { unfold P.stepP,A.stepP,loan_step in Next.
    cbn [A.active A.outside] in Next. rewrite Off in Next.
    destruct (B.stepP p) as [[j q]|];[|discriminate]. injection Next as <- <-. now exists q. }
  destruct To as (q & ->).
  assert (After : empty_tables (fst r)).
  { cbn [fst snd] in Empty,Idle. unfold NativeUnrTableRouting.stepP,NativeUnrTableRouting.select in Step.
    change (calling (A.outside false site p,0) = None) in No.
    rewrite No,Next in Step. unfold prepare in Step. rewrite Idle in Step.
    injection Step as <-. apply empty_client_event. exact Empty. }
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  cbn [List.length] in Len.
  refine (IH _ site q Through ltac:(rewrite length_app;cbn [List.length];lia) eq_refl _ After _).
  - intros pre' y ev post Cut Sub. apply (Quiet (e::pre') y ev post).
    + now rewrite Cut.
    + econstructor;eassumption.
  - cbn [fst snd]. destruct (copying r (A.outside false site q,0)) as [[[[[E s] l] x] ds]|] eqn:Copy;
      [|reflexivity].
    exfalso. refine (cannot_copy_empty _ s l x ds (run_shape _ _ _ _ _ Through)
        (proj2 (numbered_run _ _ _ _ _ Through)) After _).
    exact (before_copy NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
      pre _ _ _ _ _ _ _ _ _ _ ltac:(lia) Prefix Step Copy).
Qed.

Lemma impossible_scan : forall E M n a ret K,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let L := building d 1 N 0 [] 0 in
  let F := scale_stack d (impossible_result a n) (impossible_frames n ret K) in
  exists resume k,
    let start := Running (Begin (enc_expression [] 0) resume) (Caller ret::K) (State M n) in
    let cmd := Invoke 133 [RLoc (terms_member (at_cell n))] k in
    passage E [] (Running (impossible_call a ret) K (State M n)) start /\
    recording E [] start (Running cmd F (State L (S (S d)))) /\
    fetch L (terms_member (at_cell n)) = Some (map_value T_terms []) /\
    forall g, let l := terms_member (at_cell n) in let val := RVal (VIter (stamped g l) 0) in
      exists done, k val = Invoke 134 [RLoc l] done /\ done val = finish_ret d (at_cell n) CNext.
Proof.
  intros *.
  destruct (impossible_declare E M n a ret K) as (resume & Before & Call).
  assert (Read : fetch N (at_cell n) = Some (enc_expression [] 0)).
  { unfold N,factor_memory. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (finish_reads E N d (at_cell n) [] 0 (RVal (V_wide 1)) (KI 128) 1
    (impossible_result a n) (impossible_frames n ret K) Read eq_refl ltac:(unfold fits_wide;lia)) as Finish.
  assert (Get : fetch L (terms_member (at_cell n)) = Some (map_value T_terms [])).
  { unfold L,building,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    eapply NativeCxxLogic.fetch_member;[exact Read|reflexivity]. }
  exists resume. eexists. split;[exact Before|]. split;[|split;[exact Get|]].
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (seen_passage_join ask_event write_event E [] _ _ [] _ Call Finish) _).
  destruct range_marks as (Here & _ & First & Past & Star & Next).
  unfold finish_range,scale_terms,NativeUnrSource.range_from. rewrite Here,First,Past,Star,Next.
  cbn [sequel load]. eapply (seen_pass_load ask_event write_event);
    [exact Get|reflexivity|reflexivity|apply (seen_resting ask_event write_event)].
  intros g l val. eexists. split;[reflexivity|].
  exact (proj2 (proj2 (range_stop (stamped g l) 0 0 0 (finish_body d (at_cell n))
    (finish_ret d (at_cell n)) (RVal VUnit)))).
Qed.

Lemma impossible_reads : forall E M n a ret K,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let L := building d 1 N 0 [] 0 in
  let F := scale_stack d (impossible_result a n) (impossible_frames n ret K) in
  exists resume k,
    let start := Running (Begin (enc_expression [] 0) resume) (Caller ret::K) (State M n) in
    let cmd := Invoke 133 [RLoc (terms_member (at_cell n))] k in
    passage E [] (Running (impossible_call a ret) K (State M n)) start /\
    recording E [] start (Running cmd F (State L (S (S d)))) /\
    fetch L (terms_member (at_cell n)) = Some (map_value T_terms []).
Proof.
  intros *.
  destruct (impossible_scan E M n a ret K) as (resume & k & Head & Text & Empty & _).
  exists resume,k. exact (conj Head (conj Text Empty)).
Qed.

Lemma read_only_walk : forall i tau own h c K M n cmd F L d,
  client_at i (at_host i tau own h c K) (tau,Running c K (State M n)) ->
  recording (actual i) [] (Running c K (State M n)) (Running cmd F (State L d)) ->
  exists events final, host_walk (at_host i tau own h c K) events (at_host i tau own final cmd F) /\
    effects events = [] /\ src own final = State L d.
Proof.
  intros * ((_ & Seen) & (_ & _ & _ & Tags) & _) Text.
  destruct (Text (turn (actual i))) as (events & Run & NoneAt).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Run
    by (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ Run I tau own h Seen Tags)
    as (final & Walk & _ & Visible & _).
  exists events,final. split;[exact Walk|]. split;[exact NoneAt|]. inversion Visible. reflexivity.
Qed.

Lemma kept_expression_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r site tau own h k K events z flag st u rho cmd J held mem last,
  let a := next (client h) in let l := terms_member (at_cell a) in
  let val := enc_expression [] 0 in let first := at_host i tau own h (Begin val k) K in
  let y := (r,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length pre + List.length events <= n ->
  runs (initial i init) pre y -> runs y events z ->
  host_walk first events last -> effects events = [] -> at_table last = true ->
  z = (fst z,(A.Point (flag,AtClient st dest) dest [] u,0)) ->
  detached (fst r) = Leaf ->
  fetch (memory (src held mem)) l = Some (map_value T_terms []) ->
  indexed_history i init n (fst (fst z)) (src held mem) l T_terms [].
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Prefix Tail Walk Quiet Table End Empty Get.
  split;[exact Get|]. apply IndexedHere. left. split;[reflexivity|]. right. right.
  destruct events as [|e events].
  { inversion Walk;subst. discriminate Table. }
  inversion Walk as [|? j mid fs ? Head Rest];subst j fs.
  inversion Tail as [|? j [t w] fs ? Step More];subst j fs.
  pose proof (unarmed_step _ _ _ _ _ _ _ Head Step) as Eq. subst w.
  pose proof (one_more _ _ _ _ _ Prefix Step) as Run.
  cbn [List.length] in Len.
  exists pre,r,false,site,(actual i),tau,val,k,K,own,h,first,[],(turn (actual i)),0,e,
    (t,(A.outside false site mid,0)),events,z.
  split;[lia|]. split;[exact Prefix|]. split;[exact Step|]. split.
  - unfold installed_count. unfold detached in Empty. destruct (outgoing (fst r)) as [tree|];[subst tree|];now split.
  - split;[exact More|]. split;[reflexivity|].
    exists site,mid,last. split;[reflexivity|]. split;[exact Rest|].
    assert (Live : forall d, P.observes i (snd z) d -> ~ NativeUnrTableAlive.S.retired a (snd d)).
    { intros d Seen. rewrite End in Seen.
      rewrite (running_source i rho held mem cmd J d (proj1 Seen)).
      intros [_ Gone]. apply Gone. unfold fetch in Get. change (root l) with a in Get.
      destruct (lookup a (memory (src held mem))) as [c|] eqn:Here;[|discriminate].
      exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
    assert (Bound : List.length (pre ++ [e]) + List.length events <= n)
      by (rewrite length_app;cbn [List.length];lia).
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
      (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia)
      (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
    assert (Old : a < count d).
    { rewrite (P.on_time _ _ _ View). destruct r as [R old].
      exact (declaration_time R old false site first [] (turn (actual i)) 0 (actual i)
        tau val k K own h e t _ Step). }
    pose proof (standalone_frame _ _ _ Ready Ow Fit Earlier _ _ _ More _ _ _ _ 0 site _ last Run
      Bound Past View Old Live eq_refl Rest) as Frame.
    assert (Passive : effects events = []) by (destruct e;exact Quiet || discriminate).
    pose proof (unchanged_gap _ _ _ Rest Passive (t,(A.outside false site mid,0)) site _ a eq_refl More Frame) as Safe.
    clear -Safe. induction events as [|ev events IH];[reflexivity|].
    cbn [existsb] in *. apply orb_false_iff in Safe as [One Many].
    rewrite (IH Many),orb_false_r. destruct ev;try reflexivity;try exact One.
    unfold NativeUnrTableBuilder.affects in *. cbn [l terms_member root at_cell NativeCxxValue.member] in *.
    rewrite andb_false_iff in One. destruct One as [Off|Bad];[now rewrite Off|].
    destruct (NativeCxxValue.path p);discriminate Bad.
Qed.

Lemma kept_expression : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r site tau own h k K events z flag st u rho cmd J held mem last,
  let a := next (client h) in let l := terms_member (at_cell a) in
  let val := enc_expression [] 0 in let first := at_host i tau own h (Begin val k) K in
  let y := (r,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length pre + List.length events <= n ->
  runs (initial i init) pre y -> runs y events z ->
  host_walk first events last -> effects events = [] -> at_table last = true ->
  z = (fst z,(A.Point (flag,AtClient st dest) dest [] u,0)) ->
  empty_tables (fst r) ->
  fetch (memory (src held mem)) l = Some (map_value T_terms []) ->
  indexed_history i init n (fst (fst z)) (src held mem) l T_terms [].
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Prefix Tail Walk Quiet Table End Clean Get.
  exact (kept_expression_at _ _ _ Ready Ow Fit Earlier pre r site tau own h k K events z flag st u
    rho cmd J held mem last Len Prefix Tail Walk Quiet Table End (proj2 Clean) Get).
Qed.

Lemma quiet_prefix : forall x es tail,
  before_dispatch x (es ++ tail) -> before_dispatch x es.
Proof.
  intros * Before pre y e post Split Run.
  apply (Before pre y e (post ++ tail));[now rewrite Split,<-app_assoc|exact Run].
Qed.

Lemma fresh_first_call : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> before_dispatch (initial i init) es ->
  forall prefix x post first events last dest,
  es = prefix ++ post -> runs (initial i init) prefix x -> on_client x first -> runs x post z ->
  host_walk first events last -> at_table last = true -> calling (snd z) = Some dest ->
  last = dest /\ post = events /\ empty_tables (fst (fst x)) /\
  exists site, snd x = (A.outside false site first,0).
Proof.
  intros * Ready Ow Fit Earlier Prior Quiet. intros * Split Start (st & At) Tail Walk Table Call.
  rewrite Split in Quiet.
  pose proof (quiet_prefix _ _ _ Quiet) as Prefix.
  pose proof (before_suffix _ _ _ _ Start Quiet) as Suffix.
  set (base := Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0).
  destruct (unarmed_prefix _ _ _ Start base (B.initial i init) eq_refl Prefix) as (p & _ & Present).
  rewrite Present in At. change (AtClient base p = AtClient st first) in At. injection At as <- ->.
  assert (Clean : empty_tables (fst (fst x))).
  { refine (proj1 (no_tables_yet i init _ Ready Ow Fit Earlier Prior _ _ _ Start [] base
      (B.initial i init) (Stay _ _ _ _) _ eq_refl Prefix _ eq_refl)).
    - rewrite Split,length_app. cbn [List.length]. lia.
    - split;[constructor|reflexivity]. }
  destruct x as [r v]. cbn [snd] in Present. subst v.
  destruct (before_invocation _ _ _ Walk _ _ _ _ _ Tail Call Suffix)
    as (s & rest & Parts & Head & Run & NoneYet).
  destruct rest as [|e rest].
  2: { specialize (NoneYet [] _ e rest eq_refl (Stay _ _ _ _)).
       change ((if at_table last then Some last else None) = None) in NoneYet.
       rewrite Table in NoneYet. discriminate. }
  rewrite app_nil_r in Parts. inversion Run;subst z.
  change ((if at_table last then Some last else None) = Some dest) in Call.
  rewrite Table in Call. injection Call as ->.
  split;[reflexivity|]. split;[exact Parts|]. split;[exact Clean|now eexists].
Qed.

Theorem impossible_first : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> before_dispatch (initial i init) es ->
  forall prefix x post tau own h K k L n r b st u rho cmd J held mem,
  let c := impossible_call a k in let first := at_host i tau own h c K in
  let entry := (tau,Running c K (State L n)) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> on_client x first -> runs x post z ->
  client_at i first entry ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> at_table dest = true ->
  row_origin i init (List.length es) (fst r) cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior Quiet. intros * Split Start On Tail At End Table.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (impossible_reads (actual i) L n a k K) as (resume & cont & Enter & Text & Get).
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
  destruct (fresh_first_call i init es z Ready Ow Fit Earlier Prior Quiet
    (prefix ++ out) pt rest where_ events _ dest Length Before AtBegin After Move eq_refl Call)
    as (Same & -> & Clean & site & Here).
  unfold dest in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  destruct pt as [u0 v0]. cbn [snd] in Here. subst v0.
  assert (History : indexed_history i init (List.length es) (fst r) (src own final) l T_terms []).
  { unfold l. rewrite Addr. replace (fst r) with (fst (fst z)) by now rewrite End.
    refine (kept_expression _ _ _ Ready Ow Fit Earlier (prefix ++ out) u0 site tau own live resume (Caller k::K)
      events z b st u tau call F own final _ _ Before After Move Safe eq_refl _ Clean _).
    - now rewrite Length,!length_app.
    - now rewrite End.
    - rewrite <- Addr,StateAt. exact Get. }
  do 6 right. exists l. split;[reflexivity|]. right. exists l,T_terms,[].
  split;[exact (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl)|now left].
Qed.

Definition next_request i init es z a :=
  exists prefix mid post tau own h K env places ret M n,
    let c := request_done a env places (fun u => Leave (ret u)) in
    let here := at_host i tau own h c (Automatic a::K) in
    es = prefix ++ post /\ runs (initial i init) prefix mid /\ runs mid post z /\
    on_client mid here /\ client_at i here (tau,Running c (Automatic a::K) (State M n)) /\ a < n.

Definition initial_builder i init es z held mem cmd :=
  builder_at_request i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    (~ In a (map fst (memory (src held mem))) \/ next_request i init es z a).

Theorem initial_arithmetic : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem ->
  after_truth i init es z held mem cmd -> before_dispatch (initial i init) es ->
  row_origin i init (List.length es) R cmd (src held mem) \/ initial_builder i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier Prior Live Cases Quiet.
  pose proof Live as (prefix & post & prev & armed & entry & replies & sigma & own & h & k & ret & K & env &
      pc & a & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & p & r & b & site & u & rho & J & _ & _ & _ & End & Table & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
  destruct Cases as (Active & addr & Path & [Gone|[Lookup|Literal]]).
  - right. split;[exact Active|]. exists addr. split;[exact Path|now left].
  - destruct Lookup as (pre & x & rest & tau & old & h0 & frames & cb & key & w & sign & value & heap &
      Short & Cut & Run & _ & Calling & _).
    destruct rest as [|e tail].
    + rewrite app_nil_r in Cut. subst es. lia.
    + exfalso. rewrite (Quiet pre x e tail Cut Run) in Calling. discriminate.
  - destruct Literal as (front & y & start & arm & st & route & us & mid & rest & tau & old & h0 & frames &
      c & L & g & Split & Begin & _ & _ & Skip & Tail & _ & On & At & Time & [(gamma & places & exit & F & -> & ->)|
      (cb & decls & bound & locals & -> & Current)]).
    + right. split;[exact Active|]. exists addr. split;[exact Path|]. right.
      exists (front ++ route),mid,rest,tau,old,h0,F,gamma,places,exit,L,g.
      split;[now rewrite Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Begin Skip)|].
      exact (conj Tail (conj On (conj At Time))).
    + left. refine (impossible_first i init es z addr Ready Ow Fit Earlier Prior Quiet
        (front ++ route) mid rest tau old h0 frames cb L g r b site u rho cmd J held mem _
        (routed_join _ _ _ _ _ Begin Skip) On Tail At End Table). now rewrite Split,app_assoc.
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* An earlier cache read is impossible at first dispatch. The literal
   failure branch reaches the registered empty temporary. *)
Theorem table_with_initial_builder :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (at_table p = true -> needs_caller i init es z cmd s) ->
   (live_arithmetic i init es z (fst r) cmd own h ->
      row_origin i init n (fst r) cmd s \/
      (after_truth i init es z own h cmd /\
       (before_dispatch (initial i init) es ->
          row_origin i init n (fst r) cmd s \/ initial_builder i init es z own h cmd))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply checker_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. pose proof (proj1 (proj2 View)) as Ow. pose proof (proj1 (proj2 (proj2 View))) as Fit.
  destruct (live_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Live)
    as [Done|Active];[now left|].
  destruct (first_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Live Active)
    as [Done|Reached];[now left|].
  destruct (truth_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Live Reached)
    as [Done|Cases];[now left|].
  right. split;[exact Cases|]. exact (initial_arithmetic _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Live Cases).
Qed.
