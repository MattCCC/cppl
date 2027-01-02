(* The last table operation before a copy demand has returned to the
   client. Retain the exact delivered site and the caller's saved heap. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableBufferFrame NativeUnrTableCopiedRows NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableRouting.
From CppL Require NativeUnrBufferSource NativeCxxLogic NativeUnrTableRangeSteps NativeUnrTableBuilder.
From CppL Require NativeUnrCheckResume NativeUnrTableBuildSystemCall NativeUnrTableBuildSystem
  NativeUnrTableSystemResume.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation is_sub := NativeUnrTableRangeSteps.subscript.
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

Module C := NativeUnrCheckResume.
Module T := NativeUnrTableBuildSystemCall.
Module S := NativeUnrTableSystemResume.

Lemma first_call_later : forall i init es z a,
  first_builder_call i init es z a ->
  forall suffix last, runs z suffix last ->
  first_builder_call i init (es ++ suffix) last a.
Proof.
  intros * (Q & pre & y & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret &
    q & f & count & M & ds & limits & G & Fs & P & places & refute & p & -> & Prefix & Body & Rest)
    suffix last Tail.
  exists Q,pre,y,(post ++ suffix),tau,own,h,K,k,pc,pl,ps,goal,facts,ret,
    q,f,count,M,ds,limits,G,Fs,P,places,refute,p.
  split;[now rewrite app_assoc|].
  exact (conj Prefix (conj (routed_join _ _ _ _ _ Body Tail) Rest)).
Qed.

Definition delivery i init es z prefix x post :=
  exists pre R b site policy pi tau own h K id args k t fs returned q y suffix num,
    let cmd := Invoke id args k in let s := src own h in
    let prev := at_host i tau own h cmd K in
    let before := (R,(A.Point (b,AtClient site prev) prev [] policy,0)) in
    let history := prefix ++ pre in
    post = pre ++ fs ++ suffix /\ es = history ++ fs ++ suffix /\
    List.length history < List.length es /\
    runs x pre before /\ runs (initial i init) history before /\
    past_to i init pi (tau,Running cmd K s) /\ B.observes i prev (tau,Running cmd K s) /\
    calling (snd before) = Some prev /\ locate (fst R) prev = Some t /\
    runs before fs y /\ runs y suffix z /\
    body (AtSite t prev) fs (AtClient returned q) /\ client_ending q /\
    snd y = (A.outside (delivered (is_sub prev) (AtClient returned q)) returned q,num) /\
    (P.compared_put prev = false -> num = 0) /\
    fst (fst y) = save (fst R) returned /\ snd (fst y) = (None,None) /\ before_dispatch y suffix /\
    builder_at_request i init history before own h cmd /\
    exists a, first_builder_call i init es z a.

Lemma last_delivery : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post R b site sigma own h k K pc pl goal ds limits G Fs P args,
  let c := Invoke T.system_variant args k in
  let first := at_host i sigma own h c K in
  let x := (R,(A.outside b site first,0)) in let M := memory (src own h) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  C.system_data M (Invoke T.system_variant args) pc pl goal ds limits G Fs P ->
  forall current, at_client z current ->
  (forall fs mid suffix rho out d result,
    let final := response_point (actual i) rho own out k K result 0 in
    let source := (rho,NativeUnrTableSearch.ends k K (State M d) result) in
    post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> at_client mid final ->
    B.client_at i final source -> next (src own h) < d ->
    NativeUnrTableBuildSystem.emitted_result ds limits G Fs P result -> False) ->
  before_dispatch x post \/ delivery i init es z prefix x post.
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Start Rest Input current Here Unanswered.
  destruct (last_request _ _ _ Rest) as [Quiet|(pre & [r v] & p & e & w & tail & Parts & Begin & Call & Step & End & Quiet)].
  { now left. }
  right. set (history := prefix ++ pre).
  assert (Lt : List.length history < List.length es)
    by (unfold history;rewrite Cut,Parts,!length_app;cbn [List.length];lia).
  pose proof (routed_join _ _ _ _ _ Start Begin) as Path.
  assert (EarlierAt : earlier i init (List.length history)).
  { intros pi0 lead u w0 cfg Len. exact (Earlier pi0 lead u w0 cfg (Nat.lt_trans _ _ _ Len Lt)). }
  destruct (after_member_client _ _ _ _ _ _ _ Step End Quiet Call Here)
    as (t & fs & y & suffix & returned & back & num & Found & Split & Body & Tail & Text & At & Saved & Idle & Done & Time & Last).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Path [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  change (calling v = Some p) in Call.
  destruct (called _ _ Call) as (flag & old & next & notes & policy & Eq & Mark).
  assert (Base : B.observes i p d).
  { rewrite Eq in View. change (B.observes i next d /\ next = p /\ notes = []) in View.
    now destruct View as [Base [-> _]]. }
  destruct p as [E [tau code]]. pose proof (proj1 Base) as Pick. cbn [fst] in Pick. subst E.
  destruct code as [op J held mem| | |];try discriminate Mark. destruct op;try discriminate Mark.
  set (cmd := Invoke i0 args0 k0) in *.
  set (prev := at_host i tau held mem cmd J) in *.
  assert (Shape : v = (A.Point (flag,AtClient old prev) prev [] policy,0)).
  { rewrite Eq in View. change (B.observes i next d /\ next = prev /\ notes = []) in View.
    now destruct View as [_ [-> ->]]. }
  clear Eq. subst v.
  pose proof (NativeUnrTableReceivers.running_source i tau held mem cmd J d Base) as D. subst d.
  assert (All : es = history ++ fs ++ suffix) by (unfold history;now rewrite Cut,Parts,Split,app_assoc).
  destruct Input as (a & f & sp & before & rest & value & ty & Form & Context & Limits & Locals & Typed & Window & Goal & Valid & Size & Facts).
  pose proof (f_equal (fun invoke => invoke k) Form) as E. unfold T.system_call in E. injection E as ->.
  destruct (S.system_read_since i init history (r,(A.Point (flag,AtClient old prev) prev [] policy,0))
    Ready Ow Fit EarlierAt prefix pre R b site (turn (actual i)) sigma own h k K pc pl goal ds limits G Fs P
    a f sp before rest value ty r flag old policy tau cmd J held mem eq_refl Start Begin eq_refl Mark
    Context Limits Locals Typed Window Goal Valid Size Facts) as [Return|[Builder _]].
  { destruct Return as (lead & mid & remain & picks & out & clock & result & Link & Head & Run & Present & Live & Late & Good).
    exfalso. refine (Unanswered lead mid (remain ++ fs ++ suffix) picks out clock result _
      Head _ Present Live Late Good).
    - rewrite Parts,Split,Link,<- app_assoc. reflexivity.
    - exact (routed_join _ _ _ _ _ Run (routed_join _ _ _ _ _ Body Tail)). }
  exists pre,r,flag,old,policy,pi,tau,held,mem,J,i0,args0,k0,t,fs,returned,back,y,suffix,num.
  split;[now rewrite Parts,Split|].
  refine (conj All (conj Lt (conj Begin (conj Path (conj Past (conj Base (conj Call (conj Found
    (conj Body (conj Tail (conj Text (conj Done (conj At (conj Time (conj Saved (conj Idle
    (conj Last (conj Builder _)))))))))))))))))).
  destruct Builder as (addr & _ & First & _). exists addr.
  rewrite All. exact (first_call_later _ _ _ _ _ First _ _ (routed_join _ _ _ _ _ Body Tail)).
Qed.

From CppL Require NativeUnrCheckSystem.
Module G := NativeUnrCheckSystem.

Definition classified i init es z prefix x post sigma held mem j args k K :=
  let c := Invoke j args k in let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (src held mem)) in
  let M := memory (src held mem) in let n := next (src held mem) in
  (before_dispatch x post /\ G.guarded_at i first x post z held k K start M n j args) \/
  (delivery i init es z prefix x post /\ G.until_member i first x post z held n /\
    G.observed_frame i first held Linear.empty /\
    exists pc rows goal pl locals, j = T.system_variant /\
      args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
      G.reached_declaration i first x post z held k K M n rows locals).

Lemma classify_copy : forall i init es z prefix x post sigma held mem j args k K,
  let c := Invoke j args k in let first := at_host i sigma held mem c K in
  forall b site, snd x = (A.outside b site first,0) -> runs x post z ->
  forall current, at_client z current -> at_table current = false ->
  G.active_read i x post z sigma held mem j args k K ->
  before_dispatch x post \/ delivery i init es z prefix x post ->
  classified i init es z prefix x post sigma held mem j args k K.
Proof.
  intros * Here Run current End Off [Guard|[Probe Decl]] Last.
  - left. split;[|exact Guard].
    destruct (proj1 Guard) as (rho & own & h & q & f & J & pi & fs & _ & Walk & _).
    exact (proj1 (client_gap _ _ _ Walk _ _ _ _ Here Run)).
  - right. split;[|now split].
    destruct Last as [Quiet|Done];[|exact Done]. exfalso.
    destruct Probe as (front & y & tail & rho & h & cmd & J & M & d &
      Cut & Before & After & At & Walk & Table & _).
    destruct (client_gap _ _ _ Walk _ _ _ _ Here Before) as [_ (flag & old & Shape)].
    destruct tail as [|e tail].
    + inversion After;subst. destruct End as [s Seen], At as [t Reached].
      rewrite Seen in Reached. injection Reached as _ Eq. rewrite <- Eq in Table. congruence.
    + pose proof (Quiet front y e tail Cut Before) as NoneAt.
      rewrite Shape in NoneAt. cbn [calling A.outside] in NoneAt.
      rewrite Table in NoneAt. discriminate.
Qed.

From CppL Require NativeUnrTableChecking NativeUnrTableLoanGuard NativeUnrTableSecured
  NativeUnrTableInitialBuilder NativeUnrCheckCaller.
Module L := NativeUnrTableLoanGuard.

(* A subscript result can only pass passive steps until its stamped
   write. A load that directly asks for storage cannot be among them. *)
Lemma unguarded_load : forall i tau q f K own h v l x ds resume,
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds resume -> ~ L.guarded (at_host i tau own h (Load q f) K).
Proof.
  intros * Get Hit Ask Guard.
  destruct (NativeUnrTableChecking.read_step (actual i) tau q f K own h v l x Get Hit) as [Step|Fault].
  2: { destruct (NativeUnrTableSecured.guard_move _ _ _ Guard Fault)
         as [(p & w & Bad)|[Bad _]];[discriminate|exact Bad]. }
  destruct (NativeUnrTableSecured.guard_move _ _ _ Guard Step)
    as [(p & w & Bad)|[_ Due]];[discriminate|].
  rewrite Ask in Due. destruct Due as ([|e rest] & p & w & last & Run & Quiet).
  all: inversion Run as [|? j y tail ? One More];subst;
    destruct (non_table_step_exact _ _ _ One) as [_ Act].
  - discriminate Act.
  - unfold B.stepP,B.advance,H.ppace,H.pstep in Act. cbn [fst snd H.pperform] in Act.
    injection Act as <- _. inversion Quiet. contradiction.
Qed.

Lemma no_live_loan : forall i init es R b site u tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (initial i init) es z ->
  requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  snd z = (A.outside false site p,0).
Proof.
  intros * Ready Ow Fit Earlier Prior Run Request.
  destruct (client_state i init es z Run p (ex_intro _ site eq_refl)) as (flag & s & n & At).
  unfold z in At. cbn [snd A.outside] in At. injection At as <- <- -> <-.
  destruct b;[|reflexivity].
  destruct (loan_prefix i init _ Ready Ow Fit Earlier es z (Nat.le_refl _) Run)
    as (M & entry & back & pre & y & gap & By & Sub & Flag & Cut & Prefix & Origin & Saved & Walk & No).
  destruct (loan_due _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ By Sub Flag) as [Guard _].
  destruct (pending_prefix _ _ _ Walk _ _ Origin Guard No) as (last & End & Safe & _).
  destruct Request as (v & l & x & ds & k & steps & r & w & t & a & sigma & held & mem & J & Get & Hit & Ask & _).
  unfold z in End. cbn [snd A.outside] in End. injection End as Eq. subst last.
  exfalso. exact (unguarded_load i tau q f K own h v l x ds k Get Hit Ask Safe).
Qed.

Lemma paid_before_release : forall i x post z returned q,
  runs x post z -> before_dispatch x post -> fst (A.active (fst (snd z))) = false ->
  snd x = (A.outside true returned q,0) -> L.guarded q -> L.payment_due i returned q ->
  paid_before i x post z returned.
Proof.
  intros * Run Quiet Free At Guard
    (gap & tau & own & h & K & k & g & ix & value & last & Path & Idle & Move).
  assert (Here : at_client x q) by (exists returned;now rewrite At).
  assert (No : forall l v, ~ In (ChangeCell false l v) gap).
  { intros l v InGap. rewrite Forall_forall in Idle. exact (Idle _ InGap). }
  destruct (G.client_cut _ _ _ Path _ _ _ Run Here)
    as [([r v] & tail & -> & Prefix & Suffix & site & Active)|(p & after & Eq & _)].
  2: { destruct (pending_prefix _ _ _ Run _ _ At Guard)
         as (endp & End & _).
       - intros l v Hit. apply (No l v). rewrite Eq. apply in_or_app. now left.
       - rewrite End in Free. discriminate. }
  destruct (pending_prefix _ _ _ Prefix _ _ At Guard No) as (back & Where & _).
  cbn [snd] in Where. subst v. cbn [fst snd A.active A.outside] in Active. injection Active as <- ->.
  destruct (non_table_step_exact _ _ _ Move) as [Off Step].
  inversion Suffix as [|? e w rest ? Take Tail];subst.
  - discriminate Free.
  - match type of Take with stepP ?x = _ =>
      match type of Off with at_table ?p = _ =>
        destruct (NativeUnrCheckCaller.client_move x p _ _ (ex_intro _ returned eq_refl) Off Take)
          as (middle & On & Actual)
      end end.
    rewrite Step in Actual. injection Actual as <- <-.
    exists gap,r,tau,own,h,K,k,g,ix,value,w,rest.
    split;[reflexivity|]. split;[exact Prefix|]. split;[exact Idle|].
    split;[exact Take|]. split;[exact Tail|].
    refine (before_suffix _ _ _ _ (one_more _ _ _ _ _ Prefix Take) _).
    rewrite <- app_assoc. exact Quiet.
Qed.

Definition settled i init es z :=
  (exists site p, snd z = (A.outside false site p,0)) /\
  (before_dispatch (initial i init) es ->
    NativeUnrTableInitialBuilder.empty_tables (fst (fst z))) /\
  forall pre r returned back post,
    let start := (r,(A.outside true returned back,0)) in
    es = pre ++ post -> runs (initial i init) pre start ->
    runs start post z -> before_dispatch start post ->
    paid_before i start post z returned.

Lemma settled_request : forall i init es R b site u tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (initial i init) es z ->
  requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  settled i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior Run Request.
  pose proof (no_live_loan _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Run Request) as Free.
  change (snd z = (A.outside false site p,0)) in Free.
  split;[now exists site,p|]. split.
  - intros Quiet. set (base := Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0).
    refine (proj1 (NativeUnrTableInitialBuilder.no_tables_yet i init _ Ready Ow Fit Earlier Prior
      _ _ _ Run [] base (B.initial i init) (Stay _ _ _ _) (Nat.le_refl _) eq_refl Quiet _ eq_refl)).
    split;[constructor|reflexivity].
  - intros * Cut Beg Tail Quiet.
    assert (Len : List.length pre <= List.length es) by (rewrite Cut,length_app;lia).
    destruct (loan_prefix i init _ Ready Ow Fit Earlier pre start Len Beg)
      as (M & entry & first & prefix & x & gap & By & Sub & Flag & Split & Before & At & Saved & Walk & No).
    destruct (loan_due _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ By Sub Flag) as [Guard Due].
    destruct (pending_prefix _ _ _ Walk _ _ At Guard No) as (last & End & Safe & _ & Route).
    change ((A.outside true returned back,0) = (A.outside true returned last,0)) in End.
    injection End as Eq. subst last.
    assert (Clear : fst (A.active (fst (snd z))) = false) by (rewrite Free;reflexivity).
    exact (paid_before_release i start post z returned back Tail Quiet Clear
      eq_refl Safe (due_walk _ _ _ _ _ Route Due No)).
Qed.

From CppL Require Import NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable NativeUnrTableAgreement
  NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored NativeUnrTableReceivers NativeUnrTableInput
  NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefix NativeUnrTableCache
  NativeUnrTableSubtractReference NativeUnrTableCacheMiss NativeUnrTableCombination.
From CppL Require NativeUnrTableCacheTag NativeUnrTableSubtractText.
Local Abbreviation host_walk := (walk B.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).
Local Abbreviation client_at := B.client_at.

Lemma empty_probe : forall R M d id args k p T,
  NativeUnrTableReceivers.linked R M d (memory (space R)) (Invoke id args k) ->
  mutates (Invoke id args k) = false -> target M id args = Some p ->
  fetch M p = Some (map_value T []) ->
  exists slot tag g, addresses R p = Some slot /\
    table_in (memory (space R)) slot tag Leaf /\ map_at T [] g (State M d) p.
Proof.
  intros * Link Read Target Empty.
  destruct (member_size _ _ _ _ _ _ _ Link Read Target)
    as (V & rs & g & slot & tag & tree & Addr & Map & Stored & Count).
  pose proof (map_fetch _ _ _ _ _ Map) as Get. cbn [memory] in Get.
  rewrite Empty in Get. unfold map_value in Get. injection Get as _ _ _ <-.
  destruct tree;[|cbn [cells] in Count;rewrite length_app in Count;cbn [List.length] in Count;lia].
  destruct (fetched_rows (State M d) p _ _ _ [] Empty) as (version & Found).
  exists slot,tag,version. exact (conj Addr (conj Stored Found)).
Qed.

From CppL Require Import NativeUnrTableBuildAdmission NativeUnrTableBuildSystemCall NativeUnrTableBuildFacts
  NativeUnrTableBirth NativeUnrTableSearch NativeUnrBufferHost.

Definition after_charge (p : B.point) :=
  match snd (snd p) with
  | H.PRunning (Acquire _ _) _ _ _ | H.PStopped _ => False
  | _ => True
  end.

Lemma charged_interval : forall i tau own h q f K v l x ds resume gap p,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds resume -> host_walk current gap p -> gap <> [] -> after_charge p ->
  exists rest, gap = Action Access :: RequestAt (next (client h)) 0 ds :: rest.
Proof.
  intros * Get Hit Ask Run More Live.
  inversion Run as [|? e y tail ? One Rest];subst;[contradiction|].
  destruct (non_table_step_exact _ _ _ One) as [_ Step]. unfold current in Step.
  destruct (NativeUnrTableChecking.read_step (actual i) tau q f K own h v l x Get Hit) as [Move|Fault].
  - rewrite Move in Step. injection Step as <- <-. rewrite Ask in Rest.
    inversion Rest as [|? j z rem ? Take Next];subst;[exact (False_rect _ Live)|].
    destruct (non_table_step_exact _ _ _ Take) as [_ Pay].
    unfold B.stepP,B.advance,H.ppace,H.pstep in Pay. cbn [fst snd H.pperform] in Pay.
    injection Pay as <- _. now exists rem.
  - rewrite Fault in Step. injection Step as <- <-.
    inversion Rest as [|? j z rem ? Take Next];subst;[exact (False_rect _ Live)|discriminate Take].
Qed.

From CppL Require NativeUnrTableClientPath NativeUnrTablePathStep.

Definition probe_resume i raw M owner saved p resume F g :=
  (exists a k, raw = Invoke 133 [RLoc (NativeUnrTableSubtractText.terms_member (at_cell a))] k) \/
  exists a term ty n f key tick K,
    let start := cache_clock M tick a g 0 in
    let cmd := resume (RVal (cached_value a g 0)) in
    let last := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
    raw = cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n)) /\
    p = cache_field a /\ F = Automatic tick :: K /\ src owner saved = start /\
    NativeUnrTableClientPath.passage (actual i) [] (Running cmd F start) (Running last K (State M (S (S tick)))).

(* The first lookup and the first range scan both have an explicit
   end() query. The interval to that query has no allocation or write. *)
Lemma lookup_query : forall i R tau own h K a key resume M t fs returned back w sign value term ty n f,
  let cmd := cache_find a key resume in let p := at_host i tau own h cmd K in
  client_at i p (tau,Running cmd K (State M (S key))) ->
  NativeUnrTableReceivers.linked R M (S key) (memory (space R)) cmd ->
  NativeUnrTableRouting.locate R p = Some t -> body (AtSite t p) fs (AtClient returned back) ->
  fetch M (cache_field a) = Some (map_value T_values []) -> a < S key ->
  NativeKernelLinearValues.key_fits (w,sign,value) -> fetch M (at_cell key) = Some (enc_typed w sign value) ->
  resume = cache_resume (prepared_env a term ty n f key) (prepared_exit n) ->
  exists gap picks live tick next g,
    let start := cache_clock M tick a g 0 in
    let final := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
    host_walk back gap (at_host i picks own live (cache_end a next) (Automatic tick :: K)) /\
    effects gap = [] /\ map_at T_values [] g (src own live) (cache_field a) /\
    S key <= tick /\ src own live = start /\
    NativeUnrTableClientPath.passage (actual i) []
      (Running (next (RVal (cached_value a g 0))) (Automatic tick :: K) start)
      (Running final K (State M (S (S tick)))).
Proof.
  intros * View Link Found Text Empty Early Valid Key Start.
  destruct (empty_probe _ _ _ _ _ _ _ _ Link eq_refl eq_refl Empty)
    as (slot & tag & g & Addr & Stored & Map).
  destruct (find_empty_back i R tau own h K (cache_field a) T_values key resume w sign value
    M g slot tag t fs returned back eq_refl eq_refl View Addr Stored Found Text Map Valid Key)
    as (picks & saved & tick & Time & -> & Seen).
  destruct (cache_branch_observed (actual i) a ty term (at_cell (S n)) (at_cell f) key
    (RClass 9%positive) (normalized_type (frame_env a term ty n)) (prepared_exit n) M tick K [] g 0
    (map_clock _ _ _ _ _ tick Map) ltac:(lia)) as (next & Before & Exit).
  destruct (read_only_walk i picks own saved (resume (RVal (cached_value a g 0))) K M tick
    (cache_end a next) (Automatic tick :: K) (cache_memory M tick a g 0) (S (S tick)) Seen
    ltac:(rewrite Start;exact Before)) as (gap & live & Walk & No & View').
  exists gap,picks,live,tick,next,g. refine (conj Walk (conj No (conj _ (conj Time (conj View' Exit))))).
  rewrite View'. exact (fresh_map _ _ _ _ _ (cache_field a) tick (Cell 0 (cached_value a g 0))
    (S (S tick)) ltac:(change (a <> tick);lia) Map).
Qed.

Lemma probe_reply : forall i R tau own h K cmd M d t fs returned back,
  let p := at_host i tau own h cmd K in
  client_at i p (tau,Running cmd K (State M d)) ->
  G.probe_at cmd M d ->
  NativeUnrTableReceivers.linked R M d (memory (space R)) cmd ->
  NativeUnrTableRouting.locate R p = Some t -> body (AtSite t p) fs (AtClient returned back) ->
  exists gap picks saved q k F T g,
    host_walk back gap (at_host i picks own saved (Invoke 134 [RLoc q] k) F) /\ effects gap = [] /\
    map_at T [] g (src own saved) q /\ probe_resume i cmd M own saved q k F g.
Proof.
  intros * View [Probe Info] Link Found Text.
  destruct Probe as [(a & key & resume & -> & Empty)|(a & resume & -> & Empty)].
  - destruct Info as (addr & key0 & w & sign & value & term & ty & n & f & Eq & KeyEq & -> &
      Early & Valid & Key & Start).
    injection Eq as <-. injection KeyEq as <-.
    destruct (lookup_query i R tau own h K a key resume M t fs returned back w sign value term ty n f
      View Link Found Text Empty Early Valid Key Start)
      as (gap & picks & live & tick & next & g & Walk & No & Map & Time & View' & Exit).
    exists gap,picks,live,(cache_field a),next,(Automatic tick::K),T_values,g.
    refine (conj Walk (conj No (conj Map _))). right. exists a,term,ty,n,f,key,tick,K.
    rewrite Start. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj View' Exit)))).
  - destruct (empty_probe _ _ _ _ _ _ _ _ Link eq_refl eq_refl Empty)
      as (slot & tag & g & Addr & Stored & Map).
    destruct (query_empty_back i R tau own h K _ T_terms 133 resume M d g slot tag t fs returned back
      (or_intror (or_introl eq_refl)) View Addr Stored Found Text Map) as (saved & -> & Seen).
    destruct (Info g) as (done & Next).
    exists [],tau,saved,(NativeUnrTableSubtractText.terms_member (at_cell a)),done,K,T_terms,g.
    split;[rewrite <- Next;constructor|]. split;[reflexivity|].
    split;[rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen);exact Map|].
    left. now exists a,resume.
Qed.

Lemma no_read_before_end : forall i tau own h q f K v l x ds next gap p,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds next -> host_walk current gap p -> effects gap = [] -> at_table p = true -> False.
Proof.
  intros * Get Hit Ask Run Quiet Table.
  inversion Run as [|? e y tail ? One Rest];subst;[discriminate Table|].
  destruct (non_table_step_exact _ _ _ One) as [_ Step]. unfold current in Step.
  destruct (NativeUnrTableChecking.read_step (actual i) tau q f K own h v l x Get Hit) as [Move|Fault].
  - rewrite Move in Step. injection Step as <- <-. rewrite Ask in Rest.
    inversion Rest as [|? j z rem ? Take More];subst;[discriminate Table|].
    destruct (non_table_step_exact _ _ _ Take) as [_ AcquireStep].
    unfold B.stepP,B.advance,H.ppace,H.pstep in AcquireStep. cbn [fst snd H.pperform] in AcquireStep.
    injection AcquireStep as <- _. discriminate Quiet.
  - rewrite Fault in Step. injection Step as <- <-.
    inversion Rest as [|? j z rem ? Take More];subst;[discriminate Table|discriminate Take].
Qed.

Definition end_delivered i mid tail z picks owner saved p resume F T g
    (after : point -> list event -> hstore -> Prop) :=
  exists slot tag t body_steps y returned out suffix,
    let start := at_host i picks owner saved (Invoke 134 [RLoc p] resume) F in
    let cmd := resume (RVal (VIter (stamped g p) 0)) in
    let back := at_host i picks owner out cmd F in
    tail = body_steps ++ suffix /\ runs mid body_steps y /\ runs y suffix z /\
    map_at T [] g (src owner saved) p /\
    addresses (fst (fst mid)) p = Some slot /\
    table_in (memory (space (fst (fst mid)))) slot tag Leaf /\
    NativeUnrTableRouting.locate (fst (fst mid)) start = Some t /\
    body (AtSite t start) body_steps (AtClient returned back) /\
    fst (fst y) = save (fst (fst mid)) returned /\ snd (fst y) = (None,None) /\
    snd y = (A.outside false returned back,0) /\
    client_at i back (picks,Running cmd F (src owner saved)) /\ after y suffix out.

Lemma end_before_load : forall i init es z, ready i -> owed i -> fit (environment i) ->
  earlier i init (List.length es) -> receivers_before i init (List.length es) ->
  forall prefix mid e rest current picks owner saved p resume F T g,
  let start := at_host i picks owner saved (Invoke 134 [RLoc p] resume) F in
  es = prefix ++ e :: rest -> runs (initial i init) prefix mid -> runs mid (e :: rest) z ->
  calling (snd mid) = Some start -> at_client z current ->
  map_at T [] g (src owner saved) p ->
  forall after : point -> list event -> hstore -> Prop,
  (forall y suffix out,
    let cmd := resume (RVal (VIter (stamped g p) 0)) in let back := at_host i picks owner out cmd F in
    runs y suffix z -> at_client y back ->
    client_at i back (picks,Running cmd F (src owner saved)) -> after y suffix out) ->
  end_delivered i mid (e :: rest) z picks owner saved p resume F T g after.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros prefix [r v] e rest current picks owner saved p resume F T g
    start Cut Beg Tail Call End Map after Continue.
  destruct (member_until_client _ _ _ _ _ _ Tail Call End)
    as (t & fs & y & suffix & returned & back & num & Found & Part & Body & Later & Text &
      AtBack & Saved & Idle & Done & Time).
  assert (Lt : List.length prefix < List.length es)
    by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (prior_link (NativeUnrTableSecured.storage_at_launch NativeUnrTableCacheTag.launched_cache)
    i init _ Ready Ow Fit Earlier Prior _ _ _ picks owner saved F 134 [RLoc p] resume Lt Beg Call)
    as (pi & Past & (_ & _ & _ & Raw & Track) & Owned & Link).
  destruct (empty_probe _ _ _ _ _ _ _ _ Link eq_refl eq_refl (map_fetch _ _ _ _ _ Map))
    as (slot & tag & _ & Addr & Stored & _).
  destruct (query_empty_back i (fst r) picks owner saved F p T 134 resume
    (memory (src owner saved)) (next (src owner saved)) g slot tag t fs returned back
    (or_intror (or_intror eq_refl)) (conj Raw (conj Track I)) Addr Stored Found Text Map)
    as (out & -> & Seen).
  destruct (read_flags i picks owner saved F 134 [RLoc p] resume eq_refl) as [Off No].
  specialize (Time No). subst num. unfold start in AtBack. rewrite Off in AtBack.
  exists slot,tag,t,fs,y,returned,out,suffix.
  refine (conj Part (conj Body (conj Later (conj Map (conj Addr (conj Stored (conj Found
    (conj Text (conj Saved (conj Idle (conj AtBack (conj Seen _)))))))))))).
  exact (Continue y suffix out Later (ex_intro _ returned (f_equal (fun v => snd (A.active (fst v))) AtBack)) Seen).
Qed.

Definition probe_continued i raw M picks owner p resume F g z y suffix out :=
  (exists a k, raw = Invoke 133 [RLoc (NativeUnrTableSubtractText.terms_member (at_cell a))] k) \/
  exists a term ty n f key tick K events mid tail live,
    let start := at_host i picks owner out (resume (RVal (cached_value a g 0))) F in
    let cmd := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
    let next := at_host i picks owner live cmd K in
    raw = cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n)) /\
    p = cache_field a /\ F = Automatic tick :: K /\
    suffix = events ++ tail /\ runs y events mid /\ runs mid tail z /\
    host_walk start events next /\ requests events = [] /\ at_client mid next /\
    client_at i next (picks,Running cmd K (State M (S (S tick)))).

Lemma continue_probe : forall i tau own h q f J v l x ds next z
    raw M picks owner saved p resume F g y suffix out,
  let c := resume (RVal (VIter (stamped g p) 0)) in
  let here := at_host i picks owner out c F in
  let current := at_host i tau own h (Load q f) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds next -> at_client z current ->
  probe_resume i raw M owner saved p resume F g ->
  runs y suffix z -> at_client y here ->
  client_at i here (picks,Running c F (src owner saved)) ->
  probe_continued i raw M picks owner p resume F g z y suffix out.
Proof.
  intros * Get Hit Ask End [Scan|(a & term & ty & n & f' & key & tick & K & Eq & -> & -> & View & Exit)]
    Tail Begin At;[now left|right].
  rewrite View in At.
  set (last := cache_missing (prepared_env a term ty n f' key) (prepared_exit n)).
  set (origin := (picks,Running c (Automatic tick :: K) (cache_clock M tick a g 0))).
  destruct (NativeUnrTablePathStep.client_progress i origin [] (turn (actual i)) picks owner out
    c (Automatic tick::K) (cache_memory M tick a g 0) (S (S tick)) (fun _ => last) K
    (State M (S (S tick))) (NativeUnrTableLogic.Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Exit)
    as (qs & events & live & _ & Price & Walk & _ & Done).
  destruct (G.client_cut _ _ _ Walk y _ z Tail Begin)
    as [(mid & later & Cut & Step & Rest & There)|(point0 & after & Parts & More & [site0 Where] & Left & Right)].
  - exists a,term,ty,n,f',key,tick,K,events,mid,later,live.
    exact (conj Eq (conj eq_refl (conj eq_refl (conj Cut (conj Step (conj Rest
      (conj Walk (conj Price (conj There Done))))))))).
  - destruct End as [site1 Final]. rewrite Where in Final.
    assert (Same : point0 = current) by congruence. subst point0.
    destruct (charged_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Right More I) as (rest & Gap).
    unfold requests in Price. rewrite Parts,Gap,flat_map_app in Price.
    apply app_eq_nil in Price as [_ Impossible]. discriminate Impossible.
Qed.

Definition completed_probe_by
    (probe : command -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> nat -> Prop)
    i first x post z owner :=
  exists front prior tau h cmd K M d t fs y returned back gap picks saved p resume F mid ev rest,
    let start := at_host i tau owner h cmd K in
    let query := at_host i picks owner saved (Invoke 134 [RLoc p] resume) F in
    post = front ++ fs ++ gap ++ ev::rest /\ runs x front prior /\ runs prior fs y /\
    runs y gap mid /\ runs mid (ev::rest) z /\
    host_walk first front start /\ calling (snd prior) = Some start /\
    client_at i start (tau,Running cmd K (State M d)) /\ probe cmd K M d /\
    NativeUnrTableReceivers.linked (fst (fst prior)) M d (memory (space (fst (fst prior)))) cmd /\
    NativeUnrTableRouting.locate (fst (fst prior)) start = Some t /\
    body (AtSite t start) fs (AtClient returned back) /\
    fst (fst y) = save (fst (fst prior)) returned /\ snd y = (A.outside false returned back,0) /\
    host_walk back gap query /\ effects gap = [] /\ calling (snd mid) = Some query /\
    exists T g, end_delivered i mid (ev :: rest) z picks owner saved p resume F T g
      (probe_continued i cmd M picks owner p resume F g z).

Definition completed_probe :=
  completed_probe_by (fun cmd _ M d => G.probe_at cmd M d).

Definition frame_at_query i source owner St bound :=
  G.probe_frame_for (G.system_owner i source owner)
    (fun a M => NativeUnrTableBuildBoundary.remaining_facts a M bound) i St.

Definition framed_probe_at i source first x post z owner St bound :=
  completed_probe_by (fun cmd K M d => G.probe_at cmd M d /\
    frame_at_query i source owner St bound cmd K M d) i first x post z owner.

Definition framed_probe i first x post z owner :=
  exists bound, framed_probe_at i first first x post z owner Linear.empty bound.

Lemma frame_of_probe_at : forall i source first x post z owner St bound,
  (exists events sigma storage raw J N n,
    let site := at_host i sigma owner storage raw J in
    host_walk first events site /\ at_table site = true /\
    client_at i site (sigma,Running raw J (State N n)) /\
    frame_at_query i source owner St bound raw J N n) ->
  completed_probe i first x post z owner -> framed_probe_at i source first x post z owner St bound.
Proof.
  intros * (events & sigma & storage & raw & J & N & n & Path & Table & At & Frame)
    (front & prior & tau & h & cmd & K & M & d & t & fs & y & returned & back & gap & picks & saved &
      p & resume & F & mid & ev & rest & Part & Head & Body & Gap & Tail & Walk & Call & View & Probe & More).
  assert (Member : at_table (at_host i tau owner h cmd K) = true).
  { destruct (proj1 Probe) as [(a & key & k & -> & _)|(a & k & -> & _)];reflexivity. }
  pose proof (first_call_unique _ _ _ Path Table _ _ Walk Member) as Same.
  injection Same as -> -> -> ->.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Old.
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View) in Old.
  injection Old as <- <-.
  exists front,prior,tau,h,cmd,K,M,d,t,fs,y,returned,back,gap,picks,saved,p,resume,F,mid,ev,rest.
  exact (conj Part (conj Head (conj Body (conj Gap (conj Tail (conj Walk
    (conj Call (conj View (conj (conj Probe Frame) More))))))))).
Qed.

Lemma frame_of_probe : forall i first x post z owner,
  G.observed_frame i first owner Linear.empty ->
  completed_probe i first x post z owner -> framed_probe i first x post z owner.
Proof.
  intros * (events & sigma & storage & raw & J & N & n & Path & Table & At & bound & Frame) Probe.
  exists bound. refine (frame_of_probe_at _ _ _ _ _ _ _ _ _ _ Probe).
  exists events,sigma,storage,raw,J,N,n. exact (conj Path (conj Table (conj At Frame))).
Qed.

Definition queries_completed i init es z :=
  forall pre x post first owner n b s, es = pre ++ post -> runs (initial i init) pre x ->
    snd x = (A.outside b s first,0) -> G.until_member i first x post z owner n ->
    completed_probe i first x post z owner.

Lemma completed_before_request : forall i init es R b site u tau q f K own h,
  let current := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site current) current [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  queries_completed i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior Request.
  destruct Request as (v & l & term & ds & k & steps & r & w & op & a & sigma & held & mem & J &
    Get & Hit & Ask & _).
  assert (End : at_client z current) by (exists site;reflexivity).
  intros pre x post first owner n armed old Cut Start Here
    (front & [u0 v0] & suffix & picks & h0 & cmd & K0 & M & d &
      Split & Before & After & At & Walk & Table & Seen & Probe & Live).
  destruct (client_gap _ _ _ Walk _ _ _ _ Here Before) as [_ (flag & s & Shape)].
  assert (Call : calling (snd (u0,v0)) = Some (at_host i picks owner h0 cmd K0)).
  { rewrite Shape. cbn [calling A.outside]. now rewrite Table. }
  destruct suffix as [|e suffix].
  { assert (Eqz : (u0,v0) = z) by (inversion After;reflexivity).
    rewrite Eqz in At. destruct End as [t Last], At as [t0 Now].
    rewrite Last in Now.
    assert (Same : current = at_host i picks owner h0 cmd K0) by congruence.
    rewrite <- Same in Table. discriminate Table. }
  destruct (member_until_client _ _ _ _ _ _ After Call End)
    as (t & fs & y & tail & returned & back & num & Found & Part & Body & Tail & Text &
      AtBack & Saved & Idle & Done & Time).
  assert (Lt : List.length (pre ++ front) < List.length es)
    by (rewrite Cut,Split,!length_app;cbn [List.length];lia).
  assert (Read : mutates cmd = false).
  { destruct (proj1 Probe) as [(addr & key & resume & -> & _)|(addr & resume & -> & _)];reflexivity. }
  destruct cmd;try discriminate Table.
  match type of Read with mutates (Invoke ?id ?args ?k0) = _ =>
    destruct (prior_link (NativeUnrTableSecured.storage_at_launch NativeUnrTableCacheTag.launched_cache)
      i init _ Ready Ow Fit Earlier Prior _ _ _ picks owner h0 K0 id args k0 Lt
      (routed_join _ _ _ _ _ Start Before) Call) as (pi & Past & View & Owned & Link);
    destruct (read_flags i picks owner h0 K0 id args k0 Read) as [Off No]
  end.
  pose proof (NativeUnrTableCombination.running_view i picks owner h0 _ K0 _ Seen) as Eq.
  rewrite Eq in Link.
  destruct (probe_reply i _ picks owner h0 K0 _ M d t fs returned back Seen Probe Link Found Text)
    as (gap & tau1 & saved & p & resume & F & T & g & ToEnd & Passive & Empty & Resume).
  specialize (Time No). subst num. rewrite Off in AtBack.
  assert (Free : delivered false (AtClient returned back) = false)
    by (unfold delivered;destruct (snd (snd back));reflexivity).
  rewrite Free in AtBack.
  destruct (G.client_cut _ _ _ ToEnd y _ z Tail ltac:(exists returned;rewrite AtBack;reflexivity))
    as [(mid & rem & Cut2 & Gap & Rest & AtEnd)|(last & after & Eq2 & More & [s0 Where] & Left & Right)].
  2: { destruct End as [t0 Last]. rewrite Where in Last.
       assert (Same : last = current) by congruence. subst last.
       unfold effects in Passive. rewrite Eq2,flat_map_app in Passive. apply app_eq_nil in Passive as [_ None].
       exfalso. exact (no_read_before_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Right None eq_refl). }
  destruct rem as [|ev rest].
  { assert (Eqz : mid = z) by (inversion Rest;reflexivity).
    rewrite Eqz in AtEnd. destruct End as [t0 Last], AtEnd as [t1 There].
    rewrite Last in There. discriminate. }
  destruct (client_gap _ _ _ ToEnd _ _ _ _ AtBack Gap) as [_ (bool0 & s0 & Next)].
  exists front,(u0,v0),picks,h0,(Invoke i0 args k0),K0,M,d,t,fs,y,returned,back,
    gap,tau1,saved,p,resume,F,mid,ev,rest.
  split;[now rewrite Split,Part,Cut2|].
  refine (conj Before (conj Body (conj Gap (conj Rest (conj Walk (conj Call (conj Seen (conj Probe
    (conj Link (conj Found (conj Text (conj Saved (conj AtBack (conj ToEnd (conj Passive _))))))))))))))).
  assert (Query : calling (snd mid) = Some (at_host i tau1 owner saved (Invoke 134 [RLoc p] resume) F))
    by (rewrite Next;reflexivity).
  split;[exact Query|].
  exists T,g. refine (end_before_load i init es z Ready Ow Fit Earlier Prior (((pre ++ front) ++ fs) ++ gap)
    mid ev rest current tau1 owner saved p resume F T g _ _ Rest Query End Empty _ _).
  - rewrite Cut,Split,Part,Cut2,!app_assoc. reflexivity.
  - eapply routed_join;[|exact Gap]. eapply routed_join;[|exact Body]. exact (routed_join _ _ _ _ _ Start Before).
  - intros y0 suffix0 out. exact (continue_probe i tau own h q f K v l term ds k z
      (Invoke i0 args k0) M tau1 owner saved p resume F g y0 suffix0 out Get Hit Ask End Resume).
Qed.

Lemma guard_request : forall i tau own h q f K v l x ds resume z owner k F M n j args,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds resume -> at_client z current -> G.guard_tail i z owner k F M n j args ->
  False.
Proof.
  intros * Get Hit Ask [s End]
    (p & after & rho & out & handler & ret & rows & locals & d & [s0 Here] & More & Reply & Later & Args & Tail).
  rewrite End in Here. assert (Same : p = current) by congruence. subst p.
  destruct Tail as [(result & Walk & Seen & Payment)|(pc & pl & ps & goal & facts & Walk & Seen & No)].
  - destruct (charged_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Walk More
      ltac:(destruct result as [r|e];[cbn [ends];rewrite Reply|];exact I))
      as (rest & Eq). exact (Payment _ _ _ Eq).
  - assert (Open : after_charge (at_host i rho owner out (launch_builder pc pl ps goal facts ret)
        (system_stack handler n k F))).
    { destruct (NativeUnrTableBuilder.builder_invoke pc pl ps goal facts arithmetic_kind None
        (after_builder arithmetic_kind) ret (at_cell 0) 0 0) as (read & Eq & _).
      unfold launch_builder. rewrite Eq. exact I. }
    destruct (charged_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Walk More Open)
      as (rest & Eq). exact (False_rect _ (No _ _ _ Eq)).
Qed.

From CppL Require Import NativeKernelInterface NativeKernelEncoding NativeUnrTableBuildProposition
  NativeUnrTableBuildSystem NativeUnrTablePathStep NativeUnrTableClientPath.
From CppL Require NativeKernelLinearSystemMain NativeKernelLinearSystem NativeKernelTrees
  NativeUnrTablePathState NativeKernelLinear NativeUnrTableBuilder NativeUnrBufferClient.

From CppL Require NativeUnrTablePathSingleton.
Local Abbreviation actual_client i sigma own h cfg :=
  ((actual i,(sigma,NativeUnrTableClientPath.replay own h cfg)) : B.point).

Definition immediate_read node rs :=
  exists q f K s v ds resume,
    node = Running (Load q f) K s /\ fetch (memory s) q = Some v /\
    NativeCxxLogic.proper v = true /\ expression_load q v = None /\
    f v = Acquire ds resume /\ rs = requests [RequestAt (next s) 0 ds].

Lemma read_charge_path : forall E node rs final events,
  client_trace E node events final -> requests events = rs ->
  immediate_read node rs ->
  exists d ds rest, events = Action Access :: RequestAt d 0 ds :: rest /\ requests rest = [].
Proof.
  intros * Run Paid (q & f & K & s & value & ds & resume & -> & Get & Live & _ & Ask & ->).
  inversion Run as [|? ? ? ? ? _ First Tail];subst;[discriminate Paid|].
  specialize (First 0). cbn [step NativeUnrMachine.perform] in First. rewrite Get in First.
  assert (Go : step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open 0 (Running (Load q f) K s) =
      Some (Action Access,Running (Acquire ds resume) K s)).
  { cbn [step NativeUnrMachine.perform]. rewrite Get. destruct value;rewrite Ask || discriminate;reflexivity. }
  cbn [step NativeUnrMachine.perform] in Go. rewrite Get in Go. rewrite Go in First.
  injection First as <- <-.
  inversion Tail as [|? ? ? rest ? _ Second More];subst;[discriminate Paid|].
  specialize (Second 0). cbn [step NativeUnrMachine.perform] in Second. injection Second as <- _.
  exists (next s),ds,rest. split;[reflexivity|]. now injection Paid.
Qed.

Lemma quiet_before_charge : forall i tau own h q f K v l t fees resume x es z first events final,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  host_walk first events final -> requests events = [] -> after_charge final ->
  exists mid rest, es = events ++ rest /\ runs x events mid /\ runs mid rest z /\ at_client mid final.
Proof.
  intros * Get Hit Ask [s End] Run Begin Walk Quiet Later.
  destruct (G.client_cut _ _ _ Walk x es z Run Begin)
    as [Done|(pt & after & Split & More & [site Past] & Left & Right)];[exact Done|].
  rewrite End in Past. assert (Same : pt = current) by congruence. subst pt.
  destruct (charged_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Right More Later)
    as (tail & Paid).
  unfold requests in Quiet. rewrite Split,flat_map_app in Quiet. apply app_eq_nil in Quiet as [_ Empty].
  rewrite Paid in Empty. discriminate Empty.
Qed.

Lemma through_charge : forall i tau own h q f K v l t ds resume z y suffix
    sigma owner storage node final rs,
  let current := at_host i tau own h (Load q f) K in
  let before := actual_client i sigma owner storage node in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current ->
  runs y suffix z -> at_client y before -> client_at i before (sigma,node) ->
  live_client final -> (forall saved, after_charge (actual_client i sigma owner saved final)) ->
  passage (actual i) rs node final -> (rs = [] \/ immediate_read node rs) ->
  exists events mid rem out, let later := actual_client i sigma owner out final in
    suffix = events ++ rem /\ runs y events mid /\ runs mid rem z /\
    at_client mid later /\ host_walk before events later /\ client_at i later (sigma,final).
Proof.
  intros * Get Hit Ask [mark End] Run Arrived Seen Live Later Text Charges.
  destruct (Text (turn (actual i))) as (events & Trace & Paid).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Trace
    by (destruct (actual i);reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client _ _ _ _ _ _ _ Trace Live Seen)
    as (out & Walk & _ & After).
  destruct (G.client_cut _ _ _ Walk y suffix z Run Arrived)
    as [(mid & rem & Cut & Prefix & Suffix & Here)|(pt & after & Eq & More & [s0 Here] & Left & Right)].
  - exists events,mid,rem,out. exact (conj Cut (conj Prefix (conj Suffix (conj Here (conj Walk After))))).
  - rewrite End in Here. assert (Same : pt = current) by congruence. subst pt.
    destruct (charged_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask Right More (Later out))
      as (tail & ->).
    destruct Charges as [->|Bill].
    { unfold requests in Paid. rewrite Eq,flat_map_app in Paid. apply app_eq_nil in Paid as [_ Bad]. discriminate. }
    destruct (read_charge_path _ _ _ _ _ Trace Paid Bill) as (d & fee & rest & Path & Free).
    rewrite Path in Eq. destruct suffix as [|a [|b post]].
    + assert (Name : before = current) by (inversion Left;unfold before,current;congruence). rewrite Name in Seen.
      destruct Bill as (p & k & J & s & val & _ & _ & -> & Read & _ & No & _).
      change (client_at i current (sigma,Running (Load p k) J s)) in Seen.
      destruct Seen as ([_ Base] & _). cbn [snd] in Base. inversion Base. subst.
      rewrite Get in Read. injection Read as Eqv. rewrite <- Eqv,Hit in No. discriminate.
    + discriminate.
    + injection Eq as _ _ Rest. unfold requests in Free. rewrite Rest,flat_map_app in Free.
      apply app_eq_nil in Free as [_ Bad]. discriminate.
Qed.


From CppL Require Import NativeUnrTableBuildRequest NativeUnrTablePathRepeat
  NativeUnrTableRegistrationConstrain NativeUnrTableBuildUnknown.
From CppL Require NativeUnrRun NativeUnrMarks NativeKernelSubtractDiagnostic NativeCxxHeapLogic.
Import BodySteps.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Lemma false_fee : forall E a p k K M n,
  let c := proposition_call false a p k in let cost := diagnostic_cost (S n) false_message in
  fetch M p = Some (enc_of_prop Syntax.PFalse) ->
  exists q f J s,
    let mid := Running (Load q f) J s in
    passage E [] (Running c K (State M n)) mid /\ immediate_read mid cost /\
    passage E cost mid (ends k K (State M (diagnostic_clock E (S n) false_message)) (false_result E n)).
Proof.
  intros * Arg.
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 5 (VObj C_Falsity [])))
    by (eapply NativeCxxLogic.fetch_member;[exact Arg|reflexivity]).
  do 4 eexists. split.
  { unfold c,proposition_call; nested_call; expose_source.
    eapply pass_peek;[exact Arg|reflexivity|expose_source].
    eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
    apply pass_begin. expose_source.
    apply resting. }
  split.
  - do 4 eexists. exists (VPtr None). do 2 eexists. split;[reflexivity|].
    split;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|]. split;[reflexivity|]. split;[reflexivity|].
    split;[lazymatch goal with |- ?lhs = ?rhs => let hd := eval hnf in lhs in change (hd = rhs) end;reflexivity|reflexivity].
  - repeat (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    unfold cost,diagnostic_cost,diagnostic_clock,false_result.
    apply pass_acquire. cbn [born memory next].
    destruct (serve E (S n) 0 [Text (String.length false_message)]) eqn:Serve.
    + apply pass_drop. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));[exact I|intros;reflexivity].
    + expose_source.
      eapply (passage_join E [] _ _ [] _
        (report_reply E false_message ((n,Cell 0 (VPtr None))::M) (S (S n)) (Automatic n::Caller k::K) _)).
      expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.

From Stdlib Require Import String.
From CppL Require Import NativeKernelProgram NativeUnrTableRegistrationBound NativeUnrTableCompared NativeUnrTableBuildFacts NativeCxxSyntax NativeUnrTableBuildProposition.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma after_quiet : forall E x y z rs,
  passage E [] x y -> passage E rs x z -> rs <> [] -> passage E rs y z.
Proof.
  intros * Prefix Body SomeFee u.
  destruct (Prefix u) as (es & Steps & Quiet), (Body u) as (fs & Run & Cost).
  clear Prefix Body. revert fs Run Cost.
  induction Steps as [|x e t es y Plain One Tail IH];intros fs Run Cost.
  - exists fs. now split.
  - inversion Run as [|? f v rest ? Safe First More];subst;[contradiction|].
    specialize (One 0). specialize (First 0). rewrite One in First. injection First as <- <-.
    change (question e ++ requests es = []) in Quiet.
    apply app_eq_nil in Quiet as [NonePaid MoreQuiet].
    apply (IH MoreQuiet rest More).
    change (requests rest = question e ++ requests rest). now rewrite NonePaid.
Qed.

Definition local_payment E node rs :=
  rs = [] \/ exists p g F s, let here := Running (Load p g) F s in
    passage E [] node here /\ immediate_read here rs.

Lemma through_payment : forall i tau own h q f K v l t ds resume z y suffix
    sigma owner storage node final rs,
  let current := at_host i tau own h (Load q f) K in
  let before := actual_client i sigma owner storage node in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current ->
  runs y suffix z -> at_client y before -> client_at i before (sigma,node) ->
  live_client final -> (forall saved, after_charge (actual_client i sigma owner saved final)) ->
  passage (actual i) rs node final -> local_payment (actual i) node rs ->
  exists events mid rem out, let later := actual_client i sigma owner out final in
    suffix = events ++ rem /\ runs y events mid /\ runs mid rem z /\
    at_client mid later /\ host_walk before events later /\ client_at i later (sigma,final).
Proof.
  intros * Get Hit Ask End Run Begin Seen Live Later Text [Quiet|(p & g & F & s & Head & Fee)].
  - exact (through_charge i tau own h q f K v l t ds resume z y suffix sigma owner storage
      node final rs Get Hit Ask End Run Begin Seen Live Later Text (or_introl Quiet)).
  - set (next := Running (Load p g) F s).
    destruct (through_charge i tau own h q f K v l t ds resume z y suffix sigma owner storage
      node next [] Get Hit Ask End Run Begin Seen I ltac:(intros;exact I) Head (or_introl eq_refl))
      as (pre & x & tail & saved & Cut & Prefix & Rest & Here & Walk & View).
    assert (Paid : rs <> []).
    { destruct Fee as (p0 & g0 & K0 & s0 & val & costs & reply & _ & _ & _ & _ & _ & ->).
      discriminate. }
    destruct (through_charge i tau own h q f K v l t ds resume z x tail sigma owner saved
      next final rs Get Hit Ask End Rest Here View Live Later (after_quiet _ _ _ _ _ Head Text Paid)
      (or_intror Fee)) as (events & mid & rem & out & Split & Path & More & Where & Go & At).
    exists (pre ++ events),mid,rem,out. split;[now rewrite Cut,Split,app_assoc|].
    exact (conj (routed_join _ _ _ _ _ Prefix Path) (conj More (conj Where
      (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go) At)))).
Qed.

Definition reported_failure ret (k : rv -> command) :=
  forall E F M d,
    let err := NativeKernelSubtractDiagnostic.malformed false_message in
    let rs := copy_request err (S d) in
    exists q f K s, let mid := Running (Load q f) K s in
      passage E [] (Running (k (rejected err)) F (State M d)) mid /\
      immediate_read mid rs /\
      passage E rs mid (ends (fun v => ret (CReturn v)) F (State M (after err (S d)))
        (translation_failure E d err)).

Definition reports_to (k : rv -> command) :=
  forall E F M d err, core_error err ->
    local_payment E (Running (k (rejected err)) F (State M d)) (copy_request err (S d)) /\
    forall owner rho saved, after_charge ((E,(rho,H.PRunning (k (rejected err)) F owner saved)) : B.point).

Lemma paid_report : forall k, error_source k -> reports_to k.
Proof.
  intros k Source E F M d err Error.
  destruct (Source E F M d err Error) as [Plain Receipt].
  split.
  - destruct Receipt as [None|(q & f & K & s & fees & resume & Head & Read & Proper & Acquire & Price)].
    + now left.
    + right. exists q,f,K,s. split;[exact Head|].
      exists q,f,K,s,err,fees,resume. split;[reflexivity|]. split;[exact Read|]. split;[exact Proper|].
      split;[destruct Error as (tag & detail & _ & ->);reflexivity|now split].
  - intros. destruct (k (rejected err));exact Plain.
Qed.

Lemma initial_turn : forall E pc pl ps goal facts a places ret K M n fields,
  let env := in_builder pc pl ps goal facts a in
  let cmd := visit_facts arithmetic_kind env places ret in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  (forall p rest, places = p :: rest -> exists fs, fetch M p = Some (VObj C_Proposition fs)) ->
  exists k,
    passage E [] (Running cmd K (State M n))
      (Running (builder_request a goal places k) K (State M n)) /\
    builder_answer a env places ret k /\ reports_to k /\ (places <> [] -> reported_failure ret k).
Proof.
  intros * Builder Bound.
  destruct (reporting_turn E pc pl ps goal facts a places ret K M n fields Builder Bound)
    as (k & Dispatch & Reply & Source).
  pose proof (paid_report _ Source) as Reports.
  exists k. refine (conj Dispatch (conj Reply (conj Reports _))).
  intros _ R F L d err rs.
  assert (Error : core_error err) by (exists 6%Z,false_message;split;[lia|reflexivity]).
  destruct (Reports R F L d err Error) as [[Empty|(q & f & J & s & Head & Fee)] _];[discriminate Empty|].
  exists q,f,J,s. split;[exact Head|]. split;[exact Fee|].
  exact (after_quiet _ _ _ _ _ Head (proj2 Reply R F L d err Error) ltac:(discriminate)).
Qed.

From CppL Require NativeUnrTableArguments.
Lemma false_answer : forall i tau own h q f K v l t ds resume z y suffix
    rho owner out a p k J M n ret,
  let c := proposition_call false a p k in let first := at_host i rho owner out c J in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current ->
  runs y suffix z -> at_client y first -> client_at i first (rho,Running c J (State M n)) ->
  fetch M p = Some (enc_of_prop Syntax.PFalse) -> reported_failure (fun u => Leave (ret u)) k ->
  exists events mid rem held d answer,
    let send := fun u => Leave (ret (CReturn u)) in
    let final := response_point (actual i) rho owner held send J answer 0 in
    suffix = events ++ rem /\ runs y events mid /\ runs mid rem z /\ at_client mid final /\
    host_walk first events final /\ client_at i final (rho,ends send J (State M d) answer) /\
    n <= d /\ (forall e, answer = NativeUnrTableLogic.Thrown e -> NativeCxxLogic.only_allocation e).
Proof.
  intros * Get Hit Ask At Run Begin Seen Read Reply.
  destruct (false_fee (actual i) a p k J M n Read) as (p0 & f0 & J0 & s0 & Enter & Fee & Later).
  destruct (through_charge i tau own h q f K v l t ds resume z y suffix rho owner out
    (Running c J (State M n)) (Running (Load p0 f0) J0 s0) [] Get Hit Ask At Run Begin Seen I ltac:(intros;exact I) Enter (or_introl eq_refl))
    as (pre & x & tail & saved & Cut & Prefix & Rest & Here & Walk & View).
  unfold diagnostic_clock,false_result in Later.
  destruct (serve (actual i) (S n) 0 [Text (String.length false_message)]) as [ex|] eqn:Serve.
  - destruct (through_charge i tau own h q f K v l t ds resume z x tail rho owner saved
      (Running (Load p0 f0) J0 s0) (ends k J (State M (S (S n))) (NativeUnrTableLogic.Thrown ex)) _ Get Hit Ask At Rest Here View I ltac:(intros;exact I) Later (or_intror Fee))
      as (events & mid & rem & held & Part & Head & End & There & Steps & Image).
    exists (pre ++ events),mid,rem,held,(S (S n)),(NativeUnrTableLogic.Thrown ex).
    split;[now rewrite Cut,Part,app_assoc|].
    refine (conj (routed_join _ _ _ _ _ Prefix Head) (conj End (conj There
      (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Steps) (conj Image (conj _ _)))))).
    + lia.
    + intros e Eq. injection Eq as <-. exact (serve_kind _ _ _ _ _ Serve).
  - destruct (Reply (actual i) J M (S (S (S n)))) as (p1 & f1 & J1 & s1 & Error & Pay & LeaveError).
    pose proof (passage_join _ _ _ _ [] _ Later Error) as Report. rewrite app_nil_r in Report.
    destruct (through_charge i tau own h q f K v l t ds resume z x tail rho owner saved
      (Running (Load p0 f0) J0 s0) (Running (Load p1 f1) J1 s1) _ Get Hit Ask At Rest Here View I ltac:(intros;exact I) Report (or_intror Fee))
      as (front & y0 & suffix0 & out0 & Part & Body & Last & Loc & Run0 & Read0).
    set (err := NativeKernelSubtractDiagnostic.malformed false_message).
    set (d := after err (S (S (S (S n))))).
    set (answer := translation_failure (actual i) (S (S (S n))) err).
    fold err in LeaveError. fold d in LeaveError. fold answer in LeaveError.
    destruct (through_charge i tau own h q f K v l t ds resume z y0 suffix0 rho owner out0
      (Running (Load p1 f1) J1 s1) (ends (fun v => Leave (ret (CReturn v))) J (State M d) answer) _ Get Hit Ask At Last Loc Read0 ltac:(destruct answer;exact I)
      ltac:(intros;destruct answer;exact I) LeaveError (or_intror Pay))
      as (events & mid & rem & held & Split & Head & End & There & Steps & Image).
    exists (pre ++ front ++ events),mid,rem,held,d,answer.
    split;[rewrite Cut,Part,Split;now repeat rewrite app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Prefix (routed_join _ _ _ _ _ Body Head))|].
    split;[exact End|]. split;[destruct answer;exact There|].
    split.
    { pose proof (NativeUnrTableArguments.walks_together _ _ _ Walk _ _
        (NativeUnrTableArguments.walks_together _ _ _ Run0 _ _ Steps)) as All.
      destruct answer;exact All. }
    split;[destruct answer;exact Image|]. split.
    + unfold d,after. destruct (owns_storage err);lia.
    + intros e Eq. unfold answer,translation_failure,refusal in Eq.
      destruct (owns_storage err);[|discriminate].
      destruct (serve (actual i) (S (S (S (S n)))) 0 (copy_needs err)) eqn:Charge;[|discriminate].
      injection Eq as <-. exact (serve_kind _ _ _ _ _ Charge).
Qed.

From CppL Require Import NativeUnrTableBuildEqualityInputs NativeUnrTableBuildFactOperands NativeUnrTableRegistrationInput.
From CppL Require NativeKernelLinearMembers Syntax.

Definition direct_normal i y suffix z rho owner storage J M a n refute p k Q :=
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  forall w sign lhs rhs,
    Q = Syntax.PEq (Syntax.TInt w sign) lhs rhs -> (Nat.eqb w 1 && negb sign) = false ->
    exists cl events mid ev rest saved L decls limits G r St,
      let q := equality_part p cl in let H := eq_store M n q w sign in
      let F := equality_frame n (Caller k::J) in let c := S (S (S n)) in
      let term := NativeCxxValue.member q F_lhs in let ty := at_cell (S n) in
      let call := normal_call a term ty c in
      let stack := division_stack c (proposition_lhs refute a p n) F in
      let here := at_host i rho owner saved call stack in
      let newer := frame_at a L c true in
      suffix = events ++ ev :: rest /\ runs y events mid /\ runs mid (ev :: rest) z /\
      requests events = [] /\ host_walk first events here /\ at_client mid here /\
      client_at i here (rho,Running call stack newer) /\
      lookup (root p) M = Some cl /\ took_level a H (S r) L /\
      NativeKernelLinear.builder_at (memory newer) a decls limits G r St /\
      fetch (memory newer) term = Some (enc_of_term lhs) /\ root term < a /\
      NativeKernelTrees.term_fits lhs /\
      NativeKernelLinear.builder_at H a decls limits G (S r) St /\
      fetch (memory newer) ty = Some (NativeUnrTableArguments.type_value w sign).

Lemma after_comparison : forall i tau own h q f K v l t ds resume
    y suffix z first head rho owner held M a n refute p cl k J w sign lhs rhs time decls limits G r St,
  let q0 := equality_part p cl in let N := eq_store M n q0 w sign in
  let F := equality_frame n (Caller k::J) in let command := eq_command refute a p n in
  let start := at_host i rho owner held command F in
  let term := NativeCxxValue.member q0 F_lhs in let ty := at_cell (S n) in
  let d := S time in let call := normal_call a term ty d in
  let stack := division_stack d (proposition_lhs refute a p n) F in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current -> runs y suffix z -> at_client y first ->
  host_walk first head start -> requests head = [] ->
  a < n -> client_at i start (rho,Running command F (State N time)) ->
  NativeKernelLinear.builder_at N a decls limits G (S r) St ->
  fetch M q0 = Some (eq_value w sign lhs rhs) -> root p < a -> NativeKernelTrees.term_fits lhs ->
  exists events mid ev rem saved L,
    let here := at_host i rho owner saved call stack in let newer := frame_at a L d true in
    suffix = events ++ ev :: rem /\ runs y events mid /\ runs mid (ev :: rem) z /\
    requests events = [] /\ host_walk first events here /\ at_client mid here /\
    client_at i here (rho,Running call stack newer) /\ took_level a N (S r) L /\
    NativeKernelLinear.builder_at (memory newer) a decls limits G r St /\
    fetch (memory newer) term = Some (enc_of_term lhs) /\ root term < a /\
    fetch (memory newer) ty = Some (NativeUnrTableArguments.type_value w sign).
Proof.
  intros * Get Hit Ask End Run Begin Walk Free Born Seen Current Eq Low Size.
  assert (Back : root p < n) by (lia).
  set (invoke := builder_value a term ty (proposition_lhs refute a p n)).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fields & Value).
  pose proof (NativeUnrTableBuildEqualityInputs.first_operand (actual i) refute a p n M q0 w sign F
    time fields Value) as Arg.
  assert (EqN : fetch N q0 = Some (eq_value w sign lhs rhs)).
  { unfold N,eq_store,eq_memory. change (root q0 < n) in Back.
    rewrite !NativeCxxLogic.fetch_there by lia. exact Eq. }
  assert (Input : fetch N term = Some (enc_of_term lhs)).
  { eapply NativeCxxLogic.fetch_member;[exact EqN|reflexivity]. }
  set (initial := (rho,Running command F (State N time))).
  destruct (client_progress i initial [] (turn (actual i)) rho owner held command F N time (fun _ => invoke) F
    (State N d) (NativeUnrTableLogic.Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Arg)
    as (pre & out & live & _ & Free' & Operand & _ & Here).
  destruct (activate_client i (turn (actual i)) rho owner a term (at_cell (S n))
    (proposition_lhs refute a p n) F N d decls limits G (S r) St lhs w sign
    (running_below _ _ _ _ _ _ _ _ Here) Current Input (NativeCxxLogic.fetch_here _ _ _ [] _))
    as (L & Take & Model & Away & Path).
  destruct (Path live Here) as (es & last & saved & Walk' & _ & Free'' & _ & Done).
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Walk _ _
    (NativeUnrTableArguments.walks_together _ _ _ Operand _ _ Walk')) as All.
  assert (Quiet : requests (head ++ out ++ last) = []).
  { unfold requests in *. now rewrite !flat_map_app,Free,Free',Free''. }
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Run Begin All Quiet I) as (mid & rem & Cut & Prefix & Suffix & Arrived).
  destruct rem as [|ev rem].
  { assert (Eqz : mid = z) by (inversion Suffix;reflexivity).
    rewrite Eqz in Arrived. destruct End as [s Last], Arrived as [s0 Now].
    rewrite Last in Now. discriminate Now. }
  exists (head ++ out ++ last),mid,ev,rem,saved,L.
  refine (conj Cut (conj Prefix (conj Suffix (conj Quiet (conj All (conj Arrived
    (conj Done (conj Take (conj Model _))))))))).
  refine (conj (Away term _ (Nat.lt_neq _ _ Low) Input) (conj Low _)).
  apply Away;[change (S n <> a);lia|exact (NativeCxxLogic.fetch_here _ _ _ [] _)].
Qed.


Lemma normal_before_charge : forall i tau own h q f K v l t ds resume
    y suffix z rho owner storage J M a n refute p k Q decls limits G r St,
  let c := proposition_call refute a p k in let first := at_host i rho owner storage c J in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current -> runs y suffix z -> at_client y first ->
  a < n -> client_at i first (rho,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a decls limits G (S r) St ->
  fetch M p = Some (enc_of_prop Q) -> root p < a -> NativeKernelTrees.prop_fits Q ->
  direct_normal i y suffix z rho owner storage J M a n refute p k Q.
Proof.
  intros * Get Hit Ask End Run Begin Born Site Builder Read Low Fits w sign lhs rhs Eq Bit.
  subst Q. destruct Fits as (Width & Size & Other).
  set (F := equality_frame n (Caller k::J)).
  assert (Back : root p < n) by (lia).
  destruct (direct_equality_entry (actual i) refute a p k J M n w sign lhs rhs Back Read Bit)
    as (cl & Look & Eq & Enter).
  set (q0 := equality_part p cl) in *. set (N := eq_store M n q0 w sign) in *.
  set (command := eq_command refute a p n) in *.
  set (origin := (rho,Running c J (State M n))).
  destruct (client_progress i origin [] (turn (actual i)) rho owner storage c J M n (fun _ => command)
    F (State N (S (S n))) (NativeUnrTableLogic.Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Site Enter)
    as (steps & head & held & _ & Free & Walk & _ & Seen).
  assert (Current : NativeKernelLinear.builder_at N a decls limits G (S r) St).
  { unfold N,eq_store,eq_memory. do 2 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]).
    exact Builder. }
  destruct (after_comparison i tau own h q f K v l t ds resume
    y suffix z first head rho owner held M a n refute p cl k J w sign lhs rhs (S (S n)) decls limits G r St
    Get Hit Ask End Run Begin Walk Free Born Seen Current Eq Low Size)
    as (events & mid & ev & rem & saved & L & Cut & Prefix & Suffix & Quiet &
      All & Arrived & Done & Take & Model & Term & LowTerm & TypeRead).
  exists cl,events,mid,ev,rem,saved,L,decls,limits,G,r,St.
  refine (conj Cut (conj Prefix (conj Suffix (conj Quiet (conj All (conj Arrived
    (conj Done (conj Look (conj Take (conj Model _)))))))))).
  exact (conj Term (conj LowTerm (conj Size (conj Current TypeRead)))).
Qed.

Definition rejection_blocked i y suffix z first owner k J M n :=
  forall pre mid rest rho saved d err,
    let target := at_host i rho owner saved (k (rejected err)) J in
    n <= d -> core_error err -> suffix = pre ++ rest -> runs y pre mid ->
    runs mid rest z -> at_client mid target -> host_walk first pre target ->
    client_at i target (rho,Running (k (rejected err)) J (State M d)) -> False.

Lemma rejected_suffix : forall i y suffix z first owner k J M n pre mid rest current,
  rejection_blocked i y suffix z first owner k J M n ->
  suffix = pre ++ rest -> runs y pre mid -> host_walk first pre current ->
  rejection_blocked i mid rest z current owner k J M n.
Proof.
  intros * Block -> Prefix Walk gap x tail rho out d err target Low Error Split Head After At Body.
  refine (Block (pre ++ gap) x tail rho out d err Low Error _
    (routed_join _ _ _ _ _ Prefix Head) After At
    (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Body)).
  now rewrite Split,app_assoc.
Qed.
From CppL Require NativeUnrTableBuildBoundary.
Module Boundary := NativeUnrTableBuildBoundary.

Definition open_builder i x es z first owner ret J M a :=
  exists K N cl, J = Automatic a::K /\ M = (a,cl)::N /\
    forall events mid tail rho held cell result d,
      let leave := fun v => Leave (ret (CReturn v)) in
      let final := response_point (actual i) rho owner held leave J result 0 in
      (forall e, result = NativeUnrTableLogic.Thrown e -> NativeCxxLogic.only_allocation e) ->
      a < d -> es = events ++ tail -> runs x events mid -> runs mid tail z ->
      at_client mid final -> host_walk first events final ->
      client_at i final (rho,ends leave J (State ((a,cell)::N) d) result) -> False.

Lemma open_builder_suffix : forall i x es z first owner ret J M a gap mid rest later,
  open_builder i x es z first owner ret J M a ->
  es = gap ++ rest -> runs x gap mid -> host_walk first gap later ->
  open_builder i mid rest z later owner ret J M a.
Proof.
  intros * (K & N & cl & Frames & Heap & Open) -> Head Steps.
  exists K,N,cl. split;[exact Frames|]. split;[exact Heap|].
  intros events pt rem rho held cell result d leave final Good Low Part Before After Here Walk Seen.
  refine (Open (gap ++ events) pt rem rho held cell result d Good Low _
    (routed_join _ _ _ _ _ Head Before) After Here (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ Walk) Seen).
  now rewrite Part,app_assoc.
Qed.

Lemma no_final_value : forall i tau own h q f K v l t fees resume x es z
    sigma owner storage a ret J M n ds limits G r St,
  let c := final_value a (fun u => Leave (ret u)) in let first := at_host i sigma owner storage c J in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  open_builder i x es z first owner ret J M a -> False.
Proof.
  intros * Get Hit Ask End Run Begin Site Model (F & N & cell & Frames & Heap & Open).
  subst J M.
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Model) as (obj & Found).
  pose proof (running_below _ _ _ _ _ _ _ _ Site _ _ Found) as Low.
  destruct (system_before_leave (actual i) N n a cell ds limits G r St ret F Model)
    as (value & cl & Move & Object).
  set (leave := fun z0 => Leave (ret (CReturn z0))).
  set (result := system_ok value).
  destruct (through_charge i tau own h q f K v l t fees resume z x es sigma owner storage
    (Running c (Automatic a::F) (State ((a,cell)::N) n))
    (ends leave (Automatic a::F) (State ((a,cl)::N) n) result) []
    Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Move (or_introl eq_refl))
    as (gap & pt & rem & saved & Cut & Prefix & Rest & Here & Walk & View).
  exact (Open gap pt rem sigma saved cl result n ltac:(intros e Bad;discriminate Bad)
    Low Cut Prefix Rest Here Walk View).
Qed.

Definition translation_by i y suffix z rho owner storage J M a context limit ps goal facts ret
    (check : point -> list event -> NativeUnrBufferMachine.hstore -> bool -> place -> (rv -> command) -> Syntax.prop -> Prop) :=
  exists gap mid ev rest out places k refute p Q,
    let start := NativeUnrTableBuilder.builder_live context limit ps goal facts
      (after_builder arithmetic_kind) ret (at_cell a) in
    let cmd := proposition_call refute a p k in let next := at_host i rho owner out cmd J in
    suffix = gap ++ ev::rest /\ requests gap = [] /\
    runs y gap mid /\ runs mid (ev::rest) z /\
    host_walk (at_host i rho owner storage start J) gap next /\ at_client mid next /\
    client_at i next (rho,Running cmd J (State M (S a))) /\
    builder_request a goal places k = cmd /\
    builder_answer a (in_builder context limit ps goal facts a) places (fun u => Leave (ret u)) k /\
    fetch M p = Some (enc_of_prop Q) /\ root p < a /\
    NativeKernelTrees.prop_fits Q /\ NativeKernelLinearSystem.admitted Q /\
    ((places = [] /\ refute = true /\ p = goal) \/
      exists tail, places = p :: tail /\ refute = false) /\
    reports_to k /\ (places <> [] -> reported_failure (fun u => Leave (ret u)) k) /\
    Boundary.remaining_facts a M (List.length places) (in_builder context limit ps goal facts a) places /\
    check mid (ev :: rest) out refute p k Q.

Definition translation_selection (check : bool) i y suffix z rho owner storage J M a context limit ps goal facts ret :=
  translation_by i y suffix z rho owner storage J M a context limit ps goal facts ret
    (fun mid events out refute p k Q => check = true -> Q <> Syntax.PFalse /\
      rejection_blocked i mid events z (at_host i rho owner out (proposition_call refute a p k) J)
        owner k J M (S a) /\
      open_builder i mid events z (at_host i rho owner out (proposition_call refute a p k) J)
        owner ret J M a).

Definition selected_normal i y suffix z rho owner storage J M a context limit ps goal facts ret :=
  translation_by i y suffix z rho owner storage J M a context limit ps goal facts ret
    (fun mid events out refute p k Q =>
      Q <> Syntax.PFalse /\
      rejection_blocked i mid events z (at_host i rho owner out (proposition_call refute a p k) J)
        owner k J M (S a) /\
      open_builder i mid events z (at_host i rho owner out (proposition_call refute a p k) J)
        owner ret J M a /\
      (exists decls limits G r St, NativeKernelLinear.builder_at M a decls limits G (S r) St) /\
      direct_normal i mid events z rho owner out J M a (S a) refute p k Q).

Lemma measured_selection : forall i tau own h q f K v l t ds resume
    y suffix z rho owner storage J M a context limit ps goal facts ret decls limits G r St,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current ->
  NativeKernelLinear.builder_at M a decls limits G (S r) St ->
  translation_selection true i y suffix z rho owner storage J M a context limit ps goal facts ret ->
  selected_normal i y suffix z rho owner storage J M a context limit ps goal facts ret.
Proof.
  intros * Get Hit Ask End Builder
    (gap & mid & ev & rest & out & places & k & refute & p & Q &
      Split & Quiet & Prefix & Suffix & Walk & Arrived & Seen & Choice & Answer &
      Read & Prior & Good & Valid & Which & Reports & Report & Remaining & Accepted).
  exists gap,mid,ev,rest,out,places,k,refute,p,Q.
  refine (conj Split (conj Quiet (conj Prefix (conj Suffix (conj Walk (conj Arrived
    (conj Seen (conj Choice (conj Answer (conj Read (conj Prior (conj Good
      (conj Valid (conj Which (conj Reports (conj Report _)))))))))))))))).
  split;[exact Remaining|]. destruct (Accepted eq_refl) as (Allowed & Open & Full).
  split;[exact Allowed|]. split;[exact Open|]. split;[exact Full|].
  split;[exists decls,limits,G,r,St;exact Builder|].
  exact (normal_before_charge i tau own h q f K v l t ds resume
    mid (ev :: rest) z rho owner out J M a (S a) refute p k Q decls limits G r St
    Get Hit Ask End Suffix Arrived (Nat.lt_succ_diag_r a) Seen Builder Read Prior Good).
Qed.

Definition first_translation := translation_selection false.

Lemma start_translation : forall i tau own h q f K v l x ds resume y suffix z
  rho owner storage J M a context limit ps goal facts ret span before Fs remaining w t P obj,
  let current := at_host i tau own h (Load q f) K in
  let start := NativeUnrTableBuilder.builder_live context limit ps goal facts
    (after_builder arithmetic_kind) ret (at_cell a) in
  let here := at_host i rho owner storage start J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds resume -> at_client z current -> runs y suffix z -> at_client y here ->
  client_at i here (rho,Running start J (State M (S a))) ->
  fetch M (at_cell a) = Some (VObj C_Builder obj) ->
  fetch M facts = Some (VSpan span (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M span w ->
  NativeKernelLinearSystemMain.fact_window True span w t before (map enc_of_prop Fs) remaining ->
  root span < a -> fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> NativeKernelLinearSystem.admitted P ->
  every NativeKernelTrees.prop_fits Fs -> every NativeKernelLinearSystem.admitted Fs ->
  first_translation i y suffix z rho owner storage J M a context limit ps goal facts ret.
Proof.
  intros * Get Hit Ask End Run Begin Site Builder Rows Root Window Low Goal Early Fits Ok Sizes All.
  rewrite <- (length_map enc_of_prop Fs) in Rows.
  destruct (enter_facts (actual i) context limit ps goal facts a arithmetic_kind ret J M (S a)
    span before (map enc_of_prop Fs) remaining w t Rows Root Window)
    as (places & Len & Point & Text).
  rewrite length_map in Len.
  assert (Found : forall j p Q, nth_error places j = Some p -> nth_error Fs j = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)).
  { intros j p Q Here Value.
    destruct (Point j p (enc_of_prop Q) Here ltac:(now rewrite nth_error_map,Value)) as (Eq & Access).
    rewrite Eq. now split. }
  assert (Typed : forall p rest, places = p::rest -> exists fs, fetch M p = Some (VObj C_Proposition fs)).
  { intros p tail Head.
    destruct Fs as [|Q Fs];[rewrite Head in Len;discriminate Len|].
    destruct (Found 0 p Q ltac:(rewrite Head;reflexivity) eq_refl) as [_ Read].
    eexists. exact Read. }
  destruct (initial_turn (actual i) context limit ps goal facts a places (fun u => Leave (ret u))
    J M (S a) obj Builder Typed) as (k & Dispatch & Reply & Reports & Report).
  set (cmd := builder_request a goal places k).
  destruct (builder_choice M a goal Fs P places 0 k Goal Early Fits Ok Sizes All Len Found)
    as (refute & p & Q & Choice & Read & Prior & Good & Valid & Which).
  destruct (client_progress i (rho,Running start J (State M (S a))) [] (turn (actual i)) rho owner storage
    start J M (S a) (fun _ => cmd) J (State M (S a)) (NativeUnrTableLogic.Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate Lost]) Site
    (passage_join _ _ _ _ _ _ Text Dispatch))
    as (es & gap & out & _ & Quiet & Walk & _ & Seen).
  change (host_walk here gap (at_host i rho owner out cmd J)) in Walk.
  change (client_at i (at_host i rho owner out cmd J) (rho,Running cmd J (State M (S a)))) in Seen.
  unfold cmd in Walk,Seen. rewrite Choice in Walk,Seen.
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Run Begin Walk Quiet I) as (mid & rem & Cut & Prefix & Suffix & Arrived).
  destruct rem as [|ev rem].
  { assert (Eqz : mid = z) by (inversion Suffix;reflexivity).
    rewrite Eqz in Arrived. destruct End as [s Last], Arrived as [s0 Here].
    rewrite Last in Here. discriminate Here. }
  exists gap,mid,ev,rem,out,places,k,refute,p,Q.
  refine (conj Cut (conj Quiet (conj Prefix (conj Suffix (conj Walk (conj Arrived
    (conj Seen (conj Choice (conj Reply (conj Read (conj Prior (conj Good (conj Valid _))))))))))))).
  split.
  2: { split;[exact Reports|]. split;[exact Report|]. split;[|discriminate].
       split;[lia|]. exists context,limit,ps,goal,facts,Fs,P,0.
       exact (conj eq_refl (conj Goal (conj Early (conj Fits
         (conj Ok (conj Sizes (conj All (conj Len Found)))))))). }
  destruct Which as [(-> & -> & _)|(tail & Shape & Flag & _)].
  - left. split;[reflexivity|]. split;[reflexivity|].
    unfold builder_request,proposition_call in Choice. now injection Choice.
  - right. exists tail. exact (conj Shape Flag).
Qed.

From CppL Require NativeUnrTableBuildRequest NativeUnrTableArguments Syntax.

From CppL Require NativeUnrTableCacheOrigin.

Lemma routed_system_exit : forall i init n, ready i -> earlier i init n ->
  forall prefix R b s sigma owner h c K pi events mid rho saved ret F L d result,
  let first := at_host i sigma owner h c K in let start := (sigma,Running c K (src owner h)) in
  let x := (R,(A.outside b s first,0)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let final := response_point (actual i) rho owner saved leave F result 0 in
  let answer := (rho,ends leave F (State L d) result) in
  List.length prefix + List.length events <= n ->
  runs (initial i init) prefix x -> past_to i init pi start -> B.observes i first start ->
  runs x events mid -> at_client mid final -> client_at i final answer ->
  exists policy path, through_call i start policy path answer.
Proof.
  intros * Ready Earlier. intros * Len Begin Past Seen Run Here View.
  destruct (NativeUnrTableCacheOrigin.source_interval i init n Ready Earlier
    x events mid Run prefix pi start Begin Len Past (P.at_client i b s first 0 start Seen))
    as (policy & path & node & _ & Route & Observed).
  destruct (client_state _ _ _ _ (routed_join _ _ _ _ _ Begin Run) _ Here)
    as (flag & old & digits & Eq).
  rewrite Eq in Observed. destruct digits as [|m].
  2: { destruct (proj2 Observed) as (E & picks & held & mem & op & frames & bits & Tick & _).
       destruct result;discriminate Tick. }
  assert (Same : node = answer).
  { unfold answer. refine (G.observed_live i rho owner saved _ node _ _ _);
      destruct result;[exact I|exact I|exact View|exact View|exact (proj1 Observed)|exact (proj1 Observed)]. }
  subst node. exists policy,path. apply keep_course;[exact Route|].
  destruct result;intros [Lost|Lost];discriminate.
Qed.

Definition open_system i x es z owner k K M n args :=
  forall pc goal pl rows locals handler ret a cell result d rho held events mid tail,
    let leave := fun v => Leave (ret (CReturn v)) in
    let frames := Automatic a :: system_stack handler n k K in
    let mem := (a,cell)::system_cells M n rows locals in
    let final := response_point (actual i) rho owner held leave frames result 0 in
    args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] ->
    system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
    (forall e, result = NativeUnrTableLogic.Thrown e -> NativeCxxLogic.only_allocation e) ->
    n < d -> es = events ++ tail -> runs x events mid -> runs mid tail z ->
    at_client mid final -> client_at i final (rho,ends leave frames (State mem d) result) -> False.

Lemma reject_unfinished : forall i tau own h q f K v l t fees resume x es z
    first owner a k J M n env places ret,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> a < n ->
  builder_answer a env places (fun u => Leave (ret u)) k -> reports_to k ->
  open_builder i x es z first owner ret J M a ->
  rejection_blocked i x es z first owner k J M n.
Proof.
  intros * Get Hit Ask End Low Answer Reports Unfinished.
  intros gap pt tail rho saved d err target Time Error Seq Before After At Steps View.
  pose proof (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unfinished Seq Before Steps)
    as (F & N & cell & Frames & Heap & Open).
  set (leave := fun z0 => Leave (ret (CReturn z0))).
  set (answer := translation_failure (actual i) d err).
  set (clock := after err (S d)).
  destruct (Reports (actual i) J M d err Error) as [Fee _].
  pose proof (proj2 Answer (actual i) J M d err Error) as Return.
  destruct (through_payment i tau own h q f K v l t fees resume z pt tail rho owner saved
    (Running (k (rejected err)) J (State M d)) (ends leave J (State M clock) answer)
    _ Get Hit Ask End After At View ltac:(destruct answer;exact I)
    ltac:(intros;destruct answer;exact I) Return Fee)
    as (events & last & rem & held & Part & Body & Rem & There & Text & Done).
  rewrite Heap in Done. refine (Open events last rem rho held cell answer clock _ _ Part Body Rem _ _ _).
  + intros e Eq. unfold answer,translation_failure,refusal in Eq.
    destruct (owns_storage err);[|discriminate].
    destruct (serve (actual i) (S d) 0 (copy_needs err)) eqn:Denied;[|discriminate].
    injection Eq as <-. exact (serve_kind _ _ _ _ _ Denied).
  + unfold clock,after. destruct (owns_storage err);lia.
  + destruct answer;exact There.
  + destruct answer;exact Text.
  + destruct answer;exact Done.
Qed.

Lemma live_request : forall i tau own h q f K v l t fees resume x es z
    sigma owner storage a refute p k J M n env places ret Q ds limits G r St,
  let c := proposition_call refute a p k in let first := at_host i sigma owner storage c J in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop Q) -> (places = [] <-> refute = true) ->
  reports_to k -> (places <> [] -> reported_failure (fun u => Leave (ret u)) k) ->
  open_builder i x es z first owner ret J M a ->
  Q <> Syntax.PFalse /\ rejection_blocked i x es z first owner k J M n.
Proof.
  intros * Get Hit Ask End Run Begin Site Builder Answer Read Which Reports Report Unfinished.
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as (object & Found).
  pose proof (running_below _ _ _ _ _ _ _ _ Site _ _ Found) as Low.
  split.
  - intros ->. destruct refute.
    + destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
      pose proof (proj2 Which eq_refl) as Empty. subst places.
      set (next := final_value a (fun u => Leave (ret u))).
      assert (Go : passage (actual i) [] (Running c J (State M n)) (Running next J (State M (S n)))).
      { exact (passage_join _ [] _ _ [] _
          (NativeUnrTableBuildRequest.false_calls (actual i) a p k J M n true Read)
          (proj1 Answer (actual i) J M n VUnit fields Obj)). }
      destruct (through_charge i tau own h q f K v l t fees resume z x es sigma owner storage
        (Running c J (State M n)) (Running next J (State M (S n))) []
        Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Go (or_introl eq_refl))
        as (gap & pt & rem & saved & Cut & Prefix & Rest & Here & Walk & View).
      exact (no_final_value i tau own h q f K v l t fees resume pt rem z sigma owner saved a ret J M
        (S n) ds limits G r St Get Hit Ask End Rest Here View Builder
        (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unfinished Cut Prefix Walk)).
    + destruct (false_answer i tau own h q f K v l t fees resume z x es sigma owner storage
        a p k J M n ret Get Hit Ask End Run Begin Site Read
        (Report ltac:(intro Empty;pose proof (proj1 Which Empty);discriminate)))
        as (events & last & rem & held & d & result & Part & Body & Rem & There & Text & Done & Time & Only).
      destruct Unfinished as (F & N & cell & Frames & Heap & Open). rewrite Heap in Done.
      exact (Open events last rem sigma held cell result d Only ltac:(lia) Part Body Rem There Text Done).
  - exact (reject_unfinished i tau own h q f K v l t fees resume x es z first owner a k J M n env places ret
      Get Hit Ask End Low Answer Reports Unfinished).
Qed.

Lemma open_translation : forall i tau own h q f K v l t ds resume
    first x es z owner call F M n args pc target pl rows locals handler ret
    head y suffix rho storage a context limit ps goal facts cell decls limits G r St,
  let N := system_cells M n rows locals in
  let U := (a,cell)::N in let J := system_stack handler n call F in
  let begin := NativeUnrTableBuilder.builder_live context limit ps goal facts
    (after_builder arithmetic_kind) ret (at_cell a) in
  let here := at_host i rho owner storage begin (Automatic a::J) in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire ds resume -> at_client z current ->
  open_system i x es z owner call F M n args ->
  args = [RLoc pc; RVal rows; RLoc target; RLoc pl; RVal locals] ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  n < a -> es = head ++ suffix -> runs x head y -> host_walk first head here ->
  NativeKernelLinear.builder_at U a decls limits G r St ->
  first_translation i y suffix z rho owner storage (Automatic a::J) U a context limit ps goal facts ret ->
  translation_selection true i y suffix z rho owner storage (Automatic a::J) U a context limit ps goal facts ret.
Proof.
  intros * Get Hit Ask End Unfinished Args Reply Catch Later Cut Begin Route Builder
    (gap & mid & ev & rest & out & places & k & refute & p & Q &
      Split & Quiet & Prefix & Suffix & Walk & Arrived & Seen & Choice & Answer &
      Read & Prior & Good & Valid & Which & Reports & Report & Remaining & _).
  exists gap,mid,ev,rest,out,places,k,refute,p,Q.
  refine (conj Split (conj Quiet (conj Prefix (conj Suffix (conj Walk (conj Arrived
    (conj Seen (conj Choice (conj Answer (conj Read (conj Prior (conj Good
      (conj Valid (conj Which _)))))))))))))).
  split;[exact Reports|]. split;[exact Report|]. split;[exact Remaining|]. intros _.
  assert (Pending : open_builder i mid (ev :: rest) z
    (at_host i rho owner out (proposition_call refute a p k) (Automatic a::J))
    owner ret (Automatic a::J) U a).
  { exists J,N,cell. split;[reflexivity|]. split;[reflexivity|].
       intros events pt rem sigma saved newer result d leave final GoodResult Low Seq Before After There Steps Done.
       refine (Unfinished pc target pl rows locals handler ret a newer result d sigma saved
         (head ++ gap ++ events) pt rem Args Reply Catch GoodResult ltac:(lia) _
         (routed_join _ _ _ _ _ Begin (routed_join _ _ _ _ _ Prefix Before)) After There Done).
       rewrite Cut,Split,Seq. now repeat rewrite <- app_assoc. }
  assert (Branch : places = [] <-> refute = true).
  { destruct Which as [(-> & -> & _)|(tail & -> & ->)];split;congruence. }
  destruct (live_request i tau own h q f K v l t ds resume mid (ev :: rest) z rho owner out
    a refute p k (Automatic a::J) U (S a) (in_builder context limit ps goal facts a) places ret
    Q decls limits G r St Get Hit Ask End Suffix Arrived Seen Builder Answer Read Branch Reports Report Pending)
    as [Accepted Block].
  exact (conj Accepted (conj Block Pending)).
Qed.

Definition builder_born i first x es z owner k K M n j args :=
  exists pc goal pl rows locals fs mid tau h F context limit ps target facts ret q f count d
    setup before saved after suffix,
    let run := launch_builder context limit ps target facts ret in
    let here := at_host i tau owner h run F in
    let N := system_cells M n rows locals in
    let a := S (S (S (S d))) in
    let value := NativeUnrTableBuilder.empty_builder context limit q f count in
    let live := NativeUnrTableBuilder.builder_live context limit ps target facts (after_builder arithmetic_kind) ret in
    let begin := at_host i tau owner saved (Begin value live) F in
    let final := at_host i tau owner (NativeUnrBufferClient.declared value saved)
      (live (at_cell a)) (Automatic a :: F) in
    j = system_variant /\ args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
    G.reached_declaration i first x es z owner k K M n rows locals /\
    es = fs ++ setup ++ BeginCell value :: suffix /\
    runs x fs mid /\ host_walk first fs here /\ at_client mid here /\
    client_at i here (tau,Running run F (State N d)) /\ n < d /\
    requests setup = [] /\ host_walk here setup begin /\ runs mid setup before /\
    at_client before begin /\ client_at i begin (tau,Running (Begin value live) F (State N a)) /\
    NativeUnrTableRouting.stepP before = Some (BeginCell value,after) /\
    at_client after final /\ client_at i final (tau,Running (live (at_cell a)) (Automatic a :: F)
      (born value (State N a))) /\ runs after suffix z /\
    (exists decls limits G, NativeKernelLinear.builder_at (memory (born value (State N a)))
      a decls limits G fuel_bound Linear.empty) /\
    selected_normal i after suffix z tau owner (NativeUnrBufferClient.declared value saved)
      (Automatic a :: F) (memory (born value (State N a))) a context limit ps target facts ret.

Lemma birth_before_load : forall i tau own h q f K v l x ds resume first y es z owner k F M n j args,
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,x) ->
  f v = Acquire ds resume -> at_client z current -> open_system i y es z owner k F M n args ->
  G.declared_at i first y es z owner k F M n j args ->
  builder_born i first y es z owner k F M n j args.
Proof.
  intros * Get Hit Ask End Unfinished (pc & rows & goal & pl & locals & Entry & Args & Decl).
  pose proof Decl as (fs & mid & rest & rho & out & J & context & limit & ps & target & facts & ret &
    addr & offset & count & fc & fl & d & handler & Split & Before & After & At & Walk & Seen & ReadC &
    ReadS & ReadL & Since & Reply & Frames & Catch & decls & limits & G & Fs & P & span & front &
    remaining & val & ty & Context & Limits & Locals & Rows & Root & Window & Goal & Fits & Valid &
    Size & Sizes & All).
  set (N := system_cells M n rows locals).
  destruct (builder_birth i rho owner out (after_builder arithmetic_kind) ret J N d
    context limit ps target facts arithmetic_kind None addr offset count fc fl Seen ReadC ReadS ReadL)
    as (setup & saved & Quiet & Block & Start & Make & _ & _ & _ & Final & _).
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End After At Block Quiet I) as (before & rem & Cut & Prefix & Suffix & Arrived).
  destruct rem as [|e rem].
  { assert (Eqz : before = z) by (inversion Suffix;reflexivity).
    rewrite Eqz in Arrived. destruct End as [s Last], Arrived as [s0 Here]. rewrite Last in Here. discriminate Here. }
  inversion Suffix as [|? ev after tail ? Move Rest];subst ev tail.
  destruct (NativeUnrCheckCaller.client_move _ _ _ _ Arrived eq_refl Move) as (back & Where & Step).
  destruct (non_table_step_exact _ _ _ Make) as [_ BeginMove].
  rewrite BeginMove in Step. injection Step as <- <-.
  exists pc,goal,pl,rows,locals,fs,mid,rho,out,J,context,limit,ps,target,facts,ret,addr,offset,count,d,
    setup,before,saved,after,rem.
  refine (conj Entry (conj Args (conj Decl (conj _ (conj Before (conj Walk (conj At (conj Seen
    (conj Since (conj Quiet (conj Block (conj Prefix (conj Arrived (conj Start (conj Move (conj Where
    (conj Final (conj Rest _)))))))))))))))))).
  - now rewrite Split,Cut.
  - set (a := S (S (S (S d)))).
    set (value := NativeUnrTableBuilder.empty_builder context limit addr offset count).
    set (U := memory (born value (State N a))).
    destruct (NativeUnrTablePathState.builder_ready i rho owner out (after_builder arithmetic_kind) ret J
      N d context limit ps target facts arithmetic_kind None addr offset count decls limits G
      Seen Context Limits Locals ReadS) as [Builder _].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
    pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
    assert (Fresh : NativeCxxLogic.below a N) by
      (apply (NativeCxxLogic.below_later _ a _ Low);unfold a;lia).
    assert (Smaller : root span < a).
    { exact (NativeKernelLinearSystemMain.origin_below _ _ _ _ Fresh ltac:(unfold a;lia) Root). }
    assert (Lift : forall p w, fetch N p = Some w -> fetch U p = Some w).
    { intros p w Read. unfold U. cbn [born memory next].
      rewrite NativeCxxLogic.fetch_there;[exact Read|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Fresh))]. }
    assert (Origin : NativeKernelLinearSystemMain.fact_origin U span val).
    { destruct Root as [Root|Root];[left;now apply Lift|now right]. }
    subst J. split;[exists decls,limits,G;exact Builder|].
    refine (measured_selection i tau own h q f K v l x ds resume after rem z rho owner
      (NativeUnrBufferClient.declared value saved) _ U a context limit ps target facts ret
      decls limits G (Nat.pred fuel_bound) Linear.empty Get Hit Ask End Builder _).
    refine (open_translation i tau own h q f K v l x ds resume first y es z owner k F M n args pc goal pl
      rows locals handler ret (fs ++ setup ++ [BeginCell value]) after rem rho
      (NativeUnrBufferClient.declared value saved) a context limit ps target facts (Cell 0 value)
      _ _ _ _ _ Get Hit Ask End Unfinished Args Reply Catch ltac:(unfold a;lia) _ _ _ Builder _).
    { rewrite Split,Cut. now repeat rewrite <- app_assoc. }
    { eapply routed_join;[exact Before|]. eapply routed_join;[exact Prefix|]. econstructor;[exact Move|constructor]. }
    { eapply NativeUnrTableArguments.walks_together;[exact Walk|].
      eapply NativeUnrTableArguments.walks_together;[exact Block|]. econstructor;[exact Make|constructor]. }
    refine (start_translation i tau own h q f K v l x ds resume after rem z rho owner
      (NativeUnrBufferClient.declared value saved) (Automatic a::system_stack handler n k F) U a context limit ps target facts ret
      span front Fs remaining val ty P fields Get Hit Ask End Rest Where Final Obj
      (Lift _ _ Rows) Origin Window Smaller (Lift _ _ Goal) _ Fits Valid Sizes All).
    exact (NativeCxxLogic.fetch_root _ _ _ _ Goal Fresh).
Qed.

Definition classified_at_load i init es z prefix x post sigma held mem j args k K :=
  let first := at_host i sigma held mem (Invoke j args k) K in
  let M := memory (src held mem) in let n := next (src held mem) in
  (classified i init es z prefix x post sigma held mem j args k K /\
   open_system i x post z held k K M n args) /\
  builder_born i first x post z held k K M n j args.

Lemma classify_charge : forall i init es z prefix x post sigma held mem j args k K
  tau own h q f J v l term ds resume,
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,term) ->
  f v = Acquire ds resume -> at_client z (at_host i tau own h (Load q f) J) ->
  open_system i x post z held k K
    (memory (src held mem)) (next (src held mem)) args ->
  classified i init es z prefix x post sigma held mem j args k K ->
  classified_at_load i init es z prefix x post sigma held mem j args k K.
Proof.
  intros * Get Hit Ask End Unfinished Covered. split;[exact (conj Covered Unfinished)|].
  destruct Covered as [[Quiet [Guard [Early|Decl]]]|[_ [_ [_ Decl]]]].
  - exfalso. exact (guard_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask End Early).
  - exact (birth_before_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask End Unfinished Decl).
  - exact (birth_before_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Hit Ask End Unfinished Decl).
Qed.

Definition normal_continued i x es z sigma owner storage a term k J M n ds limits lhs :=
  let first := at_host i sigma owner storage (Invoke 438 [RLoc (at_cell a);RLoc term] k) J in
  exists events rho out d result mid rest,
    let target := ends k J (State M d) result in
    let final := actual_client i rho owner out target in
    es = events ++ rest /\ runs x events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (rho,target) /\
    n <= d /\ match result with
    | NativeUnrTableLogic.Normal v => normal_reply ds limits lhs v
    | NativeUnrTableLogic.Thrown e => NativeCxxLogic.only_allocation e
    end.

Lemma continue_operand : forall ctx im tau own h q f K v l t fees resume x es z
    sigma owner storage a term k J M n ds limits G r St lhs,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let body := Invoke 438 [RLoc (at_cell a);RLoc term] k in let first := at_host i sigma owner storage body J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running body J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term lhs) -> NativeKernelTrees.term_fits lhs ->
  (forall rho out value, normal_reply ds limits lhs value ->
    after_charge (at_host i rho owner out (k value) J)) ->
  normal_continued i x es z sigma owner storage a term k J M n ds limits lhs.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Seen Builder Read Size Resume.
  destruct (G.normalization_scope (actual i) M n a term k J ds limits G r St lhs Builder Read)
    as (pc & pl & rev & next & Context & Fits & Limit & Valid & Entry & Leave).
  set (call := Invoke 334 [RLoc pc;RLoc term;RLoc pl] next).
  destruct (through_charge i tau own h q f K v l t fees resume z x es sigma owner storage
    (Running body J (State M n)) (Running call (Caller k::J) (State M n)) []
    Get Hit Ask End Run Begin Seen I ltac:(intros;exact I) Entry (or_introl eq_refl))
    as (pre & y & tail & saved & Cut & Prefix & Rest & Here & Walk & View).
  destruct (G.normalization_return ctx im y tail z tau own h q f K v l t
    sigma owner saved next (Caller k::J) M n pc term pl ds rev lhs limits
    Ow Fit Rest End Get Hit Here View Context Fits Read Size Limit Valid)
    as (events & rho & out & d & result & mid & rem & Split & Path & More &
      Where & Go & At & Later & Good).
  destruct (through_charge i tau own h q f K v l t fees resume z mid rem rho owner out
    (ends next (Caller k::J) (State M d) result) (ends k J (State M d) result) []
    Get Hit Ask End More ltac:(destruct result;exact Where) ltac:(destruct result;exact At)
    ltac:(destruct result;exact I) ltac:(intros saved0;destruct result as [value|err];
      [exact (Resume rho saved0 value Good)|exact I]) (Leave d result Good) (or_introl eq_refl))
    as (last & current0 & suffix & final & Eq & Before & After & Arrive & Step & Done).
  - exists (pre ++ events ++ last),rho,final,d,result,current0,suffix.
    split;[rewrite Cut,Split,Eq;now repeat rewrite app_assoc|].
    refine (conj (routed_join _ _ _ _ _ Prefix (routed_join _ _ _ _ _ Path Before))
      (conj After (conj Arrive (conj _ (conj Done (conj Later Good)))))).
    eapply NativeUnrTableArguments.walks_together;[exact Walk|].
    eapply NativeUnrTableArguments.walks_together;[exact Go|]. destruct result;exact Step.
Qed.


Definition normal_processed i x es z sigma owner storage a term ty c J M n ds limits lhs :=
  normal_continued i x es z sigma owner storage a term (normalized_after a term ty c) J M n ds limits lhs.

Lemma continue_normal : forall ctx im tau own h q f K v l t fees resume x es z
    sigma owner storage a term ty c J M n ds limits G r St lhs,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let body := normal_call a term ty c in let first := at_host i sigma owner storage body J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running body J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term lhs) -> NativeKernelTrees.term_fits lhs ->
  normal_processed i x es z sigma owner storage a term ty c J M n ds limits lhs.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Seen Builder Read Size.
  refine (continue_operand ctx im tau own h q f K v l t fees resume x es z
    sigma owner storage a term (normalized_after a term ty c) J M n ds limits G r St lhs
    Ow Fit Get Hit Ask End Run Begin Seen Builder Read Size _).
  intros rho out value [(x0 & -> & _)|(error & -> & _)];exact I.
Qed.

From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTableBuildPrefixFlow.

Lemma copy_key_payment : forall E M a term ty n f w s t K,
  fetch M ty = Some (NativeUnrTableArguments.type_value w s) -> root ty < f -> NativeKernelTrees.term_fits t ->
  local_payment E (Running (normalized_after a term ty n (RVal (norm_value t))) K (State M f))
    (copy_request (enc_of_term t) (S f)).
Proof.
  intros * Get Earlier Fit. unfold copy_request.
  destruct (owns_storage (enc_of_term t)) eqn:Storage;[right|now left].
  do 4 eexists. split.
  { expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
    eapply pass_load;
      [cbn [born memory next];rewrite NativeCxxLogic.fetch_there by lia;exact Get|reflexivity|reflexivity|].
    expose_source. apply resting. }
  do 4 eexists. exists (enc_of_term t). do 2 eexists. split;[reflexivity|].
  split;[unfold fetch;cbn [born memory next root extend at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|].
  split;[reflexivity|]. split;[destruct t;reflexivity|]. split.
  - cbv beta. unfold NativeUnrLibrary.copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit),Storage. reflexivity.
  - reflexivity.
Qed.

From Stdlib Require Import String.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma diagnostic_payment : forall E M n a term ty err f K,
  core_error err ->
  local_payment E (Running (normalized_after a term ty n (normalization_error err)) K (State M f))
    (copy_request err (S f)).
Proof.
  intros * (k & s & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind k);(F_detail,VStr s)]).
  destruct s as [|c s];[now left|]. right.
  do 4 eexists. split.
  { unfold normalization_error. expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    error_member "normalized".
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
    apply resting. }
  do 4 eexists. exists err. do 2 eexists. split;[reflexivity|].
  split;[unfold fetch;cbn [born memory next root extend at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|].
  split;[reflexivity|]. split;[reflexivity|]. split.
  - lazymatch goal with |- ?lhs = ?rhs => let hd := eval hnf in lhs in change (hd = rhs) end. reflexivity.
  - reflexivity.
Qed.

Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Definition preparation E M L a term ty n f w s k K prior target :=
  let finish d result := target = ends k K (State M d) result in
  match prior with
  | NativeUnrTableLogic.Thrown e => finish f (NativeUnrTableLogic.Thrown e)
  | NativeUnrTableLogic.Normal v =>
      (exists err, v = normalization_error err /\ core_error err /\
         finish (after err (S f)) (rejected_answer E f err)) \/
      (exists t, v = RVal (norm_value t) /\ NativeKernelTrees.term_fits t /\
        let key := key_cell t f in
        match refusal E (enc_of_term t) (S f) with
        | Some e => finish key (NativeUnrTableLogic.Thrown e)
        | None => target = Running (cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n)))
            (prepared_stack f key (division_stack n k K))
            (State (prepared_memory (frame_heap a L n) f w s t) (S key))
        end)
  end.

Lemma prepare_for : forall E M L a term ty n f w s k K prior ds limits G r St lhs,
  let N := frame_heap a L n in
  let F := division_stack n k K in
  let node := ends (normalized_after a term ty n) F (State N f) prior in
  a < n -> f >= S (S n) -> root ty < f -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> fetch N ty = Some (NativeUnrTableArguments.type_value w s) ->
  (match prior with
   | NativeUnrTableLogic.Normal v => normal_reply ds limits lhs v
   | NativeUnrTableLogic.Thrown e => NativeCxxLogic.only_allocation e end) ->
  (forall err, prior = NativeUnrTableLogic.Normal (normalization_error err) -> core_error err ->
    forall sigma owner h, after_charge ((E,(sigma,H.PRunning
      (k (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) K owner h)) : B.point)) ->
  exists target rs,
    preparation E M L a term ty n f w s k K prior target /\
    live_client target /\ (forall sigma owner h, after_charge ((E,(sigma,NativeUnrTableClientPath.replay owner h target)) : B.point)) /\
    passage E rs node target /\ local_payment E node rs.
Proof.
  intros * Low Later Earlier Model Took Read Result OnError.
  pose proof (undo_level _ _ _ _ _ _ _ _ Model Took) as Put.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned M a r L Took)) as Level.
  destruct prior as [v|err].
  2: { eexists. exists []. split;[reflexivity|]. split;[exact I|]. split;[intros;exact I|].
       exact (conj (release_raised E a L n M r f k K err Low Level Put) (or_introl eq_refl)). }
  destruct Result as [(t & -> & Fit & Exact)|(err & -> & Err)].
  2: { set (answer := rejected_answer E f err).
       set (clock := after err (S f)).
       pose proof (passage_join E _ _ _ [] _
         (rejected_exit E N n a term ty err f F Err)
         (release_value E a L n M r clock k K answer Low Level Put)) as Exit.
       rewrite app_nil_r in Exit.
       exists (ends k K (State M clock) answer),(copy_request err (S f)).
       split;[left;exists err;now split|]. split;[destruct answer;exact I|]. split.
       - intros. unfold answer,rejected_answer. destruct (refusal E err (S f));[exact I|].
         exact (OnError err eq_refl Err _ _ _).
       - exact (conj Exit (diagnostic_payment E N n a term ty err f F Err)). }
  pose proof (key_prepared E N a term ty n f w s t F Read Earlier Fit) as Key.
  pose proof (copy_key_payment E N a term ty n f w s t F Read Earlier Fit) as Bill.
  unfold prepare_out in Key. set (key := key_cell t f).
  destruct (refusal E (enc_of_term t) (S f)) as [err|] eqn:No.
  - assert (Drop : passage E []
       (Unwound err (Automatic f :: F) (State (norm_memory N f t) key))
       (Unwound err K (State M key))).
    { unfold norm_memory. apply pass_drop.
      exact (release_raised E a L n M r key k K err Low Level Put). }
    pose proof (passage_join E _ _ _ [] _ Key Drop) as Exit. rewrite app_nil_r in Exit.
    exists (Unwound err K (State M key)),(copy_request (enc_of_term t) (S f)).
    split;[right;exists t;split;[reflexivity|];split;[exact Fit|];now rewrite No|].
    split;[exact I|]. split;[intros;exact I|]. exact (conj Exit Bill).
  - exists (Running (prepared_command a term ty n f key) (prepared_stack f key F)
        (State (prepared_memory N f w s t) (S key))),(copy_request (enc_of_term t) (S f)).
    split.
    + right. exists t. split;[reflexivity|]. split;[exact Fit|]. rewrite No.
      assert (Find : prepared_command a term ty n f key =
        cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n))).
      { exact (enter_cache a ty term (at_cell (S n)) (at_cell f) key (RClass 9%positive)
          (normalized_type (frame_env a term ty n)) (prepared_exit n)). }
      now rewrite Find.
    + split;[exact I|]. split;[intros;exact I|]. exact (conj Key Bill).
Qed.


Lemma prepare_response : forall E M L a term ty n f w s refute p b K prior ds limits G r St lhs,
  let N := frame_heap a L n in let k := proposition_lhs refute a p b in
  let F := division_stack n k K in
  let node := ends (normalized_after a term ty n) F (State N f) prior in
  a < n -> f >= S (S n) -> root ty < f -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> fetch N ty = Some (NativeUnrTableArguments.type_value w s) ->
  (match prior with
   | NativeUnrTableLogic.Normal v => normal_reply ds limits lhs v
   | NativeUnrTableLogic.Thrown e => NativeCxxLogic.only_allocation e end) ->
  exists target rs,
    preparation E M L a term ty n f w s k K prior target /\
    live_client target /\ (forall sigma owner h, after_charge ((E,(sigma,NativeUnrTableClientPath.replay owner h target)) : B.point)) /\
    passage E rs node target /\ local_payment E node rs.
Proof.
  intros * Low Later Earlier Model Took Read Result.
  refine (prepare_for E M L a term ty n f w s k K prior ds limits G r St lhs
    Low Later Earlier Model Took Read Result _).
  intros. unfold k,proposition_lhs,operand_local. destruct refute;exact I.
Qed.

Definition no_unwind_at i start es z :=
  forall pre y suffix tau own h K ex s,
    let target := (actual i,(tau,H.PUnwound ex K own h)) in
    es = pre ++ suffix -> runs start pre y -> runs y suffix z ->
    at_client y target -> B.client_at i target (tau,Unwound ex K s) ->
    storage_failure ex = true -> False.

Definition no_unwind_before i init es z := no_unwind_at i (NativeUnrTableRouting.initial i init) es z.

Lemma unwind_suffix : forall i x es z pre y suffix,
  no_unwind_at i x es z -> es = pre ++ suffix -> runs x pre y -> no_unwind_at i y suffix z.
Proof.
  intros * Before -> Run gap pt rem tau own h K ex s target Eq Part Rest.
  refine (Before (pre ++ gap) pt rem tau own h K ex s _ (routed_join _ _ _ _ _ Run Part) Rest).
  now rewrite Eq,app_assoc.
Qed.

Lemma no_lost_storage : forall i x es z pre y suffix tau own h node,
  let target := actual_client i tau own h node in
  no_unwind_at i x es z -> es = pre ++ suffix -> runs x pre y -> runs y suffix z ->
  at_client y target -> B.client_at i target (tau,node) ->
  forall ex K s, node = Unwound ex K s -> NativeCxxLogic.only_allocation ex -> False.
Proof.
  intros * Before Part Prefix Suffix Arrived Seen ex K s ->.
  exact (Before pre y suffix tau own h K ex s Part Prefix Suffix Arrived Seen).
Qed.
Definition normal_value i x es z sigma owner storage a term k J M n ds limits lhs :=
  let first := at_host i sigma owner storage (Invoke 438 [RLoc (at_cell a);RLoc term] k) J in
  exists events rho out d value mid rest,
    let result := NativeUnrTableLogic.Normal value in
    let target := ends k J (State M d) result in
    let final := actual_client i rho owner out target in
    es = events ++ rest /\ runs x events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (rho,target) /\
    n <= d /\ normal_reply ds limits lhs value.

Lemma successful_normal : forall i x es z sigma owner storage a term k J M n ds limits lhs,
  no_unwind_at i x es z ->
  normal_continued i x es z sigma owner storage a term k J M n ds limits lhs ->
  normal_value i x es z sigma owner storage a term k J M n ds limits lhs.
Proof.
  intros * Before (events & rho & out & d & result & mid & rest & Part & Head & Tail & At &
    Walk & Seen & Later & Good).
  destruct result as [value|err].
  - exists events,rho,out,d,value,mid,rest.
    exact (conj Part (conj Head (conj Tail (conj At (conj Walk (conj Seen (conj Later Good))))))).
  - exfalso. exact (Before events mid rest rho owner out J err (State M d) Part Head Tail At Seen Good).
Qed.

Definition prepared_value E M L a term ty n f w s k K v target :=
  (exists err, v = normalization_error err /\ core_error err /\ refusal E err (S f) = None /\
     target = Running (k (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) K (State M (after err (S f)))) \/
  (exists t, v = RVal (norm_value t) /\ NativeKernelTrees.term_fits t /\
     let key := key_cell t f in
     refusal E (enc_of_term t) (S f) = None /\
     target = Running (cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n)))
        (prepared_stack f key (division_stack n k K))
        (State (prepared_memory (frame_heap a L n) f w s t) (S key))).

Lemma prepared_without_refusal : forall E M L a term ty n f w s k K v target,
  preparation E M L a term ty n f w s k K (NativeUnrTableLogic.Normal v) target ->
  (forall e F state, target = Unwound e F state -> NativeCxxLogic.only_allocation e -> False) ->
  prepared_value E M L a term ty n f w s k K v target.
Proof.
  intros * [(err & -> & Good & Exit)|(t & -> & Fit & Next)] No.
  - unfold rejected_answer in Exit. destruct (refusal E err (S f)) as [ex|] eqn:Denied.
    + exfalso. refine (No ex K (State M (after err (S f))) Exit _).
      unfold refusal in Denied. destruct (owns_storage err);[exact (serve_kind _ _ _ _ _ Denied)|discriminate].
    + left. exists err. exact (conj eq_refl (conj Good (conj Denied Exit))).
  - destruct (refusal E (enc_of_term t) (S f)) as [ex|] eqn:Denied.
    + exfalso. refine (No ex K (State M (key_cell t f)) Next _).
      unfold refusal in Denied. destruct (owns_storage (enc_of_term t));
        [exact (serve_kind _ _ _ _ _ Denied)|discriminate].
    + right. exists t. exact (conj eq_refl (conj Fit (conj Denied Next))).
Qed.

Lemma pay_reply_before : forall i tau own h q f J v l t fees resume mid rest z
    rho owner out a term ty n M L ds limits G r St lhs w sign k K d value,
  let N := frame_heap a L n in let F := division_stack n k K in
  let current := at_host i tau own h (Load q f) J in
  let result := NativeUnrTableLogic.Normal value in
  let target := ends (normalized_after a term ty n) F (State N d) result in
  let final := actual_client i rho owner out target in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> a < n -> root ty < n ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> fetch N ty = Some (NativeUnrTableArguments.type_value w sign) ->
  runs mid rest z -> at_client mid final -> client_at i final (rho,target) -> S (S n) <= d ->
  normal_reply ds limits lhs value -> no_unwind_at i mid rest z ->
  (forall err, result = NativeUnrTableLogic.Normal (normalization_error err) -> core_error err ->
    forall picks held saved, after_charge (at_host i picks held saved
      (k (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) K)) ->
    exists node gap arrived suffix saved,
      let after := actual_client i rho owner saved node in
      prepared_value (actual i) M L a term ty n d w sign k K value node /\
      rest = gap ++ suffix /\ runs mid gap arrived /\ runs arrived suffix z /\
      at_client arrived after /\ host_walk final gap after /\ client_at i after (rho,node).
Proof.
  intros * Get Hit Ask End Low Early Model Took Read Suffix Arrived Seen Later Good NoRest OnError.
  destruct (prepare_for (actual i) M L a term ty n d w sign k K result ds limits
    G r St lhs Low Later ltac:(lia) Model Took Read Good OnError) as (node & rs & Paid & Live & After & Text & Fee).
  destruct (through_payment i tau own h q f J v l t fees resume z mid rest rho owner out
    (ends (normalized_after a term ty n) F (State N d) result) node rs
    Get Hit Ask End Suffix Arrived Seen Live (After rho owner) Text Fee)
    as (gap & pt & rem & saved & Cut & Begin & More & Where & Go & At).
  pose proof (no_lost_storage i mid rest z gap pt rem rho owner saved node
    NoRest Cut Begin More Where At) as Returns.
  exists node,gap,pt,rem,saved.
  exact (conj (prepared_without_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Paid Returns)
    (conj Cut (conj Begin (conj More (conj Where (conj Go At)))))).
Qed.

Definition paid_position i x es z sigma owner storage a term ty n M L ds limits lhs w sign refute p b K :=
  let N := frame_heap a L n in let k := proposition_lhs refute a p b in
  let F := division_stack n k K in
  let first := at_host i sigma owner storage (normal_call a term ty n) F in
  exists events rho out d value mid rest,
    let result := NativeUnrTableLogic.Normal value in
    let target := ends (normalized_after a term ty n) F (State N d) result in
    let final := actual_client i rho owner out target in
    es = events ++ rest /\ runs x events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (rho,target) /\
    S (S n) <= d /\
    normal_reply ds limits lhs value /\
    exists node gap arrived suffix saved,
      let after := actual_client i rho owner saved node in
      prepared_value (actual i) M L a term ty n d w sign k K value node /\
      rest = gap ++ suffix /\ runs mid gap arrived /\ runs arrived suffix z /\
      at_client arrived after /\ host_walk final gap after /\ client_at i after (rho,node).

Lemma position_after_normal : forall i tau own h q f J v l t fees resume x es z
    sigma owner storage a term ty n M L ds limits G r St lhs w sign refute p b K,
  let N := frame_heap a L n in let k := proposition_lhs refute a p b in
  let F := division_stack n k K in let current := at_host i tau own h (Load q f) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> a < n -> root ty < n ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> fetch N ty = Some (NativeUnrTableArguments.type_value w sign) ->
  no_unwind_at i x es z ->
  normal_processed i x es z sigma owner storage a term ty n F N (S (S n)) ds limits lhs ->
  paid_position i x es z sigma owner storage a term ty n M L ds limits lhs w sign refute p b K.
Proof.
  intros * Get Hit Ask End Low Early Model Took Read No Body.
  destruct (successful_normal i x es z sigma owner storage a term (normalized_after a term ty n) F
    N (S (S n)) ds limits lhs No Body) as
    (events & rho & out & d & value & mid & rest & Split & Prefix & Suffix & Arrived &
     Walk & Seen & Later & Good).
  exists events,rho,out,d,value,mid,rest.
  refine (conj Split (conj Prefix (conj Suffix (conj Arrived (conj Walk
    (conj Seen (conj Later (conj Good _)))))))).
  refine (pay_reply_before i tau own h q f J v l t fees resume mid rest z
    rho owner out a term ty n M L ds limits G r St lhs w sign k K d value
    Get Hit Ask End Low Early Model Took Read Suffix Arrived Seen Later Good
    (unwind_suffix _ _ _ _ _ _ _ No Split Prefix) _).
  intros. unfold k,proposition_lhs,operand_local. destruct refute;exact I.
Qed.

From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTableBuildNormalized.

Definition boolean_pair i y suffix z rho owner storage J M a n refute p k lhs rhs :=
  let F := equality_frame n (Caller k::J) in
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  exists cl decls limits G r St events sigma out d value mid rest,
    let result := NativeUnrTableLogic.Normal value in
    let q := equality_part p cl in let N := eq_store M n q 1 false in
    let target := ends (boolean_lhs refute a p n) F (State N d) result in
    let final := actual_client i sigma owner out target in
    lookup (root p) M = Some cl /\ fetch M q = Some (eq_value 1 false lhs rhs) /\
    NativeKernelLinear.builder_at N a decls limits G r St /\
    suffix = events ++ rest /\ runs y events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (sigma,target) /\
    S (S n) <= d /\
    normal_reply decls limits lhs value /\
    (normalization_stopped result \/
      exists left gap pt rem held,
        let L := normal_slot d left N in let stack := Automatic d :: F in
        let term := NativeCxxValue.member q F_rhs in let send := boolean_rhs refute a p n d in
        let call := Invoke 438 [RLoc (at_cell a);RLoc term] send in
        let here := at_host i sigma owner held call stack in
        result = NativeUnrTableLogic.Normal (RVal (normalized left)) /\
        NativeKernelTrees.term_fits left /\ rest = gap ++ rem /\ runs mid gap pt /\ runs pt rem z /\
        at_client pt here /\ host_walk final gap here /\ client_at i here (sigma,Running call stack (State L (S d))) /\
        normal_value i pt rem z sigma owner held a term send stack L (S d) decls limits rhs).

Lemma boolean_pair_before : forall ctx im tau own h q f K v l t fees resume y suffix z
    rho owner storage J M a n refute p k lhs rhs decls limits G r St,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let c := proposition_call refute a p k in let first := at_host i rho owner storage c J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs y suffix z -> at_client y first ->
  a < n -> client_at i first (rho,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a decls limits G r St ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt 1 false) lhs rhs)) ->
  root p < a -> NativeKernelTrees.term_fits lhs -> NativeKernelTrees.term_fits rhs ->
  no_unwind_at i y suffix z -> boolean_pair i y suffix z rho owner storage J M a n refute p k lhs rhs.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Born Site Builder Read Low X Y No.
  set (F := equality_frame n (Caller k::J)).
  assert (Back : root p < n) by (lia).
  pose proof Read as Input. unfold fetch in Input.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Input].
  destruct (NativeCxxValue.current p cl) eqn:Live;[|discriminate Input].
  set (part := equality_part p cl).
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 0 (eq_value 1 false lhs rhs)))
    by (eapply NativeCxxLogic.fetch_member;[exact Read|reflexivity]).
  assert (EqObj : fetch M part = Some (eq_value 1 false lhs rhs))
    by (eapply NativeCxxLogic.fetch_extend;[exact Found|exact Node|reflexivity]).
  set (N := eq_store M n part 1 false).
  assert (Model : NativeKernelLinear.builder_at N a decls limits G r St).
  { unfold N,eq_store,eq_memory. do 2 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]).
    exact Builder. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Value).
  assert (EqN : fetch N part = Some (eq_value 1 false lhs rhs)).
  { unfold N,eq_store,eq_memory. change (root part < n) in Back.
    rewrite !NativeCxxLogic.fetch_there by lia. exact EqObj. }
  pose proof (equality_enter (actual i) refute a p k J M n 1 false lhs rhs cl Back Found Live Read) as Test.
  pose proof (boolean_first (actual i) refute a p n M part F (S (S n)) fields Value) as Next.
  set (term := NativeCxxValue.member part F_lhs).
  set (send := boolean_lhs refute a p n).
  set (call := Invoke 438 [RLoc (at_cell a);RLoc term] send).
  destruct (through_charge i tau own h q f K v l t fees resume z y suffix rho owner storage
    (Running c J (State M n)) (Running call F (State N (S (S n)))) []
    Get Hit Ask End Run Begin Site I ltac:(intros;exact I) (passage_join _ _ _ _ _ _ Test Next)
    (or_introl eq_refl)) as (pre & x & tail & saved & Cut & Prefix & Rest & Here & Walk & View).
  assert (Left : fetch N term = Some (enc_of_term lhs))
    by (eapply NativeCxxLogic.fetch_member;[exact EqN|reflexivity]).
  pose proof (unwind_suffix _ _ _ _ _ _ _ No Cut Prefix) as NoTail.
  pose proof (continue_operand ctx im tau own h q f K v l t fees resume x tail z rho owner saved
    a term send F N (S (S n)) decls limits G r St lhs Ow Fit Get Hit Ask End Rest Here View Model Left X
    ltac:(intros sigma out value [(t0 & -> & _)|(err & -> & _)];destruct refute;exact I))
    as Lhs.
  destruct (successful_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NoTail Lhs)
    as (events & sigma & out & d & value & mid & rem & Split & Path & More &
      Where & Go & At & Later & Good).
  exists cl,decls,limits,G,r,St,(pre++events),sigma,out,d,value,mid,rem.
  refine (conj Found (conj EqObj (conj Model (conj _
    (conj (routed_join _ _ _ _ _ Prefix Path) (conj More (conj Where
    (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go)
      (conj At (conj Later (conj Good _))))))))))).
  { now rewrite Cut,Split,app_assoc. }
  destruct Good as [(norm & -> & Valid & Exact)|Failed];[right|left;exact Failed].
  set (L := normal_slot d norm N). set (stack := Automatic d :: F).
  set (term2 := NativeCxxValue.member part F_rhs). set (send2 := boolean_rhs refute a p n d).
  set (call2 := Invoke 438 [RLoc (at_cell a);RLoc term2] send2).
  assert (Before : a < d) by (lia).
  pose proof (boolean_second (actual i) refute a p n M part F d norm fields Value Before ltac:(lia)) as Text.
  destruct (through_charge i tau own h q f K v l t fees resume z mid rem sigma owner out
    (Running (send (RVal (normalized norm))) F (State N d)) (Running call2 stack (State L (S d))) []
    Get Hit Ask End More Where At I ltac:(intros;exact I) Text (or_introl eq_refl))
    as (gap & pt & rest & held & Part & Head & Tail & Seen & Body & Last).
  exists norm,gap,pt,rest,held.
  refine (conj eq_refl (conj Valid (conj Part (conj Head (conj Tail
    (conj Seen (conj Body (conj Last _)))))))).
  assert (Right : fetch L term2 = Some (enc_of_term rhs)).
  { unfold L,normal_slot. rewrite NativeCxxLogic.fetch_there by (change (root p <> d);lia).
    eapply NativeCxxLogic.fetch_member;[exact EqN|reflexivity]. }
  pose proof (unwind_suffix _ _ _ _ _ _ _ NoTail Split Path) as NoMore.
  refine (successful_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ NoMore Part Head) _).
  refine (continue_operand ctx im tau own h q f K v l t fees resume pt rest z sigma owner held
    a term2 send2 stack L (S d) decls limits G r St rhs Ow Fit Get Hit Ask End Tail Seen Last
    (NativeUnrTableBuildPrefix.builder_above _ _ _ _ _ _ _ _ _ Model Before) Right Y _).
  intros tau0 top response [(t0 & -> & _)|(err & -> & _)];destruct refute;exact I.
Qed.


From CppL Require Import NativeUnrTablePathConvertText NativeUnrTableBuildEntry NativeUnrTableBuildRemainder.
From Stdlib Require Import String.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Ltac error_read name :=
  intros (tag & detail & B & ->);
  destruct detail as [|ch msg];[left;reflexivity|];
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind tag);(F_detail,VStr (String.String ch msg))]);
  right;do 4 eexists;split;
  [expose_source;apply pass_begin;expose_source;
   eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
   error_member name;
   eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
   eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
   apply resting|];
  do 4 eexists;exists err;do 2 eexists;split;[reflexivity|];
  split;[unfold fetch;cbn [born memory next root extend at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|];
  split;[reflexivity|];split;[reflexivity|];split;
  [lazymatch goal with |- ?lhs = ?rhs => let hd := eval hnf in lhs in change (hd = rhs) end;reflexivity|reflexivity].

Lemma reject_first_payment : forall refute E a p n M q w s K f err,
  core_error err ->
  local_payment E
    (Running (proposition_lhs refute a p n (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (equality_frame n K) (State (eq_store M n q w s) f))
    (rejection_cost f err).
Proof. intros [] E a p n M q w s K f err;error_read "lhs". Qed.

Lemma reject_normal_payment : forall refute E a p n M q K f err (loc : option (nat * Syntax.term)),
  let where_ := option_map fst loc in
  core_error err ->
  local_payment E
    (Running (normal_cont refute a p n where_ (normalization_error err))
      (normal_frames where_ (equality_frame n K))
      (State (normal_locals loc (eq_store M n q 1 false)) f))
    (rejection_cost f err).
Proof.
  intros [] E a p n M q K f err [[d t]|];cbn [normal_cont normal_frames normal_locals option_map].
  1,3: error_read "rhs".
  all: error_read "lhs".
Qed.

Lemma reject_exit_blocked : forall i tau own h q f K v l t fees resume x es z
    sigma owner storage node k J M n d err,
  let current := at_host i tau own h (Load q f) K in
  let first := actual_client i sigma owner storage node in
  let rs := rejection_cost d err in let answer := rejected_type (actual i) d err in
  let clock := rejection_clock d err in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,node) -> no_unwind_at i x es z ->
  rejection_blocked i x es z first owner k J M n -> reports_to k ->
  n <= d -> core_error err ->
  passage (actual i) rs node (ends Return (Caller k::J) (State M clock) answer) ->
  local_payment (actual i) node rs -> False.
Proof.
  intros * Get Hit Ask End Run Begin Site No Block Report Earlier Error Exit Fee.
  assert (Go : passage (actual i) []
    (ends Return (Caller k::J) (State M clock) answer) (ends k J (State M clock) answer)).
  { destruct answer;cbn [ends].
    - step_control. apply resting.
    - refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]. }
  pose proof (passage_join _ _ _ _ _ _ Exit Go) as Path. rewrite app_nil_r in Path.
  assert (Kind : answer = NativeUnrTableLogic.Normal (rejected err) \/
    exists e, answer = NativeUnrTableLogic.Thrown e /\ NativeCxxLogic.only_allocation e).
  { unfold answer,rejected_type. destruct (owns_storage err);[|now left].
    destruct (serve (actual i) (S d) 0 (copy_needs err)) as [e|] eqn:Denied;[|now left].
    right. exists e. exact (conj eq_refl (serve_kind _ _ _ _ _ Denied)). }
  assert (After : forall saved, after_charge
    (actual_client i sigma owner saved (ends k J (State M clock) answer))).
  { intros saved. destruct Kind as [->|(e & -> & _)];[|exact I].
    exact (proj2 (Report (actual i) J M clock err Error) owner sigma saved). }
  destruct (through_payment i tau own h q f K v l t fees resume z x es sigma owner storage node
    (ends k J (State M clock) answer) rs Get Hit Ask End Run Begin Site
    ltac:(destruct answer;exact I) After Path Fee)
    as (gap & pt & rem & saved & Cut & Prefix & Rest & Here & Walk & View).
  destruct Kind as [Eq|(e & Eq & Lost)];rewrite Eq in Here,Walk,View.
  - refine (Block gap pt rem sigma saved clock err _ Error Cut Prefix Rest Here Walk View).
    unfold clock,rejection_clock. destruct (owns_storage err);lia.
  - exact (No gap pt rem sigma owner saved J e (State M clock) Cut Prefix Rest Here View Lost).
Qed.


Definition loaded_cache i x es z sigma owner storage a term ty n L ds limits lhs w sign refute p b K :=
  let N := frame_heap a L n in let k := proposition_lhs refute a p b in
  let F := division_stack n k K in
  let first := at_host i sigma owner storage (normal_call a term ty n) F in
  exists t events rho out d mid rest,
    let key := key_cell t d in
    let cmd := cache_find a key (cache_resume (prepared_env a term ty n d key) (prepared_exit n)) in
    let stack := prepared_stack d key F in
    let state := State (prepared_memory N d w sign t) (S key) in
    let final := at_host i rho owner out cmd stack in
    es = events ++ rest /\ runs x events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (rho,Running cmd stack state) /\
    S (S n) <= d /\ NativeKernelTrees.term_fits t /\ normal_reply ds limits lhs (RVal (norm_value t)) /\
    refusal (actual i) (enc_of_term t) (S d) = None.

Lemma cache_after_preparation : forall i tau own h q f J v l t fees resume x es z
    sigma owner storage a term ty n M L ds limits lhs w sign refute p b part k K,
  let N := eq_store M b part w sign in let F := equality_frame b (Caller k::K) in
  let first := at_host i sigma owner storage (normal_call a term ty n)
    (division_stack n (proposition_lhs refute a p b) F) in
  let current := at_host i tau own h (Load q f) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> b <= n ->
  no_unwind_at i x es z -> rejection_blocked i x es z first owner k K M b -> reports_to k ->
  paid_position i x es z sigma owner storage a term ty n N L ds limits lhs w sign refute p b F ->
  loaded_cache i x es z sigma owner storage a term ty n L ds limits lhs w sign refute p b F.
Proof.
  intros * Get Hit Ask End Early No Block Report
    (events & rho & out & d & value & mid & rest & Part & Head & Tail & Where &
      Walk & Seen & Later & Good & node & gap & pt & rem & saved & Prepared &
      Split & Before & After & At & Steps & View).
  destruct Prepared as [(err & -> & Error & Free & ->)|(key & -> & Fit & Free & ->)].
  - exfalso. set (clock := after err (S d)).
    refine (reject_exit_blocked i tau own h q f J v l t fees resume pt rem z rho owner saved
      (Running (proposition_lhs refute a p b
        (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) F (State N clock))
      k K M b clock err Get Hit Ask End After At View
      (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ No Part Head) Split Before)
      (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Part Head Walk) Split Before Steps)
      Report _ Error _ _).
    + unfold clock,after. destruct (owns_storage err);lia.
    + exact (reject_expression refute (actual i) a p b M part w sign (Caller k::K) clock err LeftValue Error).
    + exact (reject_first_payment refute (actual i) a p b M part w sign (Caller k::K) clock err Error).
  - exists key,(events ++ gap),rho,saved,d,pt,rem.
    split;[now rewrite Part,Split,app_assoc|].
    exact (conj (routed_join _ _ _ _ _ Head Before) (conj After (conj At
      (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Steps)
        (conj View (conj Later (conj Fit (conj Good Free)))))))).
Qed.

From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare.
From CppL Require NativeKernelLiteral NativeUnrTableBuildBoundary.


From CppL Require NativeUnrTableInitialBuilder.
From CppL Require Import NativeUnrTableBuildTruthEntry.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruth NativeUnrTableBuildTruthCall
  NativeUnrTableBuildTruthNegation NativeUnrTableBuildTruthComparison NativeUnrTableBuildRepresentable NativeUnrTableBuildTruthDispatch.
From CppL Require NativeUnrTableStack.

Section OperandHistory.
Variable InitialState : Linear.state.

Definition truth_advanced i x es z sigma owner storage a p holds k F M n :=
  let first := at_host i sigma owner storage (ask_truth a p holds k) F in
  let reached cmd J L d :=
    exists gap mid rest out, let final := at_host i sigma owner out cmd J in
    es = gap ++ rest /\ runs x gap mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first gap final /\ client_at i final (sigma,Running cmd J (State L d)) in
  exists ds limits G,
    let model L := NativeKernelLinear.builder_at L a ds limits G fuel_bound InitialState in
    model M /\
    ((exists d, n < d /\ reached (k (accepted VUnit)) F M d) \/
     (exists ret J L d,
       n < d /\ reached (NativeUnrTableBuildTruthEntry.impossible_call a ret) J L d /\
       model L /\ Boundary.truth_release (actual i) a ret J L k F M) \/
     (exists arg ty value w sign ret J L d,
       n < d /\ reached (builder_value a arg ty ret) J L d /\ model L /\
       fetch L arg = Some (enc_of_term value) /\ root arg <> a /\ NativeKernelTrees.term_fits value /\
       fetch L ty = Some (NativeUnrTableArguments.type_value w sign) /\ root ty <> a /\ fits_width w /\
       Boundary.issued_refusal (actual i) a k F M ret J L /\
       Boundary.take_operand (actual i) a ret J L (Boundary.truth_exit_at (actual i) a k F M)
         (Boundary.truth_pass_at (actual i) a k F M))).

Lemma advance_truth : forall i tau own h q g J v place term fees resume x es z
    sigma owner storage a p holds k F M n ds limits G t,
  let c := ask_truth a p holds k in let first := at_host i sigma owner storage c F in
  let current := at_host i tau own h (Load q g) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (place,term) ->
  g v = Acquire fees resume -> at_client z current -> runs x es z ->
  at_client x first -> client_at i first (sigma,Running c F (State M n)) ->
  a < n -> root p < n -> NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState ->
  fetch M p = Some (enc_of_term t) -> root p <> a -> NativeKernelTrees.term_fits t -> truth_return k ->
  truth_advanced i x es z sigma owner storage a p holds k F M n.
Proof.
  intros * Get Hit Ask End Run Begin Site Low Early Model Read Away Fit Return.
  exists ds,limits,G. split;[exact Model|].
  destruct (Boundary.truth_until_value (actual i) a ds limits G InitialState t k F M n p holds
    Low Early Model Read Away Fit) as
    [(d & Later & Text)|[(ret & stack & L & d & Later & Text & More)|
      (arg & ty & value & w & sign & ret & stack & L & d & Later & Text & More)]].
  - left. exists d. split;[exact Later|].
    refine (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
      (Running c F (State M n)) (Running (k (accepted VUnit)) F (State M d)) []
      Get Hit Ask End Run Begin Site I _ Text (or_introl eq_refl)).
    intros. unfold accepted. rewrite (Return true VUnit). exact I.
  - right. left. exists ret,stack,L,d. split;[exact Later|]. split;[|exact More].
    exact (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
      (Running c F (State M n)) (Running (NativeUnrTableBuildTruthEntry.impossible_call a ret) stack (State L d)) []
      Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Text (or_introl eq_refl)).
  - right. right. exists arg,ty,value,w,sign,ret,stack,L,d. split;[exact Later|]. split;[|exact More].
    exact (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
      (Running c F (State M n)) (Running (builder_value a arg ty ret) stack (State L d)) []
      Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Text (or_introl eq_refl)).
Qed.

Definition route_by_test i x es z sigma owner storage a refute p n M K l r f d (comparison : Prop) :=
  let first := at_host i sigma owner storage (boolean_rhs refute a p n f (RVal (normalized r)))
    (Automatic f :: equality_frame n K) in
  let checked j source other z0 :=
    let arg := NativeUnrTableBuildFactCompare.expression_pointer other in
    let stack := truth_stack K n f d j in let N := truth_store M f l d r j source in
    exists ret gap mid rest out, let cmd := ask_truth a arg (truth_value refute z0) ret in
      let final := at_host i sigma owner out cmd stack in
      truth_return ret /\ es = gap ++ rest /\ runs x gap mid /\ runs mid rest z /\
      at_client mid final /\ host_walk first gap final /\
      client_at i final (sigma,Running cmd stack (State N (S (S j)))) /\
      truth_advanced i mid rest z sigma owner out a arg (truth_value refute z0) ret stack N (S (S j)) in
  (exists w s z0, r = Syntax.Lit w s z0 /\ checked (S d) d f z0) \/
  (not_literal r /\
   ((exists w s z0, l = Syntax.Lit w s z0 /\ checked (S (S d)) f d z0) \/
    (not_literal l /\ comparison))).

Definition boolean_route i x es z sigma owner storage a refute p n M K l r f d :=
  let first := at_host i sigma owner storage (boolean_rhs refute a p n f (RVal (normalized r)))
    (Automatic f :: equality_frame n K) in
  let reaches cmd F N tick :=
    exists gap mid rest out, let final := at_host i sigma owner out cmd F in
    es = gap ++ rest /\ runs x gap mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first gap final /\ client_at i final (sigma,Running cmd F (State N tick)) in
  route_by_test i x es z sigma owner storage a refute p n M K l r f d
    (reaches (eq_command refute a p n) (equality_frame n K) M (S (S (S d)))).

Lemma selected_after_tests : forall i tau own h q g J v place term fees resume x es z
    sigma owner storage a refute p n M K l r f d fields ds limits G,
  let c := boolean_rhs refute a p n f (RVal (normalized r)) in
  let F := Automatic f :: equality_frame n K in let N := normal_slot f l M in
  let first := at_host i sigma owner storage c F in
  let current := at_host i tau own h (Load q g) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (place,term) ->
  g v = Acquire fees resume -> at_client z current -> runs x es z ->
  at_client x first -> client_at i first (sigma,Running c F (State N d)) ->
  a < f -> f < d -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  NativeKernelTrees.term_fits l -> NativeKernelTrees.term_fits r ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState ->
  boolean_route i x es z sigma owner storage a refute p n M K l r f d.
Proof.
  intros * Get Hit Ask End Run Begin Site Low Later Builder Fits Size Ready.
  unfold boolean_route,route_by_test. cbv zeta.
  destruct (NativeKernelLiteral.term_literal_cases r) as [(w & s & z0 & ->)|(NotR & _)].
  - left. exists w,s,z0. split;[reflexivity|].
    destruct (right_literal (actual i) refute a p n f d l w s z0 M K fields Low Later (proj2 Size) Builder)
      as (ret & Valid & Text).
    set (arg := NativeUnrTableBuildFactCompare.expression_pointer f).
    set (stack := truth_stack K n f d (S d)).
    set (H := truth_store M f l d (Syntax.Lit w s z0) (S d) d).
    set (cmd := ask_truth a arg (truth_value refute z0) ret).
    destruct (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
      (Running c F (State N d)) (Running cmd stack (State H (S (S (S d))))) []
      Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Text (or_introl eq_refl))
      as (gap & mid & rest & out & Cut & Prefix & Suffix & Arrived & Walk & Seen).
    exists ret,gap,mid,rest,out.
    refine (conj Valid (conj Cut (conj Prefix (conj Suffix (conj Arrived (conj Walk (conj Seen _))))))).
    refine (advance_truth i tau own h q g J v place term fees resume mid rest z
      sigma owner out a arg (truth_value refute z0) ret stack H (S (S (S d))) ds limits G l
      Get Hit Ask End Suffix Arrived Seen ltac:(lia) ltac:(change (root arg) with f;lia) _ _
      ltac:(change (f <> a);lia) Fits Valid).
    + unfold H,truth_store,eq_memory,normalized_pair,normal_slot.
      do 3 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]). exact Ready.
    + unfold fetch,H,truth_store,eq_memory,normalized_pair,normal_slot. change (root arg) with f.
      do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
  - right. split;[exact NotR|].
    destruct (NativeKernelLiteral.term_literal_cases l) as [(w & s & z0 & ->)|(NotL & _)].
    + left. exists w,s,z0. split;[reflexivity|].
      destruct (left_literal (actual i) refute a p n f d r w s z0 M K fields Low Later (proj2 Fits) Builder NotR)
        as (ret & Valid & Text).
      set (arg := NativeUnrTableBuildFactCompare.expression_pointer d).
      set (stack := truth_stack K n f d (S (S d))).
      set (H := truth_store M f (Syntax.Lit w s z0) d r (S (S d)) f).
      set (cmd := ask_truth a arg (truth_value refute z0) ret).
      destruct (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
        (Running c F (State N d)) (Running cmd stack (State H (S (S (S (S d)))))) []
        Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Text (or_introl eq_refl))
        as (gap & mid & rest & out & Cut & Prefix & Suffix & Arrived & Walk & Seen).
      exists ret,gap,mid,rest,out.
      refine (conj Valid (conj Cut (conj Prefix (conj Suffix (conj Arrived (conj Walk (conj Seen _))))))).
      refine (advance_truth i tau own h q g J v place term fees resume mid rest z
        sigma owner out a arg (truth_value refute z0) ret stack H (S (S (S (S d)))) ds limits G r
        Get Hit Ask End Suffix Arrived Seen ltac:(lia) ltac:(change (root arg) with d;lia) _ _
        ltac:(change (d <> a);lia) Size Valid).
      * unfold H,truth_store,eq_memory,normalized_pair,normal_slot.
        do 3 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]). exact Ready.
      * unfold fetch,H,truth_store,eq_memory,normalized_pair,normal_slot. change (root arg) with d.
        rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
    + right. split;[exact NotL|].
      pose proof (values_after_tests (actual i) refute a p n f d l r M (equality_frame n K) Later NotR NotL) as Text.
      refine (through_charge i tau own h q g J v place term fees resume z x es sigma owner storage
        (Running c F (State N d)) _ [] Get Hit Ask End Run Begin Site _ _ Text (or_introl eq_refl));intros;destruct refute;exact I.
Qed.

Definition comparison_lookup i x es z sigma owner storage a refute p cl n M k K right f d lhs :=
  let part := equality_part p cl in let H := eq_store M n part 1 false in
  let F := equality_frame n (Caller k::K) in let clock := S (S (S d)) in
  let first := at_host i sigma owner storage (boolean_rhs refute a p n f (RVal (normalized right)))
    (Automatic f :: F) in
  exists gap mid rest out events pt ev rem held L decls limits G,
    let base := eq_command refute a p n in let start := at_host i sigma owner out base F in
    let term := NativeCxxValue.member part F_lhs in let ty := at_cell (S n) in let c := S clock in
    let stack := division_stack c (proposition_lhs refute a p n) F in
    let call := normal_call a term ty c in let here := at_host i sigma owner held call stack in
    let newer := frame_at a L c true in
    es = gap ++ rest /\ runs x gap mid /\ runs mid rest z /\ at_client mid start /\
    host_walk first gap start /\ client_at i start (sigma,Running base F (State H clock)) /\
    rest = events ++ ev :: rem /\ runs mid events pt /\ runs pt (ev::rem) z /\
    requests events = [] /\ at_client pt here /\ host_walk start events here /\
    client_at i here (sigma,Running call stack newer) /\ took_level a H fuel_bound L /\
    NativeKernelLinear.builder_at (memory newer) a decls limits G (Nat.pred fuel_bound) InitialState /\
    loaded_cache i pt (ev::rem) z sigma owner held a term ty c L decls limits lhs 1 false refute p n F.

Lemma lookup_after_tests : forall ctx im tau own h q g J v place term fees resume x es z
    sigma owner storage a n refute p cl M k K left right f d lhs rhs ds limits G,
  let i := Check ctx im in let part := equality_part p cl in let H := eq_store M n part 1 false in
  let first := at_host i sigma owner storage (boolean_rhs refute a p n f (RVal (normalized right)))
    (Automatic f :: equality_frame n (Caller k::K)) in
  let current := at_host i tau own h (Load q g) J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (place,term) ->
  g v = Acquire fees resume -> at_client z current -> a < n -> n < d -> root p < a -> NativeKernelTrees.term_fits lhs ->
  fetch M part = Some (eq_value 1 false lhs rhs) ->
  NativeKernelLinear.builder_at H a ds limits G fuel_bound InitialState ->
  reports_to k -> no_unwind_at i x es z -> rejection_blocked i x es z first owner k K M n ->
  boolean_route i x es z sigma owner storage a refute p n H (Caller k::K) left right f d ->
  route_by_test i x es z sigma owner storage a refute p n H (Caller k::K) left right f d
    (comparison_lookup i x es z sigma owner storage a refute p cl n M k K right f d lhs).
Proof.
  intros * Ow Fit Get Hit Ask End Born Later Prior Size Eq Builder Report Safe Open Route.
  destruct Route as [Done|[NotR [Done|[NotL (gap & mid & rest & out & Cut & Prefix & Suffix &
    Arrived & Walk & Seen)]]]];[now left|right;split;[exact NotR|now left]|].
  right. split;[exact NotR|right]. split;[exact NotL|].
  set (F := equality_frame n (Caller k::K)).
  set (start := at_host i sigma owner out (eq_command refute a p n) F).
  set (clock := S (S (S d))).
  destruct (after_comparison i tau own h q g J v place term fees resume mid rest z start [] sigma owner out
    M a n refute p cl k K 1 false lhs rhs clock ds limits G (Nat.pred fuel_bound) InitialState
    Get Hit Ask End Suffix Arrived ltac:(constructor) eq_refl Born Seen Builder Eq Prior Size)
    as (events & pt & ev & rem & held & L & Split & Before & After & Free &
      Steps & At & View & Take & Model & Input & Low & TypeRead).
  exists gap,mid,rest,out,events,pt,ev,rem,held,L,ds,limits,G.
  refine (conj Cut (conj Prefix (conj Suffix (conj Arrived (conj Walk (conj Seen
    (conj Split (conj Before (conj After (conj Free (conj At (conj Steps
      (conj View (conj Take (conj Model _))))))))))))))).
  pose proof (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) Split Before) as Quiet.
  pose proof (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Cut Prefix Walk) Split Before Steps) as Block.
  refine (cache_after_preparation i tau own h q g J v place term fees resume pt (ev::rem) z
    sigma owner held a _ (at_cell (S n)) (S clock) M L ds limits lhs 1 false
    refute p n part k K Get Hit Ask End _ Quiet Block Report _).
  - unfold clock. lia.
  - refine (position_after_normal i tau own h q g J v place term fees resume pt (ev::rem) z
      sigma owner held a _ (at_cell (S n)) (S clock) H L ds limits G (Nat.pred fuel_bound) InitialState lhs 1 false
      refute p n F Get Hit Ask End _ _ Builder Take TypeRead Quiet _).
    + unfold clock. lia.
    + change (S n < S clock). unfold clock. lia.
    + exact (continue_normal ctx im tau own h q g J v place term fees resume pt (ev::rem) z
        sigma owner held a _ _ _ _ _ _ ds limits G (Nat.pred fuel_bound) InitialState lhs
        Ow Fit Get Hit Ask End After At View Model Input Size).
Qed.

Definition pair_after (advance : bool) i y suffix z rho owner storage J M a n refute p k lhs rhs :=
  let F := equality_frame n (Caller k::J) in
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  exists cl decls limits G r St left right f d events sigma out mid rest,
    let q := equality_part p cl in let N := eq_store M n q 1 false in
    let L := normal_slot f left N in let stack := Automatic f::F in
    let cmd := boolean_rhs refute a p n f (RVal (normalized right)) in
    let final := at_host i sigma owner out cmd stack in
    lookup (root p) M = Some cl /\ fetch M q = Some (eq_value 1 false lhs rhs) /\
    NativeKernelLinear.builder_at N a decls limits G r St /\
    suffix = events ++ rest /\ runs y events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (sigma,Running cmd stack (State L d)) /\
    S (S n) <= f /\ S f <= d /\ NativeKernelTrees.term_fits left /\ NativeKernelTrees.term_fits right /\
    normal_reply decls limits lhs (RVal (normalized left)) /\ normal_reply decls limits rhs (RVal (normalized right)) /\
    reports_to k /\ no_unwind_at i mid rest z /\ rejection_blocked i mid rest z final owner k J M n /\
    (exists ds0 limits0 G0, NativeKernelLinear.builder_at N a ds0 limits0 G0 fuel_bound InitialState) /\
    if advance then
      route_by_test i mid rest z sigma owner out a refute p n N (Caller k::J) left right f d
        (comparison_lookup i mid rest z sigma owner out a refute p cl n M k J right f d lhs)
    else boolean_route i mid rest z sigma owner out a refute p n N (Caller k::J) left right f d.

Definition loaded_pair := pair_after false.

Lemma advance_pair : forall ctx im tau own h q g J v place term fees resume y es z
    rho owner storage K M a n refute p k lhs rhs,
  let i := Check ctx im in let current := at_host i tau own h (Load q g) J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (place,term) ->
  g v = Acquire fees resume -> at_client z current -> a < n -> root p < a -> NativeKernelTrees.term_fits lhs ->
  loaded_pair i y es z rho owner storage K M a n refute p k lhs rhs ->
  pair_after true i y es z rho owner storage K M a n refute p k lhs rhs.
Proof.
  intros * Ow Fit Get Hit Ask End Born Prior Size
    (cl & decls & limits & G & r & St & left & right & f & d & events & sigma & out & mid & rest &
     Look & Eq & Builder & Part & Head & Tail & Where & Walk & Seen & Early & Later &
     Fits & Valid & Good & Exact & Report & No & Block & Fresh & Route).
  exists cl,decls,limits,G,r,St,left,right,f,d,events,sigma,out,mid,rest.
  refine (conj Look (conj Eq (conj Builder (conj Part (conj Head (conj Tail (conj Where
    (conj Walk (conj Seen (conj Early (conj Later (conj Fits (conj Valid (conj Good
      (conj Exact (conj Report (conj No (conj Block (conj Fresh _))))))))))))))))))).
  destruct Fresh as (ds & limits0 & G0 & Model).
  exact (lookup_after_tests ctx im tau own h q g J v place term fees resume mid rest z
    sigma owner out a n refute p cl M k K left right f d lhs rhs ds limits0 G0
    Ow Fit Get Hit Ask End Born ltac:(lia) Prior Size Eq Model Report No Block Route).
Qed.

Lemma both_before_load : forall i tau own h q f K v l t fees resume y suffix z
    rho owner storage J M a n refute p k lhs rhs,
  let current := at_host i tau own h (Load q f) K in
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> no_unwind_at i y suffix z ->
  a < n -> rejection_blocked i y suffix z first owner k J M n -> reports_to k ->
  (exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState) ->
  boolean_pair i y suffix z rho owner storage J M a n refute p k lhs rhs ->
  loaded_pair i y suffix z rho owner storage J M a n refute p k lhs rhs.
Proof.
  intros * Get Hit Ask End No Born Block Report (ds0 & limits0 & G0 & Ready)
    (cl & decls & limits & G & r & St & events & sigma & out & d & value & mid & rest &
      Look & Eq & Builder & Part & Head & Tail & Where & Walk & Seen & Later & Good & Next).
  set (part := equality_part p cl) in *.
  set (F := equality_frame n (Caller k::J)) in *. set (N := eq_store M n part 1 false) in *.
  pose proof (unwind_suffix _ _ _ _ _ _ _ No Part Head) as Quiet.
  pose proof (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Part Head Walk) as Open.
  destruct Next as [(err & -> & Error)|(left & gap & pt & rem & held &
      Accepted & Fits & Cut & Begin & More & At & Steps & Image &
      fs & pi & saved & date & rv & last & tail & Split & Before & After & AtEnd & Body & Final & Time & Right)].
  - exfalso. exact (reject_exit_blocked i tau own h q f K v l t fees resume mid rest z sigma owner out
      (Running (boolean_lhs refute a p n (normalization_error err)) F (State N d))
      k J M n d err Get Hit Ask End Tail Where Seen Quiet Open Report ltac:(lia) Error
      (reject_normal refute (actual i) a p n M part (Caller k::J) d err None Error)
      (reject_normal_payment refute (actual i) a p n M part (Caller k::J) d err None Error)).
  - injection Accepted as ->.
    destruct Right as [(rhs0 & -> & Fit & Exact)|(err & -> & Error)].
    + exists cl,decls,limits,G,r,St,left,rhs0,d,date,(events ++ gap ++ fs),pi,saved,last,tail.
      refine (conj Look (conj Eq (conj Builder (conj _
        (conj (routed_join _ _ _ _ _ Head (routed_join _ _ _ _ _ Begin Before)) (conj After
        (conj AtEnd (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _
          (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ Body))
          (conj Final (conj Later (conj Time (conj Fits (conj Fit (conj Good _)))))))))))))).
      * rewrite Part,Cut,Split;now repeat rewrite app_assoc.
      * split;[left;exists rhs0;now split|]. split;[exact Report|]. split.
        -- exact (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Quiet Cut Begin) Split Before).
        -- split.
           ++ exact (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Cut Begin Steps) Split Before Body).
           ++ destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Value).
              assert (Fresh : NativeKernelLinear.builder_at N a ds0 limits0 G0 fuel_bound InitialState).
              { unfold N,eq_store,eq_memory.
                do 2 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]). exact Ready. }
              split;[exists ds0,limits0,G0;exact Fresh|].
              exact (selected_after_tests i tau own h q f K v l t fees resume last tail z pi owner saved
                a refute p n N (Caller k::J) left rhs0 d date fields ds0 limits0 G0 Get Hit Ask End After AtEnd Final
                ltac:(lia) ltac:(lia) Value Fits Fit Fresh).
    + exfalso. refine (reject_exit_blocked i tau own h q f K v l t fees resume last tail z pi owner saved
        (Running (boolean_rhs refute a p n d (normalization_error err)) (Automatic d::F)
          (State (normal_slot d left N) date)) k J M n date err Get Hit Ask End After AtEnd Final
        (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Quiet Cut Begin) Split Before)
        (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Cut Begin Steps) Split Before Body)
        Report ltac:(lia) Error _ _).
      * exact (reject_normal refute (actual i) a p n M part (Caller k::J) date err (Some (d,left)) Error).
      * exact (reject_normal_payment refute (actual i) a p n M part (Caller k::J) date err (Some (d,left)) Error).
Qed.

Definition table_free x es :=
  forall pre y rest p, es = pre ++ rest -> runs x pre y -> at_client y p -> at_table p = false.

Lemma table_free_suffix : forall x es pre y rest,
  table_free x es -> es = pre ++ rest -> runs x pre y -> table_free y rest.
Proof.
  intros * Before -> Run gap pt rem p Eq Part.
  refine (Before (pre ++ gap) pt rem p _ (routed_join _ _ _ _ _ Run Part)).
  now rewrite Eq,app_assoc.
Qed.

Lemma no_probe_in_client : forall first es current x,
  host_walk first es current -> at_table current = false -> at_client x first -> table_free x es.
Proof.
  intros * Walk Off Begin pre y rest p Cut Prefix [label Here].
  destruct (G.client_cut _ _ _ Walk x pre y Prefix Begin)
    as [(mid & rem & Part & Head & Tail & [tag End])|
        (pt & after & Split & More & [tag End] & Left & Right)].
  - assert (Empty : rem = []).
    { apply length_zero_iff_nil. apply (f_equal (@List.length _)) in Part,Cut.
      rewrite length_app in Part,Cut. lia. }
    subst rem. inversion Tail;subst. rewrite Here in End.
    assert (Same : p = current) by congruence. now rewrite Same.
  - rewrite Here in End. assert (Same : p = pt) by congruence. subst pt.
    inversion Right as [|? e v events ? Step _];subst;[contradiction|].
    exact (proj1 (non_table_step_exact _ _ _ Step)).
Qed.

Lemma impossible_table : forall i tau own h q f K v l t fees resume x es z
    sigma owner storage a ret J M n,
  let c := impossible_call a ret in let first := at_host i sigma owner storage c J in
  let current := at_host i tau own h (Load q f) K in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running c J (State M n)) -> table_free x es -> False.
Proof.
  intros * Get Hit Ask End Run Begin Seen Free.
  destruct (NativeUnrTableInitialBuilder.impossible_reads (actual i) M n a ret J)
    as (start & cont & Head & Text & Empty).
  pose proof (passage_join _ [] _ _ [] _ Head (recording_cost _ _ _ _ Text)) as All.
  destruct (All (turn (actual i))) as (gap & Trace & Quiet).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Trace
    by (destruct (actual i);reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client _ _ _ _ _ _ _ Trace I Seen)
    as (out & Walk & _ & _).
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Run Begin Walk Quiet I) as (mid & rest & Part & Head' & Tail & At).
  exact (diff_true_false (Free gap mid rest _ Part Head' At)).
Qed.

Definition rejected_normal i x es z sigma owner storage a term ty n k J L :=
  let stack := division_stack n k J in let N := frame_heap a L n in
  let first := at_host i sigma owner storage (normal_call a term ty n) stack in
  exists events rho out d err mid rest,
    let target := ends (normalized_after a term ty n) stack (State N d)
      (NativeUnrTableLogic.Normal (normalization_error err)) in
    let final := actual_client i rho owner out target in
    es = events ++ rest /\ runs x events mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first events final /\ client_at i final (rho,target) /\
    S (S n) <= d /\ core_error err.

Lemma normal_without_query : forall i tau own h q f J v l t fees resume x es z
    sigma owner storage a term ty n M L ds limits G r St lhs w sign k K,
  let N := frame_heap a L n in let F := division_stack n k K in
  let current := at_host i tau own h (Load q f) J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> a < n -> root ty < n ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> fetch N ty = Some (NativeUnrTableArguments.type_value w sign) ->
  no_unwind_at i x es z -> table_free x es ->
  normal_value i x es z sigma owner storage a term (normalized_after a term ty n) F
    N (S (S n)) ds limits lhs ->
  rejected_normal i x es z sigma owner storage a term ty n k K L.
Proof.
  intros * Get Hit Ask End Low Early Model Took Read Safe Free
    (events & rho & out & d & value & mid & rest & Part & Head & Tail & At & Walk & View & Later & Good).
  pose proof Good as [(y & -> & Valid & Exact)|(err & -> & Error)].
  - exfalso. destruct (pay_reply_before i tau own h q f J v l t fees resume mid rest z
      rho owner out a term ty n M L ds limits G r St lhs w sign k K d (RVal (norm_value y))
      Get Hit Ask End Low Early Model Took Read Tail At View Later Good
      (unwind_suffix _ _ _ _ _ _ _ Safe Part Head) ltac:(intros err Bad;discriminate Bad))
      as (node & gap & pt & rem & saved & Receipt & Split & Before & After & Here & _).
    destruct Receipt as [(err & Bad & _)|(u & _ & _ & _ & ->)];[discriminate Bad|].
    exact (diff_true_false (table_free_suffix _ _ _ _ _ Free Part Head gap pt rem _ Split Before Here)).
  - exists events,rho,out,d,err,mid,rest.
    exact (conj Part (conj Head (conj Tail (conj At (conj Walk (conj View (conj Later Error))))))).
Qed.

Definition literal_value i x es z sigma owner storage a term ty ret J M n ds limits G lhs w sign :=
  let c := builder_value a term ty ret in let first := at_host i sigma owner storage c J in
  exists gap pt rem saved L,
    let stack := division_stack n ret J in let cmd := normal_call a term ty n in
    let here := at_host i sigma owner saved cmd stack in let newer := frame_at a L n true in
    es = gap ++ rem /\ runs x gap pt /\ runs pt rem z /\ requests gap = [] /\
    host_walk first gap here /\ at_client pt here /\ client_at i here (sigma,Running cmd stack newer) /\
    took_level a M fuel_bound L /\
    NativeKernelLinear.builder_at (memory newer) a ds limits G (Nat.pred fuel_bound) InitialState /\
    fetch (memory newer) term = Some (enc_of_term lhs) /\
    fetch (memory newer) ty = Some (NativeUnrTableArguments.type_value w sign) /\
    rejected_normal i pt rem z sigma owner saved a term ty n ret J L.

Lemma literal_value_before : forall ctx im tau own h q f K v l t fees resume x es z
    sigma owner storage a term ty ret J M n ds limits G lhs w sign,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let c := builder_value a term ty ret in let first := at_host i sigma owner storage c J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState ->
  fetch M term = Some (enc_of_term lhs) -> root term <> a -> NativeKernelTrees.term_fits lhs ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) -> root ty <> a ->
  no_unwind_at i x es z -> table_free x es ->
  literal_value i x es z sigma owner storage a term ty ret J M n ds limits G lhs w sign.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Seen Builder Read Off Size TypeRead Other Safe Free.
  destruct (NativeUnrTableBuildPrefix.activate_client i (turn (actual i)) sigma owner
    a term ty ret J M n ds limits G fuel_bound InitialState lhs w sign
    (running_below _ _ _ _ _ _ _ _ Seen) Builder Read TypeRead) as (L & Take & Model & Away & Path).
  destruct (Path storage Seen) as (events & gap & saved & Walk & _ & Quiet & _ & Done).
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Run Begin Walk Quiet I) as (pt & rem & Cut & Prefix & Suffix & Arrived).
  exists gap,pt,rem,saved,L.
  pose proof (Away term _ Off Read) as Value. pose proof (Away ty _ Other TypeRead) as TypeAt.
  refine (conj Cut (conj Prefix (conj Suffix (conj Quiet (conj Walk (conj Arrived
    (conj Done (conj Take (conj Model (conj Value (conj TypeAt _))))))))))).
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as (cell & Found).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Below.
  refine (normal_without_query i tau own h q f K v l t fees resume pt rem z sigma owner saved
    a term ty n M L ds limits G (Nat.pred fuel_bound) InitialState lhs w sign ret J
    Get Hit Ask End (Below _ _ Found) (NativeCxxLogic.fetch_root _ _ _ _ TypeRead Below)
    Builder Take TypeAt (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix)
    (table_free_suffix _ _ _ _ _ Free Cut Prefix) _).
  eapply successful_normal;[exact (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix)|].
  exact (continue_normal ctx im tau own h q f K v l t fees resume pt rem z sigma owner saved
    a term ty n (division_stack n ret J) _ _ ds limits G (Nat.pred fuel_bound) InitialState lhs
    Ow Fit Get Hit Ask End Suffix Arrived Done Model Value Size).
Qed.

Lemma boolean_payment : forall E a p n d M h addr f err k K,
  core_error err -> local_payment E
    (Running (boolean_reply a p n d (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (Automatic d::prim_frames n k K) (State (bool_heap (prim_heap M n h addr) d) f))
    (rejection_cost f err).
Proof. intros *;error_read "boolean". Qed.

Lemma comparison_payment : forall E a p n M h cl f err k K,
  core_error err -> local_payment E
    (Running (compare_lhs a p n (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (prim_frames n k K) (State (primitive_heap M n h p cl) f))
    (rejection_cost f err).
Proof. intros *;error_read "lhs". Qed.

Lemma fits_payment : forall E M n a p cl holds f err k K,
  core_error err -> local_payment E
    (Running (fit_exact a p n (RVal (VExp (fit_result None) (RClass C_CoreError) false err)))
      (prim_frames n k K) (State (primitive_heap M n holds p cl) f))
    (rejection_cost f err).
Proof. intros *;error_read "exact". Qed.

Lemma value_payment : forall E M n a b err ret K,
  core_error err -> local_payment E
    (Running (from_lhs (at_cell a) b (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (Caller ret::K) (State M n))
    (copy_request err (S n)).
Proof. intros *;error_read "lhs". Qed.

Lemma forward_rejection : forall E cb F N start c err ret k K M n part f left d right j source,
  let stack := truth_stack (Caller k::K) n f d j in
  let L := truth_store (eq_store M n part 1 false) f left d right j source in
  let answer := rejected_type E c err in let clock := rejection_clock c err in
  core_error err -> truth_return ret ->
  (forall now result, Boundary.truth_rejected result ->
    passage E [] (ends cb F (State N now) result) (ends ret stack (State L now) result)) ->
  passage E (rejection_cost c err) start (ends Return (Caller cb::F) (State N clock) answer) ->
  passage E (rejection_cost c err) start (ends Return (Caller k::K) (State M clock) answer).
Proof.
  intros * Error Reply Outer Exit.
  assert (Bad : Boundary.truth_rejected answer).
  { unfold answer,rejected_type. destruct (owns_storage err);
      [destruct (serve E (S c) 0 (copy_needs err));[exact I|]|];exists err;now split. }
  assert (Sent : passage E []
    (ends Return (Caller cb::F) (State N clock) answer) (ends cb F (State N clock) answer)).
  { destruct answer;cbn [ends].
    - step_control. apply resting.
    - refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]. }
  rewrite <- (app_nil_r (rejection_cost c err)).
  refine (passage_join _ _ _ _ [] _ Exit (passage_join _ [] _ _ [] _ Sent
    (passage_join _ [] _ _ [] _ (Outer clock answer Bad) _))).
  destruct answer as [v|e].
  - destruct Bad as (detail & -> & _). cbn [ends]. unfold rejected. rewrite (Reply false detail).
    do 5 apply pass_leave. apply resting.
  - do 5 apply pass_drop. apply resting.
Qed.

Lemma refusal_after_charge : forall i a k K M ret J L sigma owner storage err,
  Boundary.refusal_site (actual i) a k K M ret J L ->
  after_charge (at_host i sigma owner storage
    (ret (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) J).
Proof.
  intros * (cb & F & N & p & n & holds & [(d & addr & -> & _)|(cl & _ & [[-> _]|[-> _]])] & _);exact I.
Qed.

Lemma literal_rejection_blocked : forall i tau own h q g R v l t fees resume x es z
    sigma owner storage a ret J L c err reply k K M n part f left d right j source,
  let stack := truth_stack (Caller k::K) n f d j in
  let base := truth_store (eq_store M n part 1 false) f left d right j source in
  let current := at_host i tau own h (Load q g) R in
  let cmd := ret (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)) in
  let first := at_host i sigma owner storage cmd J in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  g v = Acquire fees resume -> at_client z current -> runs x es z -> at_client x first ->
  client_at i first (sigma,Running cmd J (State L c)) -> no_unwind_at i x es z ->
  rejection_blocked i x es z first owner k K M n -> reports_to k ->
  n <= c -> core_error err -> truth_return reply ->
  Boundary.refusal_site (actual i) a reply stack base ret J L -> False.
Proof.
  intros * Get Hit Ask End Run Begin Site Safe Block Reports Low Error Reply
    (cb & F & N & p & m & holds & Origin & Through).
  destruct Origin as [(b & addr & Ret & Frames & Heap)|(cl & Heap & [[Ret Frames]|[Ret Frames]])];
    subst ret J L.
  - refine (reject_exit_blocked i tau own h q g R v l t fees resume x es z
      sigma owner storage (Running cmd _ (State _ c)) k K M n c err
      Get Hit Ask End Run Begin Site Safe Block Reports Low Error _
      (boolean_payment _ _ _ _ _ _ _ _ _ _ _ _ Error)).
    refine (forward_rejection (actual i) cb F N _ c err reply k K M n part f left d right j source
      Error Reply Through _).
    pose proof (passage_stack (actual i) _ _ _ cb F
      (reject_boolean (actual i) a p m b N holds addr c err Error)) as Sent.
    destruct (rejected_type (actual i) c err);exact Sent.
  - refine (reject_exit_blocked i tau own h q g R v l t fees resume x es z
      sigma owner storage (Running cmd _ (State _ c)) k K M n c err
      Get Hit Ask End Run Begin Site Safe Block Reports Low Error _
      (comparison_payment _ _ _ _ _ _ _ _ _ _ _ Error)).
    exact (forward_rejection (actual i) cb F N _ c err reply k K M n part f left d right j source
      Error Reply Through (reject_comparison (actual i) a p m N holds cl (Caller cb::F) c err LeftValue Error)).
  - set (P := primitive_heap N m holds p cl).
    set (B := primitive_pointer p cl).
    set (S0 := prim_frames m cb F).
    set (after0 := after err (S c)).
    set (answer := forwarded (actual i) c err).
    set (later := ends (fit_exact a p m) S0 (State P after0) answer).
    assert (Open : forall saved, after_charge (actual_client i sigma owner saved later)).
    { intros saved. unfold later,answer,forwarded. destruct (refusal (actual i) err (S c));exact I. }
    destruct (through_payment i tau own h q g R v l t fees resume z x es sigma owner storage
      (Running cmd (Caller (fit_exact a p m)::S0) (State P c)) later (copy_request err (S c))
      Get Hit Ask End Run Begin Site ltac:(unfold later;destruct answer;exact I) Open
      (value_rejected (actual i) P c (at_cell a) B LeftValue err (fit_exact a p m) S0 Error)
      (value_payment _ _ _ _ _ _ _ _ Error))
      as (gap & pt & rem & saved & Cut & Prefix & Rest & Here & Walk & View).
    assert (No : forall e, answer = NativeUnrTableLogic.Thrown e -> NativeCxxLogic.only_allocation e -> False).
    { intros e Eq Lost. unfold later in Here,View. rewrite Eq in Here,View.
      exact (Safe gap pt rem sigma owner saved S0 e (State P after0) Cut Prefix Rest Here View Lost). }
    assert (Paid : answer = NativeUnrTableLogic.Normal
      (RVal (VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) false err))).
    { unfold answer,forwarded in *. destruct (refusal (actual i) err (S c)) as [e|] eqn:Bad;[|reflexivity].
      exact (False_rect _ (No _ eq_refl (Boundary.copied_failure _ _ _ _ Bad))). }
    unfold later in Here,Walk,View. rewrite Paid in Here,Walk,View.
    assert (Earlier : n <= after0) by (unfold after0,after;destruct (owns_storage err);lia).
    refine (reject_exit_blocked i tau own h q g R v l t fees resume pt rem z
      sigma owner saved _ k K M n after0 err Get Hit Ask End Rest Here View
      (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix)
      (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Cut Prefix Walk) Reports Earlier Error _
      (fits_payment _ _ _ _ _ _ _ _ _ _ _ Error)).
    refine (forward_rejection (actual i) cb F N _ after0 err reply k K M n part f left d right j source
      Error Reply Through _).
    pose proof (passage_stack (actual i) _ _ _ cb F
      (fit_rejected (actual i) N m a p cl holds None after0 err Error)) as Sent.
    destruct (rejected_type (actual i) after0 err);exact Sent.
Qed.

Lemma rejected_literal_before : forall i tau own h q g R v l t fees resume x es z
    sigma owner storage a term ty ret J M n ds limits G lhs w sign reply k K base stamp part f left d right j source,
  let c := builder_value a term ty ret in let first := at_host i sigma owner storage c J in
  let stack := truth_stack (Caller k::K) stamp f d j in
  let N := truth_store (eq_store base stamp part 1 false) f left d right j source in
  let current := at_host i tau own h (Load q g) R in
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  g v = Acquire fees resume -> at_client z current ->
  client_at i first (sigma,Running c J (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) ->
  no_unwind_at i x es z -> rejection_blocked i x es z first owner k K base stamp ->
  stamp <= n -> reports_to k -> truth_return reply -> Boundary.refusal_site (actual i) a reply stack N ret J M ->
  literal_value i x es z sigma owner storage a term ty ret J M n ds limits G lhs w sign -> False.
Proof.
  intros * Get Hit Ask End Enter Builder Read Safe Block Earlier Reports Reply Site
    (gap & pt & rem & saved & L & Cut & Prefix & Suffix & Quiet & Walk & Arrived & Done & Take &
      Model & Value & TypeAt & events & rho & out & clock & err & mid & rest & Part & Head & Tail &
      Here & Steps & View & Later & Error).
  pose proof (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) Part Head) as Never.
  pose proof (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Cut Prefix Walk) as Open.
  pose proof (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Part Head Steps) as Closed.
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as (cell & Found).
  pose proof (running_below _ _ _ _ _ _ _ _ Enter) as Below.
  pose proof (Below _ _ Found) as Low.
  destruct (pay_reply_before i tau own h q g R v l t fees resume mid rest z
    rho owner out a term ty n M L ds limits G (Nat.pred fuel_bound) InitialState lhs w sign ret J
    clock (normalization_error err) Get Hit Ask End Low
    (NativeCxxLogic.fetch_root _ _ _ _ Read Below) Builder Take TypeAt Tail Here View Later
    (or_intror (ex_intro _ err (conj eq_refl Error))) Never
    ltac:(intros;exact (refusal_after_charge i _ _ _ _ _ _ _ _ _ _ _ Site)))
    as (node & pre & y & post & held & Result & Split & Before & After & At & Path & Seen).
  destruct Result as [(error & Eq & Detail & Paid & ->)|(u & Bad & _)];[|discriminate Bad].
  refine (literal_rejection_blocked i tau own h q g R v l t fees resume y post z rho owner held
    a ret J M (after error (S clock)) error reply k K base stamp part f left d right j source
    Get Hit Ask End After At Seen (unwind_suffix _ _ _ _ _ _ _ Never Split Before)
    (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Closed Split Before Path)
    Reports _ Detail Reply Site).
  unfold after;destruct (owns_storage error);lia.
Qed.

Definition truth_returned i x es z sigma owner storage a arg holds cb k K M n q f left d right j source env places finish :=
  let F := truth_stack (Caller k::K) n f d j in
  let N := truth_store (eq_store M n q 1 false) f left d right j source in
  let first := at_host i sigma owner storage (ask_truth a arg holds cb) F in
  let reached cmd J L clock :=
    exists gap mid rest out, let final := at_host i sigma owner out cmd J in
    es = gap ++ rest /\ runs x gap mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first gap final /\ client_at i final (sigma,Running cmd J (State L clock)) in
  exists ds limits G,
    let model L := NativeKernelLinear.builder_at L a ds limits G fuel_bound InitialState in
    model N /\
    exists clock, S (S j) < clock /\ reached (request_done a env places (fun u => Leave (finish u))) K M clock.

Lemma return_truth : forall ctx im tau own h q f K v l t fees resume x es z
    sigma owner storage a arg holds cb k F M n part b left d right j source pc pl ps goal facts places finish,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let env := in_builder pc pl ps goal facts a in
  let stack := truth_stack (Caller k::F) n b d j in
  let N := truth_store (eq_store M n part 1 false) b left d right j source in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current ->
  a < n -> S n < b -> b < d -> d < j -> truth_return cb -> builder_answer a env places (fun u => Leave (finish u)) k ->
  reports_to k -> rejection_blocked i x es z
    (at_host i sigma owner storage (ask_truth a arg holds cb) stack) owner k F M n ->
  open_builder i x es z (at_host i sigma owner storage (ask_truth a arg holds cb) stack) owner finish F M a ->
  (exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState) ->
  no_unwind_at i x es z -> table_free x es ->
  truth_advanced i x es z sigma owner storage a arg holds cb stack N (S (S j)) ->
  places <> [] /\ truth_returned i x es z sigma owner storage a arg holds cb k F M n part b left d right j source env places finish.
Proof.
  intros * Ow Fit Get Hit Ask End Born Early Later Last Reply Answer Reports Block Unfinished Ready Safe Free
    (ds & limits & G & Builder & Which).
  destruct Which as [(c & Low & gap & mid & rest & out & Cut & Head & Tail & At & Walk & Seen)|
    [(ret & J & L & c & Low & (gap & mid & rest & out & Cut & Head & Tail & At & Walk & Seen) & _)|
     (term & ty & value & w & sign & ret & J & L & c & Low &
       (gap & mid & rest & out & Cut & Head & Tail & At & Walk & Seen) & Model & Read & Off &
       Size & TypeRead & Other & Width & Decline & Continue)]].
  - destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    pose proof (Boundary.truth_passed (actual i) a M n part b left d right j source k F cb env places finish c
      fields Born Early Later Last Obj Reply Answer) as Done.
    set (next := request_done a env places (fun u => Leave (finish u))).
    assert (Open : forall saved, after_charge (at_host i sigma owner saved next F)).
    { intros saved. unfold next,request_done,env. destruct places as [|p [|p' rest']];exact I. }
    destruct (through_charge i tau own h q f K v l t fees resume z mid rest sigma owner out
      (Running (cb (accepted VUnit)) stack (State N c)) (Running next F (State M (S c))) []
      Get Hit Ask End Tail At Seen I Open Done (or_introl eq_refl))
      as (events & pt & rem & saved & Split & Before & After & Here & Steps & Arrived).
    split.
    { intros Eq. subst places.
      destruct Ready as (decls & limits0 & G0 & Model).
      exact (no_final_value i tau own h q f K v l t fees resume pt rem z sigma owner saved a finish F M (S c)
        decls limits0 G0 fuel_bound InitialState Get Hit Ask End After Here Arrived Model
        (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unfinished Cut Head Walk) Split Before Steps)). }
    exists ds,limits,G. split;[exact Builder|].
    exists (S c). split;[lia|]. exists (gap ++ events),pt,rem,saved.
    split;[now rewrite Cut,Split,app_assoc|].
    exact (conj (routed_join _ _ _ _ _ Head Before) (conj After (conj Here
      (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Steps) Arrived)))).
  - exfalso. exact (impossible_table i tau own h q f K v l t fees resume mid rest z
      sigma owner out a ret J L c Get Hit Ask End Tail At Seen (table_free_suffix _ _ _ _ _ Free Cut Head)).
  - exfalso. refine (rejected_literal_before i tau own h q f K v l t fees resume mid rest z
      sigma owner out a term ty ret J L c ds limits G value w sign cb k F M n part b left d right j source
      Get Hit Ask End Seen Model TypeRead (unwind_suffix _ _ _ _ _ _ _ Safe Cut Head)
      (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Cut Head Walk) ltac:(lia) Reports Reply (proj2 Decline) _).
    exact (literal_value_before ctx im tau own h q f K v l t fees resume mid rest z
      sigma owner out a term ty ret J L c ds limits G value w sign
      Ow Fit Get Hit Ask End Tail At Seen Model Read Off Size TypeRead Other
      (unwind_suffix _ _ _ _ _ _ _ Safe Cut Head) (table_free_suffix _ _ _ _ _ Free Cut Head)).
Qed.

Definition checked_operand i y suffix z rho owner storage J M a n refute p k w sign lhs rhs :=
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  ((w = 1 /\ sign = false /\ pair_after true i y suffix z rho owner storage J M a n refute p k lhs rhs) \/
    (Nat.eqb w 1 && negb sign) = false /\
    exists cl events mid rest saved L decls limits G r St,
      let q := equality_part p cl in let H := eq_store M n q w sign in
      let F := equality_frame n (Caller k::J) in let c := S (S (S n)) in
      let term := NativeCxxValue.member q F_lhs in let ty := at_cell (S n) in
      let call := normal_call a term ty c in
      let stack := division_stack c (proposition_lhs refute a p n) F in
      let here := at_host i rho owner saved call stack in let newer := frame_at a L c true in
      suffix = events ++ rest /\ runs y events mid /\ runs mid rest z /\
      requests events = [] /\ host_walk first events here /\ at_client mid here /\
      client_at i here (rho,Running call stack newer) /\
      lookup (root p) M = Some cl /\ took_level a H (S r) L /\
      NativeKernelLinear.builder_at (memory newer) a decls limits G r St /\
      fetch (memory newer) term = Some (enc_of_term lhs) /\ root term < a /\
      NativeKernelLinear.builder_at H a decls limits G (S r) St /\
      fetch (memory newer) ty = Some (NativeUnrTableArguments.type_value w sign) /\
      loaded_cache i mid rest z rho owner saved a term ty c L decls limits lhs w sign refute p n F).

Lemma check_operand : forall ctx im tau own h q f K v l t fees resume y suffix z
    rho owner out J M a n refute p send w sign lhs rhs,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  let c := proposition_call refute a p send in let first := at_host i rho owner out c J in
  let Q := Syntax.PEq (Syntax.TInt w sign) lhs rhs in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current -> runs y suffix z -> at_client y first ->
  a < n -> client_at i first (rho,Running c J (State M n)) ->
  fetch M p = Some (enc_of_prop Q) -> root p < a ->
  NativeKernelTrees.term_fits lhs -> NativeKernelTrees.term_fits rhs ->
  no_unwind_at i y suffix z -> rejection_blocked i y suffix z first owner send J M n -> reports_to send ->
  (exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState) ->
  direct_normal i y suffix z rho owner out J M a n refute p send Q ->
  checked_operand i y suffix z rho owner out J M a n refute p send w sign lhs rhs.
Proof.
  intros * Ow Fit Get Hit Ask End Tail Arrived Born Seen Read Prior Left Right Paid Block Reports Ready Direct.
  destruct (Nat.eqb w 1 && negb sign) eqn:Bit.
  - left. rewrite andb_true_iff,Nat.eqb_eq,negb_true_iff in Bit. destruct Bit as [-> ->].
    split;[reflexivity|]. split;[reflexivity|].
    pose proof Ready as (decls & limits & G & Builder).
    refine (advance_pair ctx im tau own h q f K v l t fees resume y suffix z
      rho owner out J M a n refute p send lhs rhs Ow Fit Get Hit Ask End Born Prior Left _).
    refine (both_before_load i tau own h q f K v l t fees resume y suffix z
      rho owner out J M a n refute p send lhs rhs Get Hit Ask End Paid Born Block Reports Ready _).
    exact (boolean_pair_before ctx im tau own h q f K v l t fees resume y suffix z
      rho owner out J M a n refute p send lhs rhs decls limits G fuel_bound InitialState
      Ow Fit Get Hit Ask End Tail Arrived Born Seen Builder Read Prior Left Right Paid).
  - right. split;[exact Bit|].
    destruct (Direct w sign lhs rhs eq_refl Bit) as
      (cl & events & pt & event0 & rem & held & L & decls & limits & G & r & St &
       Eq & Begin & More & Free & Text & StartAt & View & Look & Take & Model & Term & Low & Size & Current & TypeRead).
    exists cl,events,pt,(event0::rem),held,L,decls,limits,G,r,St.
    refine (conj Eq (conj Begin (conj More (conj Free (conj Text (conj StartAt
      (conj View (conj Look (conj Take (conj Model (conj Term (conj Low _)))))))))))).
    split;[exact Current|]. split;[exact TypeRead|].
    pose proof (unwind_suffix _ _ _ _ _ _ _ Paid Eq Begin) as SafeTail.
    pose proof (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Eq Begin Text) as Open.
    refine (cache_after_preparation i tau own h q f K v l t fees resume pt (event0::rem) z
      rho owner held a _ (at_cell (S n)) (S (S (S n))) M L decls limits lhs w sign
      refute p n (equality_part p cl) send J
      Get Hit Ask End ltac:(lia) SafeTail Open Reports _).
    refine (position_after_normal i tau own h q f K v l t fees resume pt (event0::rem) z
      rho owner held a _ (at_cell (S n)) (S (S (S n))) _ L decls limits G r St lhs w sign
      refute p n _ Get Hit Ask End ltac:(lia) ltac:(cbn [root at_cell];lia)
      Current Take TypeRead SafeTail _).
    exact (continue_normal ctx im tau own h q f K v l t fees resume pt (event0::rem) z
      rho owner held a _ _ _ _ _ _ decls limits G r St lhs
      Ow Fit Get Hit Ask End More StartAt View Model Term Size).
Qed.

End OperandHistory.

Definition operand_reached i x es z :=
  exists prefix y suffix rho owner storage J M a refute p k w sign lhs rhs,
    let base := proposition_call refute a p k in let first := at_host i rho owner storage base J in
    es = prefix ++ suffix /\ runs x prefix y /\ runs y suffix z /\
    at_client y first /\ client_at i first (rho,Running base J (State M (S a))) /\
    fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) lhs rhs)) /\ root p < a /\
    NativeKernelTrees.term_fits lhs /\ NativeKernelTrees.term_fits rhs /\
    (exists pc pl ps goal facts places finish,
      builder_answer a (in_builder pc pl ps goal facts a) places (fun u => Leave (finish u)) k /\
      Boundary.remaining_facts a M (List.length places) (in_builder pc pl ps goal facts a) places /\
      open_builder i y suffix z first owner finish J M a /\
      exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound Linear.empty) /\
    checked_operand Linear.empty i y suffix z rho owner storage J M a (S a) refute p k w sign lhs rhs.

Definition loaded_operand i init es z :=
  operand_reached i (NativeUnrTableRouting.initial i init) es z.

Lemma since_declaration : forall ctx im init es z tau own h q f K v l t fees resume
    prefix x post first owner k F M n j args,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current ->
  no_unwind_before i init es z -> es = prefix ++ post -> runs (NativeUnrTableRouting.initial i init) prefix x ->
  builder_born i first x post z owner k F M n j args ->
  operand_reached i x post z.
Proof.
  intros * Ow Fit Get Hit Ask End Safe Cut Prefix
    (pc & goal & pl & rows & locals & fs & mid & rho & base & J & context & limit & ps & target &
      facts & ret & addr & offset & count & d & setup & before & saved & after & suffix &
      Variant & Args & _ & Split & Start & _ & _ & _ & _ & _ & _ & Steps & _ & _ & Step &
      At & Here & Run & Ready & Selected).
  destruct Selected as (gap & y & ev & rest & out & places & send & refute & p & Q &
    Part & Quiet & Head & Tail & Walk & Arrived & Seen & Choice & Answer &
    Read & Prior & Good & Valid & Which & Reports & Report & Remaining & Accepted & Block & NotDone & Initial & Direct).
  set (a := S (S (S (S d)))) in *.
  set (value := NativeUnrTableBuilder.empty_builder context limit addr offset count) in *.
  set (N := memory (born value (State (system_cells M n rows locals) a))) in *.
  destruct Q as [ty lhs rhs| | | | | |];try contradiction.
  destruct ty as [w sign| | |];try contradiction.
  destruct Good as [Width [Left Right]].
  set (front := fs ++ setup ++ BeginCell value :: gap).
  assert (Seq : post = front ++ ev :: rest).
  { unfold front. rewrite Split,Part. now repeat rewrite <- app_assoc. }
  assert (Course : runs x front y).
  { eapply routed_join;[exact Start|].
    eapply routed_join;[exact Steps|]. econstructor;eassumption. }
  pose proof (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) Seq Course) as Paid.
  exists front,y,(ev::rest),rho,owner,out,(Automatic a::J),N,a,refute,p,send,w,sign,lhs,rhs.
  split;[exact Seq|]. split;[exact Course|].
  refine (conj Tail (conj Arrived (conj Seen (conj Read (conj Prior (conj Left (conj Right _))))))).
  split;[exists context,limit,ps,target,facts,places,ret;exact (conj Answer (conj Remaining (conj NotDone Ready)))|].
  exact (check_operand Linear.empty ctx im tau own h q f K v l t fees resume y (ev::rest) z
    rho owner out (Automatic a::J) N a (S a) refute p send w sign lhs rhs
    Ow Fit Get Hit Ask End Tail Arrived (Nat.lt_succ_diag_r a) Seen Read Prior Left Right Paid Block
    Reports Ready Direct).
Qed.

Lemma include_operand : forall i init es z x pre post,
  es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  operand_reached i x post z -> loaded_operand i init es z.
Proof.
  intros * -> Start
    (front & y & rest & rho & owner & storage & J & M & a & refute & p & k & w & sign & lhs & rhs &
      Split & Before & More).
  exists (pre ++ front),y,rest,rho,owner,storage,J,M,a,refute,p,k,w,sign,lhs,rhs.
  split;[now rewrite Split,app_assoc|].
  exact (conj (routed_join _ _ _ _ _ Start Before) More).
Qed.

Lemma operand_before_load : forall ctx im init es z tau own h q f K v l t fees resume
    prefix x post first owner k F M n j args,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current ->
  no_unwind_before i init es z -> es = prefix ++ post -> runs (NativeUnrTableRouting.initial i init) prefix x ->
  builder_born i first x post z owner k F M n j args ->
  loaded_operand i init es z.
Proof.
  intros * Ow Fit Get Hit Ask End Safe Cut Prefix Born.
  exact (include_operand _ _ _ _ _ _ _ Cut Prefix
    (since_declaration ctx im init es z tau own h q f K v l t fees resume prefix x post first owner k F
      M n j args Ow Fit Get Hit Ask End Safe Cut Prefix Born)).
Qed.

Lemma cache_used : forall i x es z sigma owner storage a term ty n L ds limits lhs w sign refute p b K,
  table_free x es ->
  loaded_cache i x es z sigma owner storage a term ty n L ds limits lhs w sign refute p b K -> False.
Proof.
  intros * Free (t & events & rho & out & d & mid & rest & Part & Head & Tail & Where & _).
  exact (diff_true_false (Free events mid rest _ Part Head Where)).
Qed.

Section RemainingHistory.
Variable InitialState : Linear.state.

Lemma comparison_used : forall i x es z sigma owner storage a refute p cl n M k K right f d lhs,
  table_free x es ->
  comparison_lookup InitialState i x es z sigma owner storage a refute p cl n M k K right f d lhs -> False.
Proof.
  intros * Free (gap & mid & rest & out & events & pt & ev & rem & held & L & decls & limits & G &
      Cut & Prefix & Suffix & Arrived & Walk & Seen & Split & Before & After & Quiet & At & Steps & View &
      Take & Model & Cache).
  eapply cache_used;[|exact Cache].
  exact (table_free_suffix _ _ _ _ _ (table_free_suffix _ _ _ _ _ Free Cut Prefix) Split Before).
Qed.

Definition accepted_request i y suffix z first owner J M a n env places finish :=
  places <> [] /\
  exists prefix mid rest sigma saved clock,
    let next := request_done a env places (fun u => Leave (finish u)) in
    let final := at_host i sigma owner saved next J in
    n < clock /\ suffix = prefix ++ rest /\ runs y prefix mid /\ runs mid rest z /\
    at_client mid final /\ host_walk first prefix final /\
    client_at i final (sigma,Running next J (State M clock)) /\ no_unwind_at i mid rest z.

Lemma accepted_without_table : forall ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume
    y suffix z rho owner storage J M a n refute p k w sign lhs rhs pc pl ps goal facts places finish,
  let i := Check ctx im in let current := at_host i tau0 own0 h0 (Load q0 f0) K0 in
  let first := at_host i rho owner storage (proposition_call refute a p k) J in
  let env := in_builder pc pl ps goal facts a in
  owed i -> fit (environment i) ->
  fetch (memory (src own0 h0)) q0 = Some v -> expression_load q0 v = Some (l,t) ->
  f0 v = Acquire fees resume -> at_client z current -> a < n ->
  builder_answer a env places (fun u => Leave (finish u)) k ->
  open_builder i y suffix z first owner finish J M a ->
  (exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState) ->
  table_free y suffix -> checked_operand InitialState i y suffix z rho owner storage J M a n refute p k w sign lhs rhs ->
  accepted_request i y suffix z first owner J M a n env places finish.
Proof.
  intros * Ow Fit Get Hit Ask End Born Answer Unfinished Ready Free1 Which.
  destruct Which as [(_ & _ & Pair)|(_ & cl & events & mid & rest & saved & L & decls & limits & G & r & St &
      Split & Before & After & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cache)].
  2: { exfalso. eapply cache_used;[|exact Cache]. exact (table_free_suffix _ _ _ _ _ Free1 Split Before). }
  destruct Pair as (cl & decls & limits & G & r & St & left & right & f & d & events & sigma & out & mid & rest &
    Name & Value & Model & Split & Before & After & Here & Walk & Seen & Small & Large & Good & Valid &
    AnsL & AnsR & Reports & Safe & Block & Fresh & Route).
  pose proof (table_free_suffix _ _ _ _ _ Free1 Split Before) as Free2.
  destruct Route as [(w0 & s0 & z0 & Lit & ret & gap & pt & rem & held & ValidRet & Cut & Head & Tail & At &
      Steps & View & Advance)|[NotR [(w0 & s0 & z0 & Lit & ret & gap & pt & rem & held & ValidRet & Cut &
      Head & Tail & At & Steps & View & Advance)|[NotL Compared]]]].
  3: { exfalso. eapply comparison_used;[exact Free2|exact Compared]. }
  all: pose proof (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unfinished Split Before Walk) Cut Head Steps) as Pending.
  1: set (j := S d);set (from := d).
  2: set (j := S (S d));set (from := f).
  all: pose proof (return_truth InitialState ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume pt rem z sigma owner held
    a _ _ ret k J M n (equality_part p cl) f left d right j from pc pl ps goal facts places finish
    Ow Fit Get Hit Ask End Born Small Large ltac:(unfold j;lia) ValidRet Answer Reports
    (rejected_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Cut Head Steps) Pending Ready
    (unwind_suffix _ _ _ _ _ _ _ Safe Cut Head) (table_free_suffix _ _ _ _ _ Free2 Cut Head) Advance) as Passed.
  all: destruct Passed as (Nonempty & ds & bounds & G0 & Old & clock & Later & hist & dest & tail & saved &
    Divide & Start & Remain & On & Action & Image).
  all: split;[exact Nonempty|];exists (events ++ gap ++ hist),dest,tail,sigma,saved,clock.
  all: split;[lia|];split;[rewrite Split,Cut,Divide;now repeat rewrite <- app_assoc|].
  all: exact (conj (routed_join _ _ _ _ _ Before (routed_join _ _ _ _ _ Head Start)) (conj Remain (conj On
    (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _
      (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ Action)) (conj Image
        (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Head) Divide Start)))))).
Qed.

Lemma no_remaining_charge : forall ctx im tau own h q f K v l t fees resume z,
  let i := Check ctx im in let current := at_host i tau own h (Load q f) K in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some v -> expression_load q v = Some (l,t) ->
  f v = Acquire fees resume -> at_client z current ->
  forall places x es sigma owner storage a env finish J M n ds limits G,
    let cmd := request_done a env places (fun u => Leave (finish u)) in
    let first := at_host i sigma owner storage cmd J in
    runs x es z -> at_client x first -> client_at i first (sigma,Running cmd J (State M n)) ->
    NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState ->
    Boundary.remaining_facts a M (List.length places) env places ->
    open_builder i x es z first owner finish J M a ->
    no_unwind_at i x es z -> table_free x es -> False.
Proof.
  intros * Ow Fit Get Hit Ask End places. induction places as [|p tail IH].
  all: intros x es sigma owner storage a env finish J M n ds limits G cmd first
    Run Begin Site Builder Remaining Open Safe Free.
  - exact (no_final_value i tau own h q f K v l t fees resume x es z
      sigma owner storage a finish J M n ds limits G fuel_bound InitialState
      Get Hit Ask End Run Begin Site Builder Open).
  - destruct Remaining as (_ & pc & pl & ps & goal & facts & Fs & P & j & Env & Goal & Low &
      Size & Admit & Sizes & Valid & Len & Points).
    subst env. pose proof Open as (F & N & cell & Frames & Heap & _).
    assert (Earlier : forall m arg Q, nth_error (p::tail) m = Some arg -> nth_error Fs (j+m) = Some Q ->
      root arg < a /\ fetch N arg = Some (enc_of_prop Q)).
    { intros m arg Q Index At. destruct (Points _ _ _ Index At) as [Prior Found].
      rewrite Heap,NativeCxxLogic.fetch_there in Found by lia. now split. }
    destruct (fact_tail a N cell j p tail Fs Len Earlier) as (Later & Typed).
    rewrite <- Heap in Typed.
    assert (Count : S j + List.length tail = List.length Fs) by (cbn [List.length] in Len;lia).
    assert (Next : forall m arg Q, nth_error tail m = Some arg -> nth_error Fs (S j+m) = Some Q ->
      root arg < a /\ fetch M arg = Some (enc_of_prop Q)).
    { intros m arg Q Index At. destruct (Later _ _ _ Index At) as [Prior Found].
      rewrite Heap,NativeCxxLogic.fetch_there by lia. now split. }
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ Site)) as Born.
    change (a < n) in Born.
    destruct (initial_turn (actual i) pc pl ps goal facts a tail (fun u => Leave (finish u))
      J M n fields Obj Typed) as (k & Dispatch & Answer & Reports & Report).
    destruct (builder_choice M a goal Fs P tail (S j) k Goal Low Size Admit Sizes Valid Count Next)
      as (refute & arg & Q & Choice & Read & Prior & Good & Allowed & Which).
    assert (Branch : tail = [] <-> refute = true).
    { destruct Which as [(-> & -> & _)|(rem & -> & -> & _)];split;congruence. }
    rewrite Choice in Dispatch. set (call := proposition_call refute a arg k).
    destruct (through_charge i tau own h q f K v l t fees resume z x es sigma owner storage
      (Running cmd J (State M n)) (Running call J (State M n)) []
      Get Hit Ask End Run Begin Site I ltac:(intros;destruct refute;exact I) Dispatch (or_introl eq_refl))
      as (events & mid & rest & out & Part & Head & Tail & At & Walk & View).
    pose proof (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Part Head Walk) as Pending.
    pose proof (unwind_suffix _ _ _ _ _ _ _ Safe Part Head) as Never.
    pose proof (table_free_suffix _ _ _ _ _ Free Part Head) as Quiet.
    set (env := in_builder pc pl ps goal facts a).
    destruct (live_request i tau own h q f K v l t fees resume mid rest z sigma owner out a refute
      arg k J M n env tail finish Q ds limits G fuel_bound InitialState
      Get Hit Ask End Tail At View Builder Answer Read Branch Reports Report Pending) as [FalseCase Block].
    destruct Q as [ty lhs rhs| | | | | |];try contradiction.
    destruct ty as [w sign| | |];try contradiction.
    pose proof (normal_before_charge i tau own h q f K v l t fees resume mid rest z sigma owner out
      J M a n refute arg k (Syntax.PEq (Syntax.TInt w sign) lhs rhs)
      ds limits G (Nat.pred fuel_bound) InitialState
      Get Hit Ask End Tail At Born View Builder Read Prior Good) as Direct.
    destruct Good as [Width [Left Right]].
    assert (Ready : exists ds limits G, NativeKernelLinear.builder_at M a ds limits G fuel_bound InitialState)
      by (exists ds,limits,G;exact Builder).
    pose proof (check_operand InitialState ctx im tau own h q f K v l t fees resume mid rest z
      sigma owner out J M a n refute arg k w sign lhs rhs Ow Fit Get Hit Ask End Tail At Born View
      Read Prior Left Right Never Block Reports Ready Direct) as Checked.
    destruct (accepted_without_table ctx im tau own h q f K v l t fees resume mid rest z
      sigma owner out J M a n refute arg k w sign lhs rhs pc pl ps goal facts tail finish
      Ow Fit Get Hit Ask End Born Answer Pending Ready Quiet Checked)
      as (Nonempty & pre & pt & rem & rho & held & clock & Time & Split & Before & After & Here & Steps & Seen & Protected).
    refine (IH pt rem rho owner held a env finish J M clock ds limits G After Here Seen Builder _
      (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Split Before Steps)
      Protected (table_free_suffix _ _ _ _ _ Quiet Split Before)).
    split;[lia|]. exists pc,pl,ps,goal,facts,Fs,P,(S j).
    exact (conj eq_refl (conj Goal (conj Low
      (conj Size (conj Admit (conj Sizes (conj Valid (conj Count Next)))))))).
Qed.

End RemainingHistory.

Lemma literal_before_charge : forall ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume x es z,
  let i := Check ctx im in let current := at_host i tau0 own0 h0 (Load q0 f0) K0 in
  owed i -> fit (environment i) ->
  fetch (memory (src own0 h0)) q0 = Some v -> expression_load q0 v = Some (l,t) ->
  f0 v = Acquire fees resume -> at_client z current ->
  table_free x es -> operand_reached i x es z -> False.
Proof.
  intros * Ow Fit Get Hit Ask End Free (prefix & y & suffix & rho & owner & storage & J & M & a & refute & p & k & w & sign & lhs & rhs &
    Seq & Start & Remain & On & See & Read & Prior & Left & Right & (pc & pl & ps & goal & facts & places & finish & Answer & Remaining & Unfinished & Ready) & Which).
  pose proof (table_free_suffix _ _ _ _ _ Free Seq Start) as Free1.
  destruct (accepted_without_table Linear.empty ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume y suffix z
    rho owner storage J M a (S a) refute p k w sign lhs rhs pc pl ps goal facts places finish
    Ow Fit Get Hit Ask End (Nat.lt_succ_diag_r a) Answer Unfinished Ready Free1 Which)
    as (Nonempty & gap & pt & rem & sigma & held & clock & Time & Split & Before & After &
      Here & Steps & Seen & Protected).
  destruct Ready as (ds & limits & G & Builder).
  exact (no_remaining_charge Linear.empty ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume z
    Ow Fit Get Hit Ask End places pt rem sigma owner held a
    (in_builder pc pl ps goal facts a) finish J M clock ds limits G After Here Seen Builder Remaining
    (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unfinished Split Before Steps)
    Protected (table_free_suffix _ _ _ _ _ Free1 Split Before)).
Qed.

From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableArguments.

Lemma miss_scope : forall E M c a term ty n f key K v w sign ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> fetch M ty = Some (type_value w sign) ->
  exists g pc pl rev,
    fetch M pc = Some (enc_context ds rev) /\ fetch M (extend g (at_cell f) PSome) = Some (enc_of_term v) /\
    fetch M pl = Some (enc_limits limits) /\ limits_at M (RLoc pl) limits /\
    passage E [] (Running (value_miss a term ty n f key) K (State M c))
      (Running (polynomial_call a term ty n f key g pl w sign) K (State M (S c))).
Proof.
  intros * (gen & ob & pc & pl & lv & rev & q & first & t & before & tail &
    Index & Obj & Pc & Ctx & Fits & Pl & Limit & Size & _) Norm Ty.
  destruct Obj as (hints & vt & xt & dt & rt & _ & -> & _).
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Index) as Fetch.
  pose proof (NativeCxxLogic.fetch_member _ _ F_limits_ _ (VRef pl) Fetch eq_refl) as At.
  unfold fetch in Norm. cbn [root at_cell] in Norm.
  destruct (lookup f M) as [[g b]|] eqn:Place;[|discriminate Norm]. injection Norm as ->.
  exists g,pc,pl,rev. refine (conj Ctx (conj _ (conj Limit (conj (conj Size Limit) _)))).
  - unfold fetch. change (root _) with f. rewrite Place.
    cbn [current version extend is_dynamic at_cell generation]. now rewrite Nat.eqb_refl.
  - exact (enter_polynomial _ _ _ _ _ _ _ _ _ _ g pl v w sign Ty Place At).
Qed.


From CppL Require NativeUnrTableBuildReturn NativeUnrTableCopyReceipt.

Lemma polynomial_payment : forall E M n a term ty f key err d K,
  core_error err ->
  local_payment E (Running (polynomial_after (prepared_env a term ty n f key) (prepared_exit n)
    (polynomial_error err)) K (State M d)) (copy_request err (S d)).
Proof. intros *;error_read "read". Qed.

Definition polynomial_exit i x es z rho owner out a term ty n f key K M d value :=
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let first := at_host i rho owner out (polynomial_after env ret value) K in
  exists err events mid tail saved,
    let answer := rejected_answer (actual i) d err in
    let final := ends (fun v => ret (CReturn v)) K (State M (after err (S d))) answer in
    let here := actual_client i rho owner saved final in
    value = polynomial_error err /\ core_error err /\ refusal (actual i) err (S d) = None /\
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    at_client mid here /\ host_walk first events here /\ client_at i here (rho,final) /\
    no_unwind_at i mid tail z.

From CppL Require NativeUnrTableExpressionFrame NativeUnrTableBuildRead NativeUnrTableBuildBounded
  NativeUnrTableBuildMonomials NativeUnrTablePathValue NativeKernelLinearSteps NativeUnrTableSave.


Lemma no_polynomial_exit : forall i tau own h q read F raw l t fees resume x post z
    rho owner out a term ty n f key K M d value finish J base k,
  let current := at_host i tau own h (Load q read) F in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let first := at_host i rho owner out (polynomial_after env ret value) K in
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,t) ->
  read raw = Acquire fees resume -> at_client z current ->
  Boundary.value_frame a n K M -> error_source k ->
  Boundary.refusal_origin (actual i) a finish J base K M k ->
  open_builder i x post z first owner finish J base a ->
  polynomial_exit i x post z rho owner out a term ty n f key K M d value -> False.
Proof.
  intros * Get Hit Ask End Frame Report Origin Open
    (err & steps & mid & tail & saved & _ & Error & Paid & Cut & Before & After & At & Walk & View & Safe).
  destruct (Origin n Frame) as (reply & frames & N & links & places & stamp &
    Low & Size & Answer & Restore & _ & Shape).
  set (c := after err (S d)) in *.
  set (v := RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)).
  assert (Ok : rejected_answer (actual i) d err = NativeUnrTableLogic.Normal v)
    by (unfold rejected_answer;now rewrite Paid).
  rewrite Ok in At,Walk,View.
  assert (Time : stamp <= c).
  { destruct Frame as (b & w & sign & u & cb & L & R & Early & Bound & _ & ->).
    pose proof (running_below _ _ _ _ _ _ _ _ View _ _
      (NativeCxxHeapLogic.lookup_cons_eq (key_cell u b) (Cell 0 (enc_typed w sign u)) _)) as Late.
    unfold key_cell,after in Late. destruct (owns_storage (enc_of_term u));lia. }
  set (later := Running (reply v) frames (State N c)).
  assert (Last : forall held, after_charge (actual_client i rho owner held later)).
  { intros held. destruct Shape as [(refute & p & part & w & sign & Equal & _)|
      (cb & part & g & lhs & d0 & rhs & j & source & _ & Site)].
    - subst reply. destruct refute;exact I.
    - exact (refusal_after_charge i a cb _ _ reply frames N rho owner held err Site). }
  destruct (through_charge i tau own h q read F raw l t fees resume z mid tail rho owner saved
    (ends (fun v => ret (CReturn v)) K (State M c) (NativeUnrTableLogic.Normal v))
    later [] Get Hit Ask End After At View I Last (Restore c (NativeUnrTableLogic.Normal v)) (or_introl eq_refl))
    as (events & y & rest & live & Split & Start & Remain & Here & Move & Seen).
  pose proof (paid_report _ Report) as Reports.
  pose proof (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open Cut Before Walk) as Pending.
  pose proof (reject_unfinished i tau own h q read F raw l t fees resume y rest z _ owner a k
    J base stamp links places finish Get Hit Ask End Low Answer Reports
    (open_builder_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Split Start Move)) as Block.
  pose proof (unwind_suffix _ _ _ _ _ _ _ Safe Split Start) as Never.
  destruct Shape as [(refute & p & part & w & sign & Eq1 & Eq2 & Eq3)|
      (cb & part & g & lhs & d0 & rhs & j & source & Truth & Site)].
  - subst reply frames N. exact (reject_exit_blocked i tau own h q read F raw l t fees resume y rest z
      rho owner live later k J base stamp c err Get Hit Ask End Remain Here Seen Never
      Block Reports Time Error
      (reject_expression refute (actual i) a p stamp base part w sign (Caller k::J) c err LeftValue Error)
      (reject_first_payment refute (actual i) a p stamp base part w sign (Caller k::J) c err Error)).
  - exact (literal_rejection_blocked i tau own h q read F raw l t fees resume y rest z
      rho owner live a reply frames N c err cb k J base stamp part g lhs d0 rhs j source
      Get Hit Ask End Remain Here Seen Never Block Reports Time Error Truth Site).
Qed.

Definition entered_operand i x es z sigma owner storage a term ty n f key K M d w sign poly :=
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let J := expression_stack d K in let c := expression_body env ret d in
  let first := at_host i sigma owner storage c J in
  let cmd := NativeUnrTableExpressionFrame.next_operand a term ty n f key d w poly in
  let N := NativeUnrTableExpressionFrame.operand_cells M d w sign poly in
  exists events rho out clock mid tail,
    let target := at_host i rho owner out cmd J in
    S (S d) <= clock /\ es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    at_client mid target /\ host_walk first events target /\
    client_at i target (rho,Running cmd J (State N clock)) /\ no_unwind_at i mid tail z.

Lemma operand_during : forall ctx im tau own h q read F raw l x fees next y es z
    sigma owner storage a term ty n f key K M d w sign poly ds limits G r St,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) F in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let J := expression_stack d K in let c := expression_body env ret d in
  let L := expression_cells M d w sign poly 0 [] 0 in let clock := S (S d) in
  let first := at_host i sigma owner storage c J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  runs y es z -> at_client y first -> client_at i first (sigma,Running c J (State L clock)) ->
  NativeKernelLinear.builder_at L a ds limits G r St -> fetch L ty = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true -> NativeKernelLinear.polynomial_fits w sign poly ->
  no_unwind_at i y es z ->
  entered_operand i y es z sigma owner storage a term ty n f key K M d w sign poly.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Seen Builder Ty Width Fits Safe.
  destruct poly as [[|[fs cf] ms] constant].
  2: { destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
       set (poly := ((fs,cf)::ms,constant)).
       set (route := NativeUnrTableBuildMonomials.first_route poly d).
       set (j := NativeUnrTablePathValue.entry_clock route clock).
       set (cmd := NativeUnrTableExpressionFrame.next_operand a term ty n f key d w poly).
       pose proof (NativeUnrTableBuildMonomials.first_factor_call (actual i) M n a term ty f key d J
         w sign fs cf ms constant clock ret fields Obj Ty Width Fits) as Steps.
       destruct (through_charge i tau own h q read F raw l x fees next z y es sigma owner storage
         (Running c J (State L clock)) (Running cmd J (State L j)) []
         Get Hit Ask End Run Begin Seen I ltac:(intros;exact I) Steps (or_introl eq_refl))
         as (events & mid & tail & out & Cut & Prefix & Suffix & Here & Walk & At).
       exists events,sigma,out,j,mid,tail. split.
       - unfold j,NativeUnrTablePathValue.entry_clock,clock. destruct route;lia.
       - exact (conj Cut (conj Prefix (conj Suffix (conj Here (conj Walk
           (conj At (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix))))))). }
  set (k := NativeUnrTableBuildRead.literal_store env ret d).
  set (call := Invoke 308 (NativeUnrTableBuildBounded.centered_args ty constant) k).
  pose proof (NativeKernelLinearSteps.residue_wide w sign constant Width (proj1 (proj2 Fits))) as Wide.
  pose proof (NativeUnrTableBuildRead.begin_literal (actual i) M n a term ty f key d J
    w sign constant clock ret Wide) as Enter.
  destruct (through_charge i tau own h q read F raw l x fees next z y es sigma owner storage
    (Running c J (State L clock)) (Running call J (State L (S clock))) []
    Get Hit Ask End Run Begin Seen I ltac:(intros;exact I) Enter (or_introl eq_refl))
    as (pre & pt & rem & saved & Cut & Prefix & Suffix & Here & Walk & At).
  destruct (G.scalar_return ctx im pt rem z tau own h q read F raw l x sigma owner saved k J
    L (S clock) ty w sign constant Ow Fit Suffix End Get Hit Here At Ty Width Wide)
    as (body & rho & out & tick & result & mid & tail & Cut2 & Head & Tail & On & Steps & View & Later & Good).
  pose proof (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix)
    Cut2 Head) as Never.
  destruct result as [value|err].
  2: { exfalso. exact (Never [] mid tail rho owner out J err (State L tick) eq_refl
         (Stay _ _ _ _) Tail On View Good). }
  set (u := Semantics.twrap w sign constant).
  change (value = RVal (V_wide u)) in Good. subst value.
  pose proof (NativeKernelLinearSteps.twrap_wide w sign constant Width Wide) as Range.
  set (cmd := NativeUnrTableExpressionFrame.next_operand a term ty n f key d w ([],constant)).
  set (N := NativeUnrTableExpressionFrame.operand_cells M d w sign ([],constant)).
  pose proof (NativeUnrTableBuildRead.literal_stored (actual i) M n a term ty f key d J w sign
    constant u tick ret Range) as Store.
  assert (Save : NativeUnrTableBuildRead.after_read env ret d = cmd).
  { exact (NativeUnrTableSave.save_begin a ty term (at_cell (S n)) (at_cell f) key (at_cell d) (S d)
      (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      (fun r => Leave (ret r))). }
  fold env in Store. rewrite Save in Store.
  destruct (through_charge i tau own h q read F raw l x fees next z mid tail rho owner out
    (Running (k (RVal (V_wide u))) J (State L tick)) (Running cmd J (State N tick)) []
    Get Hit Ask End Tail On View I ltac:(intros;exact I) Store (or_introl eq_refl))
    as (part & last & rest & live & Split & Before & After & Start & Path & Ready).
  exists (pre ++ body ++ part),rho,live,tick,last,rest. split;[unfold clock in Later;lia|].
  split;[rewrite Cut,Cut2,Split;now repeat rewrite <- app_assoc|].
  exact (conj (routed_join _ _ _ _ _ Prefix (routed_join _ _ _ _ _ Head Before))
    (conj After (conj Start (conj (NativeUnrTableArguments.walks_together _ _ _ Walk _ _
      (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ Path))
      (conj Ready (unwind_suffix _ _ _ _ _ _ _ Never Split Before)))))).
Qed.

Definition polynomial_start_by (keep : point -> list event -> hstore -> Prop -> Prop)
    i x es z rho owner out a term ty n f key K M d w sign poly :=
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let value := NativeUnrTablePathValue.read_object w sign poly in
  let first := at_host i rho owner out (polynomial_after env ret (RVal value)) K in
  let cmd := expression_body env ret d in let J := expression_stack d K in
  let B := expression_cells M d w sign poly 0 [] 0 in
  let val := enc_expression [] 0 in let e := BeginCell val in
  exists events r v t u tail saved k live,
    let here := at_host i rho owner saved (Begin val k) (Automatic d::K) in
    let last := at_host i rho owner live cmd J in
    es = events ++ e::tail /\ runs x events (r,v) /\ stepP (r,v) = Some (e,(t,u)) /\
    runs (t,u) tail z /\ host_walk first events here /\ at_client (r,v) here /\
    client_at i here (rho,Running (Begin val k) (Automatic d::K) (born value (State M d))) /\
    next (client saved) = S d /\ fst t = begin_cell (fst r) (S d) val /\
    non_table_step here = Some (e,last) /\ at_client (t,u) last /\
    client_at i last (rho,Running cmd J (State B (S (S d)))) /\ keep (t,u) tail live (no_unwind_at i (t,u) tail z).

Definition polynomial_start := polynomial_start_by (fun _ _ _ P => P).

Definition polynomial_delivery_by (keep : point -> list event -> hstore -> Prop -> Prop)
    i x es z rho owner out a term ty n f key K M d v w sign value :=
  let poly := Normalize.read w sign v in
  polynomial_exit i x es z rho owner out a term ty n f key K M d value \/
  (value = RVal (NativeUnrTablePathValue.read_object w sign poly) /\
    Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
    polynomial_start_by keep i x es z rho owner out a term ty n f key K M d w sign poly).

Definition polynomial_delivered := polynomial_delivery_by (fun _ _ _ P => P).

Lemma polynomial_delivery : forall i tau own h q read J raw l x fees next y es z
    rho owner out a term ty n f key K M d v w sign value,
  let current := at_host i tau own h (Load q read) J in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let c := polynomial_after env ret value in let first := at_host i rho owner out c K in
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  runs y es z -> at_client y first -> client_at i first (rho,Running c K (State M d)) ->
  polynomial_reply w sign v (NativeUnrTableLogic.Normal value) -> no_unwind_at i y es z ->
  polynomial_delivered i y es z rho owner out a term ty n f key K M d v w sign value.
Proof.
  intros * Get Hit Ask End Run Entered Seen [(poly & -> & OK & -> & Items)|(err & -> & Error)] Safe.
  2: { left. set (answer := rejected_answer (actual i) d err).
       set (node := ends (fun v => ret (CReturn v)) K (State M (after err (S d))) answer).
       destruct (through_payment i tau own h q read J raw l x fees next z y es rho owner out
         (Running c K (State M d)) node (copy_request err (S d))
         Get Hit Ask End Run Entered Seen ltac:(unfold node;destruct answer;exact I)
         ltac:(intros;unfold node,answer,rejected_answer;destruct (refusal _ _ _);exact I)
         (polynomial_rejected _ _ _ _ _ _ _ _ _ _ _ Error)
         (polynomial_payment _ _ _ _ _ _ _ _ _ _ _ Error))
         as (events & mid & tail & saved & Cut & Prefix & Suffix & Arrived & Steps & At).
       exists err,events,mid,tail,saved.
       refine (conj eq_refl (conj Error (conj _ (conj Cut (conj Prefix (conj Suffix (conj Arrived
         (conj Steps (conj At (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix)))))))))).
       destruct (refusal (actual i) err (S d)) as [ex|] eqn:Denied;[|reflexivity].
       exfalso. refine (no_lost_storage i y es z events mid tail rho owner saved node
         Safe Cut Prefix Suffix Arrived At ex K (State M (after err (S d))) _ _).
       - unfold node,answer,rejected_answer. now rewrite Denied.
       - unfold refusal in Denied. destruct (owns_storage err);
           [exact (serve_kind _ _ _ _ _ Denied)|discriminate]. }
  right. refine (conj eq_refl (conj OK (conj Items _))).
  set (poly := Normalize.read w sign v).
  set (obj := NativeUnrTablePathValue.read_object w sign poly).
  set (val := enc_expression [] 0). set (e := BeginCell val).
  destruct (polynomial_declaration (actual i) M n a term ty f key d K w sign poly)
    as (k & Start & Bind).
  set (L := (d,Cell 0 obj)::M).
  destruct (through_charge i tau own h q read J raw l x fees next z y es rho owner out
    (Running c K (State M d)) (Running (Begin val k) (Automatic d::K) (State L (S d))) []
    Get Hit Ask End Run Entered Seen I ltac:(intros;exact I) Start (or_introl eq_refl))
    as (pre & pt & rem & saved & Cut & Prefix & Suffix & Here & Walk & At).
  set (cmd := expression_body env ret d). set (F := expression_stack d K).
  set (B := expression_cells M d w sign poly 0 [] 0).
  assert (Step : @client_trace_in ClientOnly (actual i) (Running (Begin val k) (Automatic d::K)
    (State L (S d))) [e] (Running cmd F (State B (S (S d))))).
  { econstructor.
    - split;[reflexivity|intros;exact (conj I eq_refl)].
    - intros;reflexivity.
    - cbn [born NativeCxxValue.next]. rewrite Bind. constructor. }
  destruct (NativeUnrTableBuildReturn.client_from_trace i rho owner saved (Begin val k)
    (Automatic d::K) L (S d) [e] cmd F B (S (S d)) At Step) as (live & Move & Done).
  destruct (quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Suffix Here Move eq_refl I) as (after & tail & Split & Birth & Rest & There).
  destruct pt as [[R mark] [[active client0 notes policy] count]], after as [t u].
  assert (Clock : NativeCxxValue.next (client saved) = S d).
  { destruct At as ([_ StateAt] & _). inversion StateAt. reflexivity. }
  assert (Born : stepP ((R,mark),(A.Point active client0 notes policy,count)) = Some (e,(t,u))).
  { inversion Birth as [|? j mid ? ? One Next];subst. inversion Next;subst. exact One. }
  pose proof Here as [site StartAt]. destruct active as [flag segment0].
  cbn [snd A.active fst] in StartAt. subst segment0.
  pose proof (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Born) as [_ Heap].
  rewrite Clock in Heap.
  exists pre,(R,mark),(A.Point (flag,AtClient site (at_host i rho owner saved (Begin val k)
    (Automatic d::K))) client0 notes policy,count),t,u,tail,saved,k,live.
  refine (conj (eq_trans Cut (f_equal (app pre) Split)) (conj Prefix (conj Born (conj Rest
    (conj Walk (conj Here (conj At (conj Clock (conj Heap (conj _ (conj There (conj Done _)))))))))))).
  - inversion Move as [|? j mid ? ? One Next];subst. inversion Next;subst. exact One.
  - exact (unwind_suffix _ _ _ _ _ _ _ (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) Split Birth).
Qed.

Definition polynomial_operand i x es z rho owner out a term ty n f key K M d v w sign value :=
  polynomial_delivery_by (fun entry tail saved P => P /\
    entered_operand i entry tail z rho owner saved a term ty n f key K M d w sign (Normalize.read w sign v))
    i x es z rho owner out a term ty n f key K M d v w sign value.

Lemma next_after_polynomial : forall ctx im tau own h q read F raw l x fees next y es z
    rho owner out a term ty n f key K M d v w sign value ds limits G r St,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) F in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  NativeCxxLogic.below d M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w sign) ->
  polynomial_delivered i y es z rho owner out a term ty n f key K M d v w sign value ->
  polynomial_operand i y es z rho owner out a term ty n f key K M d v w sign value.
Proof.
  intros * Ow Fit Get Hit Ask End Low Builder Ty
    [Exit|(Value & Width & Fits & events & b & p & t & u & tail & saved & k & live &
      Cut & Prefix & Step & Suffix & Walk & Here & At & Clock & Heap & Move & Done & Seen & Safe)];
    [now left|right].
  refine (conj Value (conj Width (conj Fits _))).
  exists events,b,p,t,u,tail,saved,k,live.
  refine (conj Cut (conj Prefix (conj Step (conj Suffix (conj Walk (conj Here (conj At
    (conj Clock (conj Heap (conj Move (conj Done (conj Seen (conj Safe _))))))))))))).
  destruct (NativeUnrTableBuildReturn.expression_builder M a d ds limits G r St ty w sign
    (Normalize.read w sign v) 0 [] 0 Low Builder Ty) as [Model Read].
  exact (operand_during ctx im tau own h q read F raw l x fees next (t,u) tail z rho owner live
    a term ty n f key K M d w sign _ ds limits G r St
    Ow Fit Get Hit Ask End Suffix Done Seen Model Read Width Fits Safe).
Qed.

Definition miss_answer i x es z sigma owner storage a term ty n f key K M c v w sign :=
  let env := prepared_env a term ty n f key in let k := polynomial_after env (prepared_exit n) in
  let first := at_host i sigma owner storage (value_miss a term ty n f key) K in
  exists pre y suffix g pl held events rho out d value mid tail,
    let cmd := polynomial_call a term ty n f key g pl w sign in
    let invoke := at_host i sigma owner held cmd K in
    let answer := NativeUnrTableLogic.Normal value in
    let final := response_point (actual i) rho owner out k K answer 0 in
    es = pre ++ suffix /\ runs x pre y /\ runs y suffix z /\
    host_walk first pre invoke /\ at_client y invoke /\
    client_at i invoke (sigma,Running cmd K (State M (S c))) /\
    suffix = events ++ tail /\ runs y events mid /\ runs mid tail z /\
    at_client mid final /\ host_walk invoke events final /\
    client_at i final (rho,ends k K (State M d) answer) /\
    S c <= d /\ polynomial_reply w sign v answer /\ no_unwind_at i mid tail z /\
    polynomial_operand i mid tail z rho owner out a term ty n f key K M d v w sign value.

Lemma miss_before_load : forall ctx im tau own h q read J raw l x fees next y es z
    sigma owner storage a term ty n f key K M c v w sign ds limits G r St,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) J in
  let cmd := value_miss a term ty n f key in let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  runs y es z -> at_client y first -> client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w sign) -> fits_width w -> no_unwind_at i y es z ->
  miss_answer i y es z sigma owner storage a term ty n f key K M c v w sign.
Proof.
  intros * Ow Fit Get Hit Ask End Run Begin Seen Builder Norm Size Ty Width Safe.
  destruct (miss_scope (actual i) M c a term ty n f key K v w sign ds limits G r St Builder Norm Ty)
    as (g & pc & pl & rev & Context & Input & Limit & Valid & Enter).
  set (call := polynomial_call a term ty n f key g pl w sign).
  destruct (through_charge i tau own h q read J raw l x fees next z y es sigma owner storage
    (Running cmd K (State M c)) (Running call K (State M (S c))) []
    Get Hit Ask End Run Begin Seen I ltac:(intros;exact I) Enter (or_introl eq_refl))
    as (pre & pt & suffix & held & Cut & Prefix & Suffix & Here & Walk & At).
  set (k := polynomial_after (prepared_env a term ty n f key) (prepared_exit n)).
  destruct (G.polynomial_return ctx im pt suffix z tau own h q read J raw l x sigma owner held k K
    M (S c) pc f g pl ds rev v limits w sign Ow Fit Suffix End Get Hit Here At Context Input Size
    Limit Valid Width) as (events & rho & out & d & result & mid & tail & Part & Head & Tail & On &
    Steps & View & Later & Good).
  pose proof (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) as Quiet.
  destruct result as [value|err].
  - exists pre,pt,suffix,g,pl,held,events,rho,out,d,value,mid,tail.
    pose proof (unwind_suffix _ _ _ _ _ _ _ Quiet Part Head) as Never.
    refine (conj Cut (conj Prefix (conj Suffix (conj Walk (conj Here (conj At (conj Part (conj Head
      (conj Tail (conj On (conj Steps (conj View (conj Later (conj Good
        (conj Never _))))))))))))))).
    refine (next_after_polynomial ctx im tau own h q read J raw l x fees next mid tail z rho owner out
      a term ty n f key K M d v w sign value ds limits G r St Ow Fit Get Hit Ask End _ Builder Ty _).
    + exact (NativeCxxLogic.below_later _ d _ (running_below _ _ _ _ _ _ _ _ Seen) ltac:(lia)).
    + exact (polynomial_delivery i tau own h q read J raw l x fees next mid tail z rho owner out
      a term ty n f key K M d v w sign value Get Hit Ask End Tail On View Good Never).
  - exfalso. exact (Quiet events mid tail rho owner out K err (State M d) Part Head Tail On View Good).
Qed.

From CppL Require Import NativeUnrTableBuildTruthLiteral NativeUnrTableBuildConstrain
  NativeUnrTableBuildEither NativeUnrTableBuildBoundsReturn NativeUnrTableScaleText NativeUnrTableFinishText.
From CppL Require NativeUnrTableConstraintReturn.

Lemma insert_payment : forall E M n a q y g H cs rows z d ret K,
  let N := factor_memory n y M in let v := constraint_value rows z in
  a < n -> a < d -> lookup a M = Some (Cell g (around H cs)) ->
  local_payment E
    (ends (constrain_resume a q n ret) (Automatic n :: K) (State N d) (constraint_reply true v))
    [(S d,0,insert_constraint cs)].
Proof.
  intros * Early Before Old.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) as Get.
  pose proof (NativeCxxLogic.fetch_member _ _ F_system_ _ _ Get eq_refl) as System.
  pose proof (NativeCxxLogic.fetch_member _ _ F_constraints _ _ System eq_refl) as Vector.
  unfold N,factor_memory. cbn [ends constraint_reply]. right. do 4 eexists. split.
  - expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    eapply pass_peek.
    + cbn [born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell];lia).
      exact System.
    + reflexivity.
    + expose_source.
      do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
      eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
      assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
        (EMember (EId "system_" []) "constraints") = false) by (vm_compute;reflexivity).
      rewrite Mark. expose_source. apply resting.
  - do 4 eexists. exists (VVec (RClass C_LinearConstraint) cs). do 2 eexists.
    split;[reflexivity|]. split.
    + cbn [born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell];lia).
      exact Vector.
    + split;[reflexivity|]. split;[reflexivity|]. split.
      * lazymatch goal with |- ?lhs = ?rhs => let hd := eval hnf in lhs in change (hd = rhs) end;reflexivity.
      * reflexivity.
Qed.

Lemma scan_payment : forall E M n a k K tag H old cs,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let L := building d 1 N 0 [] 0 in
  let F := scale_stack d (impossible_result a n) (impossible_frames n k K) in
  a < n -> lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  NativeCxxLogic.below (S (S d)) L ->
  local_payment E (Running (finish_ret d (at_cell n) CNext) F (State L (S (S d))))
    [(S f,0,insert_constraint cs)].
Proof.
  intros * Early Get Low.
  assert (Read : fetch L (NativeUnrTableSubtractText.constant_field (at_cell n)) = Some (V_wide 0)).
  { unfold L,building,N,factor_memory.
    do 3 rewrite NativeCxxLogic.fetch_there by (unfold d;cbn;lia).
    assert (Obj : fetch (impossible_heap M n) (at_cell n) = Some (enc_expression [] 0))
      by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    exact (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Obj eq_refl). }
  pose proof (end_finish E N (S (S d)) d (at_cell n) 0 [] 0 1 (impossible_result a n)
    (impossible_frames n k K) Low Read ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia)) as Finish.
  assert (Saved : lookup a (impossible_heap M n) = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold impossible_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (insert_payment E (impossible_heap M n) (S n) a (at_cell n) 1 tag (with_disjunctions H old)
    cs [] 1 f (fun u => Leave (Return u)) (NativeUnrTableSubtractText.result_stack n k K)
    ltac:(lia) ltac:(unfold f,d;lia) Saved) as [Bad|(q & g & J & s & Text & Fee)];[discriminate|].
  right. exists q,g,J,s. split;[exact (passage_join E [] _ _ [] _ Finish Text)|exact Fee].
Qed.

From CppL Require Import NativeUnrTableBuildLinks.

Definition scan_paid i first x es z sigma owner a n ret J M cl env places tag H old cs :=
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let update_to := Cell (S tag) (around (with_disjunctions H old) (cs ++ [constraint_value [] 1])) in
  let N := update a update_to ((a,cl)::M) in let c := S (S (S f)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  serve (actual i) (S f) 0 (insert_constraint cs) = None /\
  exists events y tail out,
    let target := at_host i sigma owner out next (Automatic a::J) in
    es = events ++ tail /\ runs x events y /\ runs y tail z /\ at_client y target /\
    client_at i target (sigma,Running next (Automatic a::J) (State N c)) /\
    no_unwind_at i y tail z /\ host_walk first events target.

Lemma finish_scan : forall i tau own h q read J0 raw l x fees next y es z sigma owner saved
    a n k K L ret J M cl env places bound tag H old cs,
  let current := at_host i tau own h (Load q read) J0 in
  let N := factor_memory (S n) 1 (impossible_heap L n) in
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let B0 := building d 1 N 0 [] 0 in
  let F := scale_stack d (impossible_result a n) (impossible_frames n k K) in
  let cmd := finish_ret d (at_cell n) CNext in let first := at_host i sigma owner saved cmd F in
  let start := Running cmd F (State B0 (S (S d))) in
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  a < n -> lookup a L = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  Boundary.constraint_resume (actual i) a k K L ret (Automatic a::J) ((a,cl)::M) env places ->
  Boundary.remaining_facts a M bound env places ->
  runs y es z -> at_client y first -> client_at i first (sigma,start) -> no_unwind_at i y es z ->
  scan_paid i first y es z sigma owner a n ret J M cl env places tag H old cs.
Proof.
  intros i tau own h q read J0 raw l x fees next y es z sigma owner saved
    a n k K L ret J M cl env places bound tag H old cs current N d f B0 F cmd first start
    Get Hit Ask End Early Obj (_ & Back & Forward)
    (_ & pc & pl & ps & goal & facts & _ & _ & _ & Env & _) Run Begin Site Safe.
  pose proof (running_below _ _ _ _ _ _ _ _ Site) as Low.
  pose proof (NativeUnrTableConstraintReturn.finish_impossible (actual i) L n a k K tag H old cs
    Early Obj Low) as Text.
  pose proof (scan_payment (actual i) L n a k K tag H old cs Early Obj Low) as Cost.
  unfold constraint_heap,pushed_constraint in Text. fold d in Text. fold f in Text.
  destruct (serve (actual i) (S f) 0 (insert_constraint cs)) as [err|] eqn:Decision.
  - pose proof (passage_join _ _ _ _ _ _ Text (Back (S (S f)) err)) as Exit.
    rewrite app_nil_r in Exit.
    destruct (through_payment i tau own h q read J0 raw l x fees next z y es sigma owner saved
      start (Unwound err (Automatic a::J) (State ((a,cl)::M) (S (S f)))) _
      Get Hit Ask End Run Begin Site I ltac:(intros;exact I) Exit Cost)
      as (events & mid & tail & out & Cut & Prefix & Rest & Here & Walk & View).
    exfalso. exact (Safe events mid tail sigma owner out (Automatic a::J) err _ Cut Prefix Rest Here View
      (serve_kind _ _ _ _ _ Decision)).
  - set (cell := Cell (S tag) (around (with_disjunctions H old) (cs ++ [constraint_value [] 1]))).
    pose proof (passage_join _ _ _ _ _ _ Text (Forward (S (S f)) cell _ eq_refl)) as Exit.
    rewrite app_nil_r in Exit.
    set (cont := request_done a env places (fun u => Leave (ret u))).
    assert (Open : forall out, after_charge (at_host i sigma owner out cont (Automatic a::J))).
    { intros out. unfold cont,request_done. rewrite Env. destruct places as [|p [|p' rest']];exact I. }
    destruct (through_payment i tau own h q read J0 raw l x fees next z y es sigma owner saved
      start (Running cont (Automatic a::J) (State (update a cell ((a,cl)::M)) (S (S (S f))))) _
      Get Hit Ask End Run Begin Site I Open Exit Cost)
      as (events & mid & tail & out & Cut & Prefix & Rest & Here & Walk & View).
    split;[exact Decision|]. exists events,mid,tail,out.
    exact (conj Cut (conj Prefix (conj Rest (conj Here (conj View
      (conj (unwind_suffix _ _ _ _ _ _ _ Safe Cut Prefix) Walk)))))).
Qed.

Definition scan_result St bound i source first x post z owner :=
  exists front prior tail tau h n cont a k K L ret J M cl env places tag H old cs,
    let d := S (S (S n)) in let p := NativeUnrTableSubtractText.terms_member (at_cell n) in
    let N := building d 1 (factor_memory (S n) 1 (impossible_heap L n)) 0 [] 0 in
    let F := scale_stack d (impossible_result a n) (impossible_frames n k K) in
    let start := at_host i tau owner h (Invoke 133 [RLoc p] cont) F in
    let cmd := finish_ret d (at_cell n) CNext in
    post = front ++ tail /\ runs x front prior /\ runs prior tail z /\
    host_walk first front start /\ calling (snd prior) = Some start /\
    a < n /\ lookup a L = Some (Cell tag (around (with_disjunctions H old) cs)) /\
    Boundary.constraint_resume (actual i) a k K L ret (Automatic a::J) ((a,cl)::M) env places /\
    Boundary.remaining_facts a M bound env places /\
    G.system_owner i source owner a ret J M /\
    builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 /\
    fetch ((a,cl)::M) (cache_field a) = Some (map_value T_values []) /\
    (exists ds limits G, NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St) /\
    exists prefix y suffix out mark,
      let after := at_host i tau owner out cmd F in
      post = prefix ++ suffix /\ runs x prefix y /\ runs y suffix z /\ at_client y after /\
      snd y = (A.outside false mark after,0) /\
      client_at i after (tau,Running cmd F (State N (S (S d)))) /\
      scan_paid i after y suffix z tau owner a n ret J M cl env places tag H old cs.

Lemma open_on_return : forall i x post z sigma owner h j args k K a ret J M,
  let first := at_host i sigma owner h (Invoke j args k) K in
  G.system_owner i first owner a ret J M ->
  open_system i x post z owner k K (memory (src owner h)) (next (src owner h)) args ->
  forall prefix y rest client fresh, post = prefix ++ rest -> runs x prefix y ->
    open_builder i y rest z client owner ret (Automatic a::J) ((a,fresh)::M) a.
Proof.
  intros * (picks & saved & pc & rows & goal & pl & locals & call & F & handler &
    Source & Early & Reply & Catch & -> & ->) Open prefix y rest pt fresh Cut Start.
  unfold first,T.system_call in Source. injection Source as -> -> -> -> -> ->.
  do 3 eexists. split;[reflexivity|]. split;[reflexivity|].
  intros events mid tail rho out cell result d leave final Only Later Split Run Tail At _ Seen.
  refine (Open pc goal pl rows locals handler ret a cell result d rho out (prefix ++ events)
    mid tail eq_refl Reply Catch Only ltac:(lia) _
    (routed_join _ _ _ _ _ Start Run) Tail At Seen).
  now rewrite Cut,Split,app_assoc.
Qed.

From CppL Require NativeUnrTableBuildLimitRun NativeKernelLinearConstraints.

Definition open_in i source x post z owner :=
  forall a ret J M, G.system_owner i source owner a ret J M ->
  forall prefix y rest client fresh, post = prefix ++ rest -> runs x prefix y ->
    open_builder i y rest z client owner ret (Automatic a::J) ((a,fresh)::M) a.

Definition pending_scan St bound i source x post z owner :=
  exists prefix y tail sigma out a ret J M fresh env p rest d ds limits G mark,
    let K := Automatic a::J in let N := (a,fresh)::M in
    let cmd := request_done a env (p::rest) (fun u => Leave (ret u)) in
    let current := at_host i sigma owner out cmd K in
    post = prefix ++ tail /\ runs x prefix y /\ runs y tail z /\ at_client y current /\
    client_at i current (sigma,Running cmd K (State N d)) /\
    NativeKernelLinear.builder_at N a ds limits G fuel_bound
      (Linear.constrain St (Linear.enone 0) 1) /\
    Boundary.remaining_facts a M bound env (p::rest) /\
    G.system_owner i source owner a ret J M /\
    builder_links a N 1 0 0 0 2 0 3 0 /\
    fetch N (cache_field a) = Some (map_value T_values []) /\
    snd y = (A.outside false mark current,0) /\
    open_builder i y tail z current owner ret K N a /\ no_unwind_at i y tail z.

Lemma continue_scan : forall St bound i source first tau own h q read F raw l t fees resume x post z owner,
  let current := at_host i tau own h (Load q read) F in
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,t) ->
  read raw = Acquire fees resume -> at_client z current ->
  open_in i source x post z owner ->
  scan_result St bound i source first x post z owner -> pending_scan St bound i source x post z owner.
Proof.
  intros * Get Hit Ask End Active
    (front & prior & before & picks & held & n & cont & a & k & J0 & L & ret & J & M & cl & env &
      places & tag & H & old & cs & _ & _ & _ & _ & _ & Early & Obj & (Same & _) &
      Remaining & Caller & Links & Empty & (ds & limits & G & Base) & prefix & mid & suffix & saved & mark &
      Split & Start & Rest & _ & Ready & _ & Decision & events & y & tail & out & Cut & Path & Tail & Here &
      Site & Safe & Walk).
  set (d := S (S (S n))). set (f := S (S (S (S (S d))))).
  set (fresh := Cell (S tag) (around (with_disjunctions H old) (cs ++ [constraint_value [] 1]))).
  assert (Changed : update a fresh ((a,cl)::M) = (a,fresh)::M) by (cbn [update];now rewrite Nat.eqb_refl).
  assert (Model : NativeKernelLinear.builder_at ((a,fresh)::M) a ds limits G fuel_bound
    (Linear.constrain St (Linear.enone 0) 1)).
  { rewrite <- Changed. rewrite Same in Obj.
    refine (NativeUnrTableBuildLimitRun.limit_cons ds limits G _ a fuel_bound St
      (with_disjunctions H old) tag cs [] 0 (Linear.enone 0) 1 (S tag) _
      Base Obj NativeKernelLinearConstraints.equiv_none _ _).
    - constructor.
    - pose proof (Forall_inv (serve_held _ _ _ _ Decision)) as Valid.
      pose proof (existing_distance _ _ _ Valid) as Length.
      change (Z.of_nat (S (List.length cs)) <= 2^63-1)%Z in Length.
      split;[unfold fits_wide;lia|]. split;[unfold fits_size;lia|]. now split. }
  fold fresh in Site. rewrite Changed in Site.
  assert (Part : post = (prefix ++ events) ++ tail) by now rewrite Split,Cut,app_assoc.
  pose proof (routed_join _ _ _ _ _ Start Path) as Body.
  set (cmd := request_done a env places (fun u => Leave (ret u))).
  pose proof (Active a ret J M Caller (prefix ++ events) y tail
    (at_host i picks owner out cmd (Automatic a::J)) fresh Part Body) as Pending.
  destruct places as [|p rest].
  - exfalso. exact (no_final_value i tau own h q read F raw l t fees resume y tail z
      picks owner out a ret (Automatic a::J) ((a,fresh)::M) (S (S (S f))) ds limits G fuel_bound
      (Linear.constrain St (Linear.enone 0) 1) Get Hit Ask End Tail Here Site Model Pending).
  - exists (prefix ++ events),y,tail,picks,out,a,ret,J,M,fresh,env,p,rest,(S (S (S f))),ds,limits,G,mark.
    refine (conj Part (conj Body (conj Tail (conj Here (conj Site
      (conj Model (conj Remaining (conj Caller _)))))))).
    split.
    { rewrite <- Changed. rewrite Same in Obj.
      exact (compared_links a _ tag H old cs (S tag)
        old (cs ++ [constraint_value [] 1]) _ _ _ _ _ _ _ _ Obj Links). }
    destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Base Model eq_refl eq_refl eq_refl)
      as (_ & Cache & _).
    exact (conj (eq_trans Cache Empty) (conj
      (NativeUnrTableExpressionFrame.unarmed_gap _ _ _ Walk _ _ _ Ready Path) (conj Pending Safe))).
Qed.

Definition miss_at_query St i source x post z owner :=
  exists prefix entry suffix picks storage a term ty n f key tick K M v w sign ds limits G ret J N cl,
    let c := S (S tick) in let cmd := value_miss a term ty n f key in
    let here := at_host i picks owner storage cmd K in
    post = prefix ++ suffix /\ runs x prefix entry /\ runs entry suffix z /\
    at_client entry here /\ client_at i here (picks,Running cmd K (State M c)) /\
    a < S key /\ S key <= tick /\ NativeKernelLinearValues.key_fits (w,sign,v) /\
    fetch M (cache_field a) = Some (map_value T_values []) /\
    fetch M (at_cell key) = Some (enc_typed w sign v) /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    fetch M (at_cell f) = Some (norm_value v) /\ fetch M ty = Some (type_value w sign) /\
    root ty <> a /\ Boundary.value_frame a n K M /\
    Boundary.return_lookup (actual i) n K M (fun v => Leave (ret (CReturn v))) (Automatic a::J)
      ((a,cl)::N) Boundary.rejected_system /\
    G.system_owner i source owner a ret J N /\
    (exists bound, G.lookup_context i a ret J N cl K M (Boundary.remaining_facts a N bound)) /\
    miss_answer i entry suffix z picks owner storage a term ty n f key K M c v w sign.

Definition probe_result St bound i source first x post z owner :=
  scan_result St bound i source first x post z owner \/ miss_at_query St i source x post z owner.

Lemma probe_before_load : forall St bound source ctx im tau own h q read J raw l x fees next first entry post z owner,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  no_unwind_at i entry post z -> framed_probe_at i source first entry post z owner St bound ->
  probe_result St bound i source first entry post z owner.
Proof.
  intros * Ow Fit Get Hit Ask End Safe
    (front & prior & rho & held & cmd & K & M & d & t & fs & y & returned & back & gap & picks & saved &
      p & resume & F & mid & ev & rest & Part & Head & Body & Gap & Tail & Walk & Call & View & [Probe Frame] &
      Link & Found & Text & Save & Back & ToEnd & Passive & Query & T & g &
      slot & tag & u & steps & after & old & out & suffix & Slice & Sent & Left & Map & Addr &
      Stored & Was & Deliver & Same & Idle & Done & Seen & _).
  destruct Frame as [(a & key & find & w & sign & value & ret & L & N & cl & -> & -> &
    Caller & Valid & Key & Origin & term & ty & n & f & ds & limits & G & Cont & Model & Norm & Ty & Away & Return & Frame)|
    (a & tick & leave & frames & N & ret & L & H & cl & ds & limits & G & env & places & cont &
      -> & D & Stack & Cells & Early & Caller & Built & Base & Links & EmptyCache & Return & Remaining & Continue)].
  2: { left. subst d K M.
       set (p0 := NativeUnrTableSubtractText.terms_member (at_cell tick)).
       set (start := S (S (S tick))).
       set (N0 := building start 1 (factor_memory (S tick) 1 (impossible_heap N tick)) 0 [] 0).
       set (F0 := scale_stack start (impossible_result a tick) (impossible_frames tick leave frames)).
       assert (Empty : fetch N0 p0 = Some (map_value T_terms [])).
       { destruct (proj1 Probe) as [(a0 & k0 & k & Eq & Empty)|(a0 & k & Eq & Empty)];[discriminate Eq|].
         injection Eq as <- _. exact Empty. }
       destruct (empty_probe _ _ _ _ _ _ _ _ Link eq_refl eq_refl Empty)
         as (q0 & gtag & g0 & Addr0 & Stored0 & Map0).
       destruct (query_empty_back i _ rho owner held F0 p0 T_terms 133 cont N0 (S (S start))
         g0 q0 gtag t fs returned back (or_intror (or_introl eq_refl)) View Addr0 Stored0 Found Text Map0)
         as (out0 & -> & Seen0).
       destruct (Continue g0) as (done0 & Next & Finish).
       assert (Walk0 : host_walk (at_host i rho owner out0 (cont (RVal (VIter (stamped g0 p0) 0))) F0)
         [] (at_host i rho owner out0 (Invoke 134 [RLoc p0] done0) F0)).
       { unfold p0. rewrite Next. constructor. }
       pose proof (first_call_unique _ _ _ Walk0 eq_refl _ _ ToEnd eq_refl) as Equal.
       injection Equal as <- <- <- <- <-.
       pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen0) as Image.
       rewrite Image in Map,Seen.
       assert (Version : g0 = g).
       { destruct (map_current _ _ _ _ _ Map0) as (c & CellAt & _ & Age).
         destruct (map_current _ _ _ _ _ Map) as (c' & CellAt' & _ & Age').
         change (lookup (root p0) N0 = Some c) in CellAt.
         change (lookup (root p0) N0 = Some c') in CellAt'.
         rewrite CellAt in CellAt'. injection CellAt' as <-. congruence. }
       subst g. unfold p0 in Done,Seen. rewrite Finish in Done,Seen.
       destruct (ready_bounds _ _ _ _ _ _ _ Built) as (gen & model & disjs & cs & Obj).
       exists front,prior,(fs ++ gap ++ ev::rest),rho,held,tick,cont,a,leave,frames,N,ret,L,H,cl,env,places,
         gen,model,disjs,cs.
       refine (conj Part (conj Head (conj (routed_join _ _ _ _ _ Body (routed_join _ _ _ _ _ Gap Tail))
         (conj Walk (conj Call (conj Early (conj Obj (conj Return (conj Remaining _))))))))).
       split;[exact Caller|]. split;[exact Links|]. split;[exact EmptyCache|]. split;[now exists ds,limits,G|].
       set (pre := front ++ fs ++ gap ++ steps).
       assert (Split : post = pre ++ suffix) by
         (unfold pre;rewrite Part,Slice;now repeat rewrite <- app_assoc).
       assert (Run : runs entry pre after) by exact
         (routed_join _ _ _ _ _ Head (routed_join _ _ _ _ _ Body (routed_join _ _ _ _ _ Gap Sent))).
       exists pre,after,suffix,out,old.
       assert (Here : at_client after (at_host i rho owner out (finish_ret start (at_cell tick) CNext) F0))
         by (exists old;rewrite Done;reflexivity).
       refine (conj Split (conj Run (conj Left (conj Here (conj Done (conj Seen _)))))).
       exact (finish_scan i tau own h q read J raw l x fees next after suffix z rho owner out a tick
         leave frames N ret L H cl env places bound gen model disjs cs Get Hit Ask End Early Obj Return Remaining Left Here
         Seen (unwind_suffix _ _ _ _ _ _ _ Safe Split Run)). }
  right.
  assert (Empty : fetch M (cache_field a) = Some (map_value T_values [])).
  { destruct (proj1 Probe) as [(a0 & k0 & k & Eq & Empty)|(a0 & k & Eq & _)];[|discriminate Eq].
    unfold cache_find in Eq. injection Eq as <- _ _. exact Empty. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ View)) as Early.
  destruct (lookup_query i _ rho owner held K a key find M t fs returned back w sign value term ty n f
    View Link Found Text Empty Early Valid Key Cont)
    as (gap0 & picks0 & live & tick & next0 & g0 & Next & Free & EmptyAt & Time & StateAt & Exit).
  pose proof (first_call_unique _ _ _ Next eq_refl _ _ ToEnd eq_refl) as Equal.
  injection Equal as -> <- <- <- <-.
  assert (Version : g0 = g).
  { destruct (map_current _ _ _ _ _ EmptyAt) as (c & CellAt & _ & Age).
    destruct (map_current _ _ _ _ _ Map) as (c' & CellAt' & _ & Age').
    change (lookup (root (cache_field a)) (memory (src owner live)) = Some c') in CellAt'.
    rewrite CellAt in CellAt'. injection CellAt' as <-. congruence. }
  subst g0. rewrite StateAt in Seen.
  set (start := next0 (RVal (cached_value a g 0))).
  set (last := value_miss a term ty n f key).
  destruct (through_charge i tau own h q read J raw l x fees next z after suffix picks owner out
    (Running start (Automatic tick :: K) (cache_clock M tick a g 0))
    (Running last K (State M (S (S tick)))) []
    Get Hit Ask End Left ltac:(exists old;rewrite Done;reflexivity) Seen I ltac:(intros;exact I)
    Exit (or_introl eq_refl))
    as (hist & pt & rem & storage & Cut & Prefix & Suffix & Here & Path & At).
  set (before := front ++ fs ++ gap ++ steps ++ hist).
  assert (Split : post = before ++ rem) by (unfold before;rewrite Part,Slice,Cut;now repeat rewrite <- app_assoc).
  assert (Run : runs entry before pt).
  { exact (routed_join _ _ _ _ _ Head (routed_join _ _ _ _ _ Body
      (routed_join _ _ _ _ _ Gap (routed_join _ _ _ _ _ Sent Prefix)))). }
  exists before,pt,rem,picks,storage,a,term,ty,n,f,key,tick,K,M,value,w,sign,ds,limits,G,ret,L,N,cl.
  refine (conj Split (conj Run (conj Suffix (conj Here (conj At (conj Early (conj Time (conj Valid
    (conj Empty (conj Key (conj Model (conj Norm (conj Ty (conj Away (conj Frame (conj Return _)))))))))))))))).
  split;[exact Caller|]. split;[now exists bound|].
  exact (miss_before_load ctx im tau own h q read J raw l x fees next pt rem z picks owner storage
    a term ty n f key K M (S (S tick)) value w sign ds limits G (Nat.pred fuel_bound) St
    Ow Fit Get Hit Ask End Suffix Here At Model Norm (proj2 Valid) Ty (proj1 Valid)
    (unwind_suffix _ _ _ _ _ _ _ Safe Split Run)).
Qed.

(* Each successful empty constraint consumes a fact. Carry the same caller
   and the updated physical Builder to the next actual table query. *)
Lemma following_query : forall ctx im tau own h q read F raw l t fees resume init es z,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) F in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,t) ->
  read raw = Acquire fees resume -> at_client z current -> queries_completed i init es z ->
  forall St bound source x post owner pre,
    es = pre ++ post -> runs (initial i init) pre x ->
    pending_scan St bound i source x post z owner ->
    exists prefix y tail start smaller,
      post = prefix ++ tail /\ runs x prefix y /\ smaller < bound /\
      no_unwind_at i y tail z /\
      framed_probe_at i source start y tail z owner
        (Linear.constrain St (Linear.enone 0) 1) smaller.
Proof.
  intros * Ow Fit Get Hit Ask End Queries St bound source x post owner pre Split Start
    (prefix & y & tail & sigma & out & a & ret & J & M & fresh & env & p & rest & d & ds & limits &
      G & mark & Cut & Before & After & Here & View & Model & Remaining & Caller & Links & Empty &
      Point & Open & Safe).
  set (U := Linear.constrain St (Linear.enone 0) 1).
  set (N := (a,fresh)::M). set (K := Automatic a::J).
  set (leave := fun u => Leave (ret u)).
  set (cmd := request_done a env (p::rest) leave).
  set (first := at_host i sigma owner out cmd K).
  destruct Remaining as (Short & pc & pl & ps & goal & facts & Fs & P & j & Env & Goal &
    Earlier & Fits & Admit & Sizes & Valid & Length & Points).
  assert (Reach : forall events last, host_walk first events last ->
    exists mid suffix, tail = events ++ suffix /\ runs y events mid /\ runs mid suffix z /\ at_client mid last).
  { intros events last Walk.
    destruct (G.client_cut _ _ _ Walk _ _ _ After Here) as [Done|(pt & rem & _ & _ & At & To & _)].
    - exact Done.
    - assert (Same : pt = current) by (destruct At as [r A],End as [s B];congruence).
      subst pt. exfalso.
      refine (no_remaining_charge U ctx im tau own h q read F raw l t fees resume z
        Ow Fit Get Hit Ask End (p::rest) y tail sigma owner out a env ret K N d ds limits G
        After Here View Model _ Open Safe (no_probe_in_client _ _ _ _ To eq_refl Here)).
      split;[lia|]. exists pc,pl,ps,goal,facts,Fs,P,j. split;[exact Env|].
      split;[unfold N;rewrite NativeCxxLogic.fetch_there by lia;exact Goal|].
      refine (conj Earlier (conj Fits (conj Admit (conj Sizes (conj Valid (conj Length _)))))).
      intros m arg Q Index AtQ. destruct (Points _ _ _ Index AtQ) as [Prev Found].
      unfold N. rewrite NativeCxxLogic.fetch_there by lia. now split. }
  subst env. cbn [List.length] in Short.
  destruct (fact_tail a M fresh j p rest Fs Length Points) as (Later & Typed).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ View)) as Time.
  change (a < d) in Time.
  destruct (reporting_turn (actual i) pc pl ps goal facts a rest leave K N d fields Obj Typed)
    as (cb & Text & Reply & Reported).
  set (request := builder_request a goal rest cb).
  destruct (client_progress i (sigma,Running cmd K (State N d)) [] (turn (actual i))
    sigma owner out cmd K N d (fun _ => request) K (State N d) (NativeUnrTableLogic.Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) View Text)
    as (_ & steps & live & _ & _ & Turn & _ & At).
  pose proof (Boundary.facts_with_origin i owner ret J M a pc pl ps goal facts ds limits G U Fs P fresh
    (List.length rest) Ow Fit Goal Earlier Fits Admit Sizes Valid Model Links Empty
    rest (S j) sigma live cb d (Nat.le_refl _) ltac:(cbn [List.length] in Length;lia)
    Later Time Reply At cb (or_introl eq_refl)) as Next.
  destruct (Boundary.issued_prefix cb _ _ _ _ _ _ _ _ _ _ _ Turn Next)
    as [(events & picks & finish & L & tick & result & Exit & AtEnd & Late & Only & last & ->)|Op].
  - destruct (Reach _ _ Exit) as (mid & suffix & Slice & Sent & Left & AtMid).
    destruct Open as (J' & M' & cl & Frames & Cells & Refute).
    injection Frames as <-. injection Cells as <- <-. exfalso.
    exact (Refute events mid suffix picks finish last result tick ltac:(intros e ->;exact Only)
      Late Slice Sent Left AtMid Exit AtEnd).
  - pose proof Caller as (rho & h0 & _ & rows & _ & _ & locals & _ & _ & _ & _ & _ & _ & _ & _ & Cells).
    set (n := next (src owner h0)).
    destruct (G.operation_member _ _ _ _ _ _ _ _ (G.system_owner i source owner)
      (fun b V => Boundary.remaining_facts b V (List.length rest)) n
      cb Reported Op ltac:(rewrite Cells;now left) Caller)
      as (events & picks & finish & call & frames & L & tick & More & Table & Site & Probe & Live & Frame).
    destruct (Reach _ _ More) as (mid & suffix & Slice & Sent & Left & Arrived).
    exists prefix,y,tail,first,(List.length rest).
    refine (conj Cut (conj Before (conj _ (conj Safe _))));[lia|].
    refine (frame_of_probe_at _ _ _ _ _ _ _ _ _ _ _).
    + exists events,picks,finish,call,frames,L,tick.
      exact (conj More (conj Table (conj Site Frame))).
    + refine (Queries (pre ++ prefix) y tail first owner n false mark _
        (routed_join _ _ _ _ _ Start Before) Point _);[now rewrite Split,Cut,app_assoc|].
      exists events,mid,suffix,picks,finish,call,frames,L,tick.
      exact (conj Slice (conj Sent (conj Left (conj Arrived
        (conj More (conj Table (conj Site (conj Probe Live)))))))).
Qed.

Fixpoint scanned_builder (count : nat) : Linear.state :=
  match count with
  | O => Linear.empty
  | S n => Linear.constrain (scanned_builder n) (Linear.enone 0) 1
  end.

Definition reached_cache i source x post z owner :=
  exists count, miss_at_query (scanned_builder count) i source x post z owner.

Lemma cache_after_queries : forall ctx im tau own h q read F raw l t fees resume init es z,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) F in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,t) ->
  read raw = Acquire fees resume -> at_client z current -> queries_completed i init es z ->
  forall bound count source first owner pre x post,
    es = pre ++ post -> runs (initial i init) pre x ->
    no_unwind_at i x post z -> open_in i source x post z owner ->
    framed_probe_at i source first x post z owner (scanned_builder count) bound ->
    reached_cache i source x post z owner.
Proof.
  intros * Ow Fit Get Hit Ask End Queries bound. induction bound as [bound IH] using lt_wf_ind.
  intros count source first owner pre x post Split Start Safe Open Probe.
  destruct (probe_before_load _ _ source ctx im tau own h q read F raw l t fees resume first x post z owner
    Ow Fit Get Hit Ask End Safe Probe) as [Scan|Found];[|now exists count].
  pose proof (continue_scan _ _ _ _ _ tau own h q read F raw l t fees resume x post z owner
    Get Hit Ask End Open Scan) as Pending.
  destruct (following_query ctx im tau own h q read F raw l t fees resume init es z
    Ow Fit Get Hit Ask End Queries _ _ _ _ _ _ _ Split Start Pending)
    as (prefix & y & tail & next & smaller & Part & Head & Lt & Never & Frame).
  assert (Cut : es = (pre ++ prefix) ++ tail) by now rewrite Split,Part,app_assoc.
  assert (Active : open_in i source y tail z owner).
  { intros a ret J M Caller gap pt suffix client fresh Slice Run.
    exact (Open a ret J M Caller (prefix ++ gap) pt suffix client fresh
      ltac:(now rewrite Part,Slice,app_assoc) (routed_join _ _ _ _ _ Head Run)). }
  destruct (IH smaller Lt (S count) source next owner (pre ++ prefix) y tail Cut
    (routed_join _ _ _ _ _ Start Head) Never Active Frame)
    as (total & gap & entry & suffix & picks & storage & a & term & ty & n & f & key & tick &
      K & M & v & w & sign & ds & limits & G & ret & J & N & cl & Slice & Sent & Result).
  exists total,(prefix ++ gap),entry,suffix,picks,storage,a,term,ty,n,f,key,tick,K,M,v,w,sign,
    ds,limits,G,ret,J,N,cl.
  split;[now rewrite Part,Slice,app_assoc|].
  exact (conj (routed_join _ _ _ _ _ Head Sent) Result).
Qed.

Definition activity_with (keep : B.point -> point -> list event -> (nat -> bool) -> Prop -> Prop)
    i init es z :=
  exists prefix x post sigma held mem j args k K,
    let first := at_host i sigma held mem (Invoke j args k) K in
    es = prefix ++ post /\ runs (initial i init) prefix x /\ runs x post z /\ at_client x first /\
    classified_at_load i init es z prefix x post sigma held mem j args k K /\
    delivery i init es z prefix x post /\ keep first x post held (framed_probe i first x post z held).

Definition first_activity_with (cover : B.point -> Prop -> Prop) i init es z :=
  queries_completed i init es z /\ activity_with (fun first _ _ _ P => cover first P) i init es z.

Definition first_activity := first_activity_with (fun _ P => P).

Definition read_activity_with (cover : B.point -> Prop -> Prop) i init es z :=
  activity_with (fun first x post owner P => cover first P /\ reached_cache i first x post z owner) i init es z.

Definition read_activity := read_activity_with (fun _ P => P).

Lemma read_after_first_with : forall (cover : B.point -> Prop -> Prop) ctx im tau own h q read J raw l x fees next init es z,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  no_unwind_before i init es z -> (forall first P, cover first P -> P) ->
  first_activity_with cover i init es z -> read_activity_with cover i init es z.
Proof.
  intros * Ow Fit Get Hit Ask End Safe Reveal
    [Queries (prefix & y & post & sigma & held & mem & j & args & k & K & Cut & Before & After & On & Class & Paid & Probe)].
  exists prefix,y,post,sigma,held,mem,j,args,k,K.
  refine (conj Cut (conj Before (conj After (conj On (conj Class (conj Paid (conj Probe _))))))).
  destruct (Reveal _ _ Probe) as (bound & Frame).
  refine (cache_after_queries ctx im tau own h q read J raw l x fees next init es z
    Ow Fit Get Hit Ask End Queries bound 0 _ _ held prefix y post Cut Before
    (unwind_suffix _ _ _ _ _ _ _ Safe Cut Before) _ Frame).
  intros a ret F N Caller.
  exact (open_on_return i y post z sigma held mem j args k K a ret F N Caller (proj2 (proj1 Class))).
Qed.

Lemma read_after_first : forall ctx im tau own h q read J raw l x fees next init es z,
  let i := Check ctx im in let current := at_host i tau own h (Load q read) J in
  owed i -> fit (environment i) ->
  fetch (memory (src own h)) q = Some raw -> expression_load q raw = Some (l,x) ->
  read raw = Acquire fees next -> at_client z current ->
  no_unwind_before i init es z -> first_activity i init es z -> read_activity i init es z.
Proof.
  intros * Ow Fit Get Hit Ask End Safe.
  exact (read_after_first_with (fun _ P => P) ctx im tau own h q read J raw l x fees next init es z
    Ow Fit Get Hit Ask End Safe (fun _ _ proof => proof)).
Qed.

Lemma activity_before_with : forall (cover : B.point -> Prop -> Prop) ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume
    init es z prefix previous flag s post sigma held mem j args k K,
  let i := Check ctx im in
  let first := at_host i sigma held mem (Invoke j args k) K in
  let x := (previous,(A.outside flag s first,0)) in
  let current := at_host i tau0 own0 h0 (Load q0 f0) K0 in
  owed i -> fit (environment i) ->
  fetch (memory (src own0 h0)) q0 = Some v -> expression_load q0 v = Some (l,t) ->
  f0 v = Acquire fees resume -> at_client z current ->
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  classified_at_load i init es z prefix x post sigma held mem j args k K ->
  queries_completed i init es z -> operand_reached i x post z ->
  (forall P : Prop, P -> cover first P) -> first_activity_with cover i init es z.
Proof.
  intros * Ow Fit Get Hit Ask Charge Cut Before After Class Queries Selected Keep.
  split;[exact Queries|]. exists prefix,x,post,sigma,held,mem,j,args,k,K.
  assert (Begin : at_client x first) by (exists s;reflexivity).
  refine (conj Cut (conj Before (conj After (conj Begin (conj Class _))))).
  destruct (proj1 (proj1 Class)) as [[_ [(tau & owner & h & q & f & J & pi & fs & End & Full & _) _]]|
    (Delivery & Until & Frame & _)].
  - exfalso. pose proof (no_probe_in_client _ _ _ _ Full eq_refl Begin) as Free.
    exact (literal_before_charge ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume
      x post z Ow Fit Get Hit Ask Charge Free Selected).
  - split;[exact Delivery|]. apply Keep. refine (frame_of_probe _ _ _ _ _ _ Frame _).
    exact (Queries prefix x post first held (next (src held mem)) flag s Cut Before eq_refl Until).
Qed.

Lemma activity_before : forall ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume
    init es z prefix previous flag s post sigma held mem j args k K,
  let i := Check ctx im in
  let first := at_host i sigma held mem (Invoke j args k) K in
  let x := (previous,(A.outside flag s first,0)) in
  let current := at_host i tau0 own0 h0 (Load q0 f0) K0 in
  owed i -> fit (environment i) ->
  fetch (memory (src own0 h0)) q0 = Some v -> expression_load q0 v = Some (l,t) ->
  f0 v = Acquire fees resume -> at_client z current ->
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  classified_at_load i init es z prefix x post sigma held mem j args k K ->
  queries_completed i init es z -> operand_reached i x post z -> first_activity i init es z.
Proof.
  intros * Ow Fit Get Hit Ask Charge Cut Before After Class Queries Selected.
  exact (activity_before_with (fun _ P => P) ctx im tau0 own0 h0 q0 f0 K0 v l t fees resume
    init es z prefix previous flag s post sigma held mem j args k K Ow Fit Get Hit Ask Charge Cut Before
    After Class Queries Selected (fun _ proof => proof)).
Qed.

From CppL Require NativeUnrTableConstraintRange NativeUnrTableBuilderFrame
  NativeUnrTableClientCalls NativeUnrBufferReview.

(* An unwind may still visit a client helper or issue loads in that
   helper. It cannot enter a fresh arithmetic_system invocation. *)
Lemma cleanup_before_system : forall x, NativeUnrTableConstraintRange.storage_cleanup x ->
  match x with Running (Invoke j _ _) _ _ => j <> system_variant | _ => True end.
Proof.
  intros x Clean.
  destruct Clean as [|ex last K s Fail (j & p & [->| ->] & ->)|ex K x Fail Local|];
    try exact I;try discriminate.
  destruct x as [c J s| |[]];try exact I. destruct c;try exact I.
  pose proof (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Local) as Number.
  intros Eq. subst. vm_compute in Number. discriminate Number.
Qed.

(* The length bound puts the earlier response before this very entry,
   so the source interval ends at the new caller, even for a load. *)
Lemma ordinary_before_system : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall front post R arm site tau owner h args k K,
  let c := Invoke system_variant args k in let first := at_host i tau owner h c K in
  let x := (R,(A.outside arm site first,0)) in
  let now := (tau,Running c K (src owner h)) in
  es = front ++ post -> runs (initial i init) front x ->
  C.returned_translation i init es z (List.length post) ->
  C.ordinary_translation i init es z now (List.length post).
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Active
    (prefix & fs & mid & suffix & previous & flag & s & pi & picks & held & mem & inputs & cont & J &
     rho & out & d & result & Parts & Start & Body & Tail & Past & Seen & At & View & Later & Bound & Good).
  pose proof (routed_join _ _ _ _ _ Start Body) as Beg.
  assert (Eq : (prefix ++ fs) ++ suffix = front ++ post) by (rewrite <-app_assoc;congruence).
  assert (Short : List.length (prefix ++ fs) <= List.length front).
  { apply (f_equal (@List.length _)) in Eq. rewrite !length_app in *. lia. }
  destruct (S.between_prefixes _ _ _ Beg _ _ _ _ Active Short Eq) as (gap & Split & Between).
  assert (Len : List.length (prefix ++ fs) + List.length gap <= List.length es)
    by (rewrite Parts,Split,!length_app;lia).
  destruct (client_state _ _ _ _ Beg _ At) as (b & name & digits & Here).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (psi & source & Before & Observed & _).
  destruct (NativeUnrTableCacheOrigin.source_interval i init _ Ready Earlier
    mid gap x Between _ _ _ Beg Len Before Observed) as (theta & events & last & Reach & Path & End).
  assert (EndView : B.observes i first last) by exact (proj1 End).
  pose proof (NativeUnrTableReceivers.running_source i tau owner h c K last EndView) as Current. subst last.
  destruct result as [value|ex].
  - exists prefix,fs,mid,suffix,previous,flag,s,pi,picks,held,mem,inputs,cont,J,rho,out,d,
      (NativeUnrTableLogic.Normal value).
    refine (conj Parts (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj _
      (conj View (conj Later (conj Bound Good)))))))))).
    exists value,b,name,digits,theta,events,source.
    exact (conj eq_refl (conj Here (conj Observed (conj Reach Path)))).
  - rewrite Here in Observed. destruct digits as [|m].
    2: { destruct Observed as [_ (E & z' & held' & mem' & op & frames & bits & Eq' & _)]. discriminate Eq'. }
    destruct View as (Raw & Track & _).
    pose proof (NativeUnrTableBuilderFrame.single_view i
      (A.outside b name (response_point (actual i) rho held out cont J (NativeUnrTableLogic.Thrown ex) 0),0)
      source (rho,Unwound ex J (State (memory (src held mem)) d)) eq_refl eq_refl Observed
      (conj eq_refl (conj Ow (conj Fit (conj Raw Track))))) as Same. subst source.
    destruct Good as (pc & pl & goal & decls & limits & G & Fs & P' & _ & Failure).
    destruct Track as (g & Lead & _).
    pose proof (cleanup_before_system _ (NativeUnrTableConstraintRange.cleanup_course _ _ _ _ _ Path g Ow Lead
      (NativeUnrTableConstraintRange.UnwindStorage _ _ _ Failure))) as Quiet.
    exact (False_rect _ (Quiet eq_refl)).
Qed.

From CppL Require Import NativeUnrBufferJoin NativeUnrBufferHandlers NativeUnrBufferDefinitions
  NativeUnrBufferFuel NativeUnrBufferUnwind.
From CppL Require NativeUnrTableStack NativeUnrCheckUnwind.

(* A fresh refusal at an actual copy request unwinds the same stack.
   Both noexcept and a second exception during cleanup would terminate. *)
Definition can_unwind := NativeUnrCheckUnwind.can_unwind.

Lemma storage_frames : forall i K, Forall handler_or_cleanup K ->
  forall G sigma ex s, checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K s) -> Forall can_unwind K.
Proof.
  intros i K Pass G sigma ex s Check Ow Fail Run.
  exact (proj1 (NativeUnrCheckUnwind.storage_quiet i K Pass G sigma ex s Check Ow Fail Run
    (environment i))).
Qed.

Lemma row_refused : forall E n index ds T U, In (Row T U) ds ->
  exists ex, serve (replying E decline) n index ds = Some ex.
Proof.
  intros E n index ds. revert index.
  induction ds as [|d ds IH];intros index T U Here;[contradiction|].
  cbn [serve]. destruct (demand_of (replying E decline) n d) as [size limit| |request] eqn:Fee.
  - eexists;reflexivity.
  - destruct Here as [->|Later];[discriminate Fee|exact (IH _ _ _ Later)].
  - destruct (Z.ltb _ _); eexists;reflexivity.
Qed.

Lemma loaded_refusal : forall i G sigma q f K s v l x ds resume pi ex,
  checking i -> owed i -> led i G (sigma,Running (Load q f) K s) ->
  fetch (memory s) q = Some v -> expression_load q v = Some (l,x) -> f v = Acquire ds resume ->
  serve (replying (environment i) pi) (next s) 0 ds = Some ex ->
  Forall can_unwind K /\ restored i K (tick s).
Proof.
  intros * Check Ow Run Read Hit Ask Reject.
  assert (Step : stepping i (pi (next s)) (sigma,Running (Load q f) K s) =
      Some (Action Access,(sigma,Running (Acquire ds resume) K s))).
  { unfold stepping,pace. cbn [NativeUnrMachine.step NativeUnrMachine.perform fst snd].
    rewrite Read. destruct v;try discriminate Hit;rewrite Ask;reflexivity. }
  pose proof (LedNext i _ _ _ _ _ Run Step) as Loaded.
  assert (Fail : stepping i (pi (next s)) (sigma,Running (Acquire ds resume) K s) =
      Some (RequestAt (next s) 0 ds,(sigma,Unwound ex K (tick s)))).
  { unfold stepping,pace. cbn [NativeUnrMachine.step NativeUnrMachine.perform fst snd].
    rewrite (serve_now _ _ _ _ _) in Reject. rewrite Reject. reflexivity. }
  pose proof (LedNext i _ _ _ _ _ Loaded Fail) as Raised.
  pose proof (serve_kind _ _ _ _ _ Reject) as Storage.
  pose proof (exit_frames _ _ _ _ _ _ Ow Run) as Exit.
  split.
  - exact (storage_frames _ _ Exit _ _ _ _ Check Ow Storage Raised).
  - exact (unwind_restore _ _ Exit _ _ _ _ Check Ow Storage Raised).
Qed.

Lemma earlier_unwind : forall i init es R b site policy tau owner h q f K v l x ds resume,
  let p := at_host i tau owner h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  checking i -> fetch (memory (src owner h)) q = Some v ->
  expression_load q v = Some (l,x) -> f v = Acquire ds resume ->
  no_unwind_before i init es z.
Proof.
  intros * Ready Ow Fit Earlier Check Read Hit Ask.
  intros pre y suffix rho who out J ex s target Cut Beg Tail Present (Raw & Track & _) Fail.
  assert (Len : List.length pre + List.length suffix <= List.length es)
    by (rewrite Cut,length_app;lia).
  destruct (client_state _ _ _ _ Beg _ Present) as (arm & name & digits & Here).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (psi & source & Before & Observed & _).
  assert (Source : source = (rho,Unwound ex J s)).
  { rewrite Here in Observed. destruct digits as [|m].
    2: { destruct Observed as [_ (E & z' & held' & mem' & op & frames & bits & Eq & _)]. discriminate Eq. }
    exact (NativeUnrTableBuilderFrame.single_view i (A.outside arm name target,0) source
      (rho,Unwound ex J s) eq_refl eq_refl Observed
      (conj eq_refl (conj Ow (conj Fit (conj Raw Track))))). }
  subst source.
  destruct (NativeUnrTableCacheOrigin.source_interval i init _ Ready Earlier
    y suffix z Tail _ _ _ Beg Len Before Observed) as (theta & events & last & Reach & Path & End).
  assert (View : B.observes i p last) by exact (proj1 End).
  pose proof (NativeUnrTableReceivers.running_source i tau owner h _ K last View) as Last. subst last.
  destruct Track as (g & Lead & _).
  refine (NativeUnrCheckUnwind.no_later_acquire i g rho ex J s theta
    (events ++ [Action Access]) tau ds resume K (src owner h) Check Ow Fail Lead _).
  eapply course_app;[exact Path|]. eapply Go;[|constructor].
  unfold on,stepping,pace. cbn [NativeUnrMachine.step NativeUnrMachine.perform fst snd].
  rewrite Read. destruct v;try discriminate Hit;rewrite Ask;reflexivity.
Qed.

Definition charge_exits i init es z :=
  no_unwind_before i init es z /\
  exists tau owner h q f K v l x ds resume,
    let p := at_host i tau owner h (Load q f) K in let s := src owner h in
    at_client z p /\ fetch (memory s) q = Some v /\ expression_load q v = Some (l,x) /\
    f v = Acquire ds resume /\
    ((forall T U, ~ In (Row T U) ds) \/
      (Forall can_unwind K /\ restored i K (tick s))).

Lemma request_exits : forall i init es R b site policy tau owner h q f K,
  let p := at_host i tau owner h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  checking i -> ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  runs (initial i init) es z -> requests_rows i init (List.length es) (fst R) (Load q f) (src owner h) ->
  charge_exits i init es z.
Proof.
  intros * Check Ready Ow Fit Earlier Run
    (v & l & x & ds & resume & more & r & w & op & a & sigma & held & mem & J &
      Read & Hit & Ask & _).
  split;[exact (earlier_unwind i init es R b site policy tau owner h q f K v l x ds resume
    Ready Ow Fit Earlier Check Read Hit Ask)|].
  exists tau,owner,h,q,f,K,v,l,x,ds,resume.
  split;[now exists site|]. refine (conj Read (conj Hit (conj Ask _))).
  destruct (serve (replying (environment i) decline) (next (src owner h)) 0 ds) as [ex|] eqn:Reject.
  2: { left. intros T U Here.
       destruct (row_refused (environment i) (next (src owner h)) 0 ds T U Here) as (e & Failed).
       congruence. }
  right.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (Nat.le_refl _) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (psi & source & Before & Observed & _).
  assert (View : B.observes i p source) by exact (proj1 Observed).
  pose proof (NativeUnrTableReceivers.running_source i tau owner h _ K source View) as Last.
  subst source. destruct View as (_ & _ & _ & _ & G & Lead & _).
  destruct (loaded_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Lead Read Hit Ask Reject)
    as [Clear Restore].
  exact (conj Clear Restore).
Qed.
