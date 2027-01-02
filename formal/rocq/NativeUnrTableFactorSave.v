From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableBuildPoly NativeUnrTableBuilderFrame NativeUnrTableValuesReceipt NativeUnrTableValuesDispatch
  NativeUnrTableCacheRegions NativeUnrTableLimitReturn NativeUnrTableSubtractResult NativeUnrTableAllocation
  NativeUnrTableCache NativeUnrTablePathRecurse NativeUnrTableBuildRead NativeUnrTableRegistrationConstrain.
From CppL Require NativeUnrTableRecorded NativeUnrTableCallbacks NativeUnrTableValuesClient
  NativeKernelLinearMembers NativeUnrBufferAgreement.
Import BodySteps.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.
From CppL Require Import NativeUnrTableCompared NativeUnrTableValuesPhysical NativeUnrTablePathFind
  NativeUnrTableRegistrationNext NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTableCallbacks.
From CppL Require NativeUnrTableCombination NativeUnrTableCacheTag NativeUnrTablePathCoverage NativeKernelLinearValues.

From CppL Require Import NativeUnrTableLastCache NativeUnrTableSecured NativeUnrTableCacheTag
  NativeUnrTableBuildReturn NativeUnrTableBuildMonomials NativeUnrTableLiteralReturn.
From CppL Require NativeUnrTableVariableState NativeKernelLinear NativeKernelLinearConstraints.
Local Abbreviation host_walk := (walk B.point event non_table_step).
From CppL Require Import NativeUnrTableVariableState NativeUnrTableFactorReturn.
From CppL Require NativeUnrTablePathValue NativeKernelLinearMembers NativeUnrTableVariableLayout
  NativeUnrTableFreshTerms NativeUnrTablePathMove NativeKernelLinearSteps Normalize Linear.
From CppL Require NativeUnrTableScaleReturn NativeUnrTableRegionUpdate NativeUnrTableCopyReceipt NativeUnrTableDonors.

Lemma counted_frame : forall p events q, host_walk p events q ->
  forall x site n y, snd x = (A.outside false site p,n) -> runs x events y ->
  exists m, snd y = (A.outside false site q,m) /\
     (Forall cleanup_event events -> fst (fst y) = fst (fst x)).
Proof.
  intros * Walk. induction Walk as [p|p e w fs q One More IH];intros x site n y At Path.
  - inversion Path;subst. exists n. now split.
  - destruct x as [data state]. cbn [snd] in At. subst state.
    inversion Path as [|? j [t v] ? ? Step Rest];subst.
    destruct (non_table_step_exact _ _ _ One) as [Off Move].
    assert (No : calling (A.outside false site p,n) = None).
    { destruct n;cbn [calling A.outside];now rewrite Off || reflexivity. }
    destruct (picked _ _ _ _ _ Step) as (a & Selected & Next).
    unfold select in Selected. rewrite No in Selected. injection Selected as <-.
    unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step in Next. cbn [A.active A.outside] in Next.
    rewrite Off,Move in Next.
    injection Next as <-.
    destruct (IH (t,(A.outside false site w,_)) site _ y eq_refl Rest) as (m & Last & Kept).
    exists m. split;[exact Last|]. intros All. inversion All as [|? ? Safe Tail];subst.
    rewrite (Kept Tail). cbn [fst].
    destruct (step_edit _ _ _ _ _ Step) as [(E & st & l & v & ds & Copy)|
      [(l & out & raw & _ & _ & -> & _)|[Eq|[(b & out & raw & _ & Eq)|(s & (z & _ & Bad) & Eq)]]]].
    + rewrite (proj1 (NativeUnrTableCopyReceipt.acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step)) in Safe. contradiction.
    + contradiction.
    + exact Eq.
    + rewrite Eq. unfold client_event. destruct (snd (snd raw));try reflexivity;
        destruct e;try reflexivity;try contradiction;destruct b0;try reflexivity;contradiction.
    + contradiction.
Qed.

Lemma counted_gap : forall p events q, host_walk p events q ->
  forall x site n y, snd x = (A.outside false site p,n) -> runs x events y ->
  exists m, snd y = (A.outside false site q,m).
Proof.
  intros * Walk * At Path. destruct (counted_frame _ _ _ Walk _ _ _ _ At Path) as (m & Last & _).
  now exists m.
Qed.

Lemma values_at_write : forall R M c D a key idx k w sign v,
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  linked R M c D (save_call a key idx k) ->
  exists slot tag t rs g x te seq q tg,
    addresses R (values_field a) = Some slot /\
    addresses R (NativeCxxValue.member (at_cell idx) F_terms) = Some q /\
    table_in D q tg te /\ table_in D slot tag t /\ values_kept D t rs /\
    map_at T_values rs g (State M c) (values_field a) /\
    fetch M (at_cell idx) = Some (enc_expression seq x) /\ holds_terms D te seq.
Proof.
  intros * Get Link. remember (save_call a key idx k) as cmd eqn:Eq in Link.
  destruct Link as
    [ | | | |T slot tag t keys g l r j id args raw z k' Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | |a' ds L G budget st rs slot tag t w' sign' v' u m' g x te seq limit k' q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    | | | ];try discriminate Eq.
  - unfold save_call,inserting in Eq. injection Eq as -> -> -> -> ->. rewrite Get in Got. discriminate.
  - unfold save_call,values_field in Eq. injection Eq as -> -> -> ->.
    exists slot,tag,t,rs,g,x,te,seq,q,tg.
    exact (conj Addr (conj Terms (conj Physical (conj Table (conj Kept (conj Map (conj Expr Held))))))).
Qed.

Definition cache_put a (id : positive) args :=
  id = 137%positive /\ exists rest, args = RLoc (values_field a) :: rest.

Lemma after_reads : forall i init pre mid post allow,
  through_calls i init pre mid allow -> only_reads i init mid post ->
  through_calls i init pre post allow.
Proof.
  intros * Flow Read. refine (through_join _ _ _ _ _ _ Flow _).
  intros P Safe _. exact (Read P Safe (fun _ _ _ bad => False_rect _ bad)).
Qed.

(* The receipt of the actual cache insertion survives calls on other
   fields. A later lookup needs only the logical field in its current
   memory and the interval since this receipt. *)
Definition recorded_cache i init es z a N (pre : list event) :=
  forall s, builder_lifetime i init es z s a ->
    field_since i init a F_values_ (List.length pre) (List.length es) ->
    fetch (memory s) (values_field a) = fetch N (values_field a) ->
    cache_history i init (List.length es) (fst (fst z)) s a.

Lemma cache_through_terms : forall i init es z a N pre later,
  recorded_cache i init es z a N pre -> terms_only i init pre later ->
  recorded_cache i init es z a N later.
Proof.
  intros * Cache Trace s Life Keep Read. apply (Cache s Life);[|exact Read].
  refine (field_since_join _ _ _ _ _ _ _ _ Keep).
  refine (other_fields_selected _ _ _ _ Trace _ a F_values_ ltac:(discriminate) _).
  intros prefix x tau own h K id args k Beg Short From. lia.
Qed.

Lemma cache_in_memory : forall i init es z a M N pre,
  recorded_cache i init es z a M pre ->
  fetch N (values_field a) = fetch M (values_field a) ->
  recorded_cache i init es z a N pre.
Proof.
  intros * Cache Same s Life Keep Read. exact (Cache s Life Keep (eq_trans Read Same)).
Qed.

Definition recorded_after i init (pre : list event) (y : NativeUnrTableRouting.point)
    (claim : list event -> NativeUnrTableRouting.point -> Prop) :=
  forall es z post, es = pre ++ post -> runs y post z ->
    earlier i init (List.length es) -> receivers_before i init (List.length es) -> claim es z.

Definition cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c :=
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let M := save_heap (S d) tag ys x L in let p := values_field a in
  exists slot generation t original g w s v fs y tail start site full saved N clock answer rs tree gen rho ticks last rest,
    let r := Normal answer in
    let result := saved_return ys x r in
    let dest := response_point (actual i) rho own (at_clock saved clock) k K r 0 in
    fetch M (at_cell key) = Some (enc_typed w s v) /\
    addresses (fst (fst entry)) p = Some slot /\ table_in (memory (space (fst (fst entry)))) slot generation t /\
    values_kept (memory (space (fst (fst entry)))) t original /\
    map_at T_values original g (State M c) p /\
    es = (pre ++ fs) ++ tail /\ runs entry fs y /\ runs y tail z /\
    locate (fst (fst entry)) (at_host i tau own h (save_call a key (S d) k) K) = Some start /\
    body (AtSite start (at_host i tau own h (save_call a key (S d) k) K)) fs (AtClient site
        (response_point (actual i) rho own (at_clock saved (next (client full))) k K r (clock - next (client full)))) /\
    ticks = List.repeat Tick (clock - next (client full)) /\
    tail = ticks ++ rest /\ runs y ticks last /\ runs last rest z /\
    snd last = (A.outside false site dest,0) /\
    client_at i dest (rho,ends k K (State (save_heap (S d) tag ys x N) clock) r) /\
    NativeUnrTableValuesClient.value_position t (enc_typed w s v) r /\
    values_saved own h saved original t L p g (enc_typed w s v,enc_expression ys x) rs tree N gen clock full r /\
    table_in (memory (space (fst (fst y)))) slot generation tree /\
    values_kept (memory (space (fst (fst y)))) tree rs /\
    map_at T_values rs gen (State (save_heap (S d) tag ys x N) clock) p /\
    runs (initial i init) pre entry /\ stored_terms (fst (fst last)) (S d) ys /\
    (recorded_cache i init es z a N ((pre ++ fs) ++ ticks) /\
     recorded_after i init ((pre ++ fs) ++ ticks) last
       (fun full dest => recorded_cache i init full dest a N ((pre ++ fs) ++ ticks))) /\
    through_calls i init pre ((pre ++ fs) ++ ticks) (cache_put a) /\
    exists later, through_calls i init pre later (cache_put a) /\
    result_at later i init es z rho own (NativeUnrTableCombination.sum_resumed ret result)
      (Automatic d :: F) (State N clock) (NativeUnrTableCombination.sum_reply result).

Lemma cache_result_later : forall i init es z,
  earlier i init (List.length es) -> receivers_before i init (List.length es) ->
  forall prefix y post a pre entry tau own h F d term ty n f key L tag ys x c,
  es = prefix ++ post -> runs y post z ->
  cache_result i init prefix y a pre entry tau own h F d term ty n f key L tag ys x c ->
  cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c.
Proof.
  intros * Earlier Prior. intros * Cut Tail
    (slot & generation & t & original & g & w & sign & v & fs & mid & rest & start & site & full &
     saved & N & clock & answer & rs & tree & gen & rho & ticks & last & tail &
     Fetched & Addr & Stored & Kept & Map & Parts & Head & Run & Found & Text & Price & Split &
     Gap & Rest & Last & At & Position & Update & Table & Values & Map1 & Beg & Terms &
     [_ Remember] & Skip & later & Write & last0 & suffix & ret & live & Eq & Start & Path & Seen & Back).
  exists slot,generation,t,original,g,w,sign,v,fs,mid,(rest ++ post),start,site,full,
    saved,N,clock,answer,rs,tree,gen,rho,ticks,last,(tail ++ post).
  do 5 (split;[assumption|]). split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact Head|]. split;[exact (routed_join _ _ _ _ _ Run Tail)|].
  do 3 (split;[assumption|]). split;[now rewrite Split,app_assoc|].
  split;[exact Gap|]. split;[exact (routed_join _ _ _ _ _ Rest Tail)|].
  do 9 (split;[assumption|]). split.
  { split;[|exact Remember]. exact (Remember es z (tail ++ post)
      ltac:(now rewrite Cut,Parts,Split,!app_assoc) (routed_join _ _ _ _ _ Rest Tail) Earlier Prior). }
  split;[exact Skip|]. exists later. split;[exact Write|]. exists last0,(suffix ++ post),ret,live.
  split;[now rewrite Cut,Eq,app_assoc|].
  exact (conj Start (conj (routed_join _ _ _ _ _ Path Tail) (conj Seen Back))).
Qed.

From CppL Require NativeCxxOrderBridge NativeUnrTablePathSingleton.

(* Both the timing ticks of the member and the move of its result are
   uncharged. Stop at a client only after these complete local steps. *)
Definition after_payment (p : B.point) :=
  match snd (snd p) with
  | NativeUnrBufferHost.PRunning (Acquire _ _) _ _ _ | NativeUnrBufferHost.PStopped _ => False
  | _ => True
  end.

Definition complete_walk (eligible : B.point -> Prop) z :=
  forall p events q x es, host_walk p events q -> requests events = [] -> eligible q ->
    runs x es z -> at_client x p ->
    exists mid rest, es = events ++ rest /\ runs x events mid /\ runs mid rest z /\ at_client mid q.

Definition quiet_to := complete_walk after_payment.

Lemma complete_to_call : forall eligible z dest, calling (snd (z : NativeUnrTableRouting.point)) = Some dest -> complete_walk eligible z.
Proof.
  intros eligible z dest End p events q x es Walk _ _ Run Here.
  exact (to_next_call _ _ _ Walk _ _ _ _ Run Here End).
Qed.

Lemma quiet_until_call : forall z dest, calling (snd (z : NativeUnrTableRouting.point)) = Some dest -> quiet_to z.
Proof. exact (complete_to_call after_payment). Qed.

Lemma advance_local_response : forall eligible pre i init es z tau own k K M d prior ret J u result,
  complete_walk eligible z ->
  result_at pre i init es z tau own k K (State M d) prior ->
  passage (actual i) [] (ends k K (State M d) prior) (ends ret J u result) ->
  (forall saved, eligible (response_point (actual i) tau own saved ret J result 0)) ->
  exists prefix, only_reads i init pre prefix /\ result_at prefix i init es z tau own ret J u result.
Proof.
  intros * Quiet (x & post & out & h & Cut & Beg & Tail & Here & At) Text Last.
  set (first := response_point (actual i) tau own h k K prior 0).
  destruct (Text (turn (actual i))) as (path & Trace & Free).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Trace
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ path _ Trace
    ltac:(destruct result;exact I) ltac:(destruct prior;exact At)) as (saved & Walk & _ & Seen).
  set (final := response_point (actual i) tau own saved ret J result 0).
  assert (Steps : host_walk first path final) by (destruct prior,result;exact Walk).
  assert (Begin : at_client x first) by (exists out;now rewrite Here).
  destruct (Quiet _ _ _ _ _ Steps Free (Last saved) Tail Begin) as (y & rest & Part & Head & Rem & _).
  exists (pre ++ path). split;[exact (through_client _ _ _ _ _ _ _ _ Beg Begin Steps)|].
  exists y,rest,out,saved. split;[now rewrite Cut,Part,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Head)|]. split;[exact Rem|].
  split;[exact (unarmed_gap _ _ _ Steps _ _ _ Here Head)|destruct result;exact Seen].
Qed.

Lemma advance_quiet_response : forall pre i init es z tau own k K M d prior ret J u result,
  quiet_to z ->
  result_at pre i init es z tau own k K (State M d) prior ->
  passage (actual i) [] (ends k K (State M d) prior) (ends ret J u result) ->
  (forall saved, after_payment (response_point (actual i) tau own saved ret J result 0)) ->
  exists prefix, only_reads i init pre prefix /\ result_at prefix i init es z tau own ret J u result.
Proof. exact (advance_local_response after_payment). Qed.

Lemma cache_before_client : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre entry e rest tau own h F d term ty n f key L tag ys x c ds limits G budget st w sign v,
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let M := save_heap (S d) tag ys x L in let p := values_field a in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  at_client z dest -> quiet_to z ->
  (forall rho held cb frames state err, NativeCxxLogic.only_allocation err ->
     ~ past_result i init es z rho held cb frames state (Thrown err)) ->
  es = pre ++ e :: rest ->
  runs (initial i init) pre entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> client_at i first (tau,Running cmd K (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G budget st ->
  cache_space st -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * p cmd first End Quiet NoThrow Cut Beg Rem Call At Builder (extra & Room & Cost) Valid Key.
  destruct (member_until_client _ _ _ _ _ _ Rem Call End) as
    (start & fs & y & post & site & back & num & Found & Parts & Head & Tail & Text & Back & Save & _).
  assert (Free : NativeUnrTableLoan.delivered false (AtClient site back) = false)
    by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
  change (snd y = (A.outside (NativeUnrTableLoan.delivered false (AtClient site back)) site back,num)) in Back.
  rewrite Free in Back.
  destruct entry as [state pt].
  assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (prior_link (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    pre state pt tau own h K 137 [RLoc p;RLoc (at_cell key);RLoc (at_cell (S d))] k Lt Beg Call)
    as (pi & Past & Base & Owned & Link).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in Link.
  set (R := fst state) in *.
  destruct (values_at_write R M c _ a key (S d) k w sign v Key Link)
    as (slot & gen & t & original & g & x' & te & seq & q & tg & Addr & Terms & Physical & Table & Kept & Map & Expr & Held).
  assert (Init : fetch M (at_cell (S d)) = Some (enc_expression ys x))
    by exact (NativeCxxLogic.fetch_here (S d) tag (enc_expression ys x) [] L).
  assert (Ex : enc_expression ys x = enc_expression seq x').
  { exact (f_equal (fun o => match o with Some v => v | None => VUnit end)
      (eq_trans (eq_sym Init) Expr)). }
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Small. fold R in Small.
  change (table_in (memory (space R)) slot gen t) in Table.
  change (values_kept (memory (space R)) t original) in Kept.
  change (table_in (memory (space R)) q tg te) in Physical.
  change (holds_terms (memory (space R)) te seq) in Held.
  destruct (space R) as [D m] eqn:Heap.
  pose proof (value_site i R tau own h k K M c D m a original slot key (S d) g x' te seq q tg
    Heap Addr Terms Physical Map Expr At) as Located.
  change (locate R first = Some start) in Found.
  assert (Located1 := Found).
  unfold first,cmd,save_call in Found. rewrite Located in Found. injection Found as <-.
  destruct (values_insert_segment_ranked i a ds limits G budget st original M c D m (calls R) (claims R)
    slot gen t w sign v key (S d) g x' te seq tau own h k K (turn (actual i)) extra
    Builder Room Cost Table Kept Map Small Valid Key Expr Held At)
    as (full & physical & policy & prior & events & rho & saved & Q & clock & r & rs & tree & gen' &
      Position & _ & _ & Move & Ticks & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      Next & After & Values & Map' & Update).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in Base.
  destruct (value_region i R tau own h k K M c D m a ds limits G budget st original
    slot gen t w sign v key (S d) g x' te seq extra q tg _ fs site back
    Owned Heap Addr Terms Physical Builder Room Cost Table Kept
    Small Map Valid Key Expr Held Base Located1 Text) as (Spared & Slot).
  assert (Preserved : stored_terms (fst (fst y)) (S d) ys).
  { rewrite Save. exists q,tg,te. split;[exact Terms|]. split.
    - refine (NativeUnrTableRegionUpdate.saved_table _ _ _ _ _ _ _ Spared Terms _ _).
      + rewrite Slot. intros Eq. rewrite Eq in Terms.
        pose proof (NativeUnrTableDonors.place_paths _ _ (NativeUnrTableRegionUpdate.slot_unique _ _ _ _ (directory_owned _ Owned) Addr Terms)) as Bad.
        discriminate Bad.
      + change (table_in (memory (space R)) q tg te). rewrite Heap. exact Physical.
    - pose proof (proj1 (proj2 (proj2 (proj2 Held)))) as Rows.
      unfold enc_expression in Ex. injection Ex as Same _. exact (eq_trans Rows (eq_sym Same)). }
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Move eq_refl) as [_ Same].
  injection Same as -> ->.
  destruct (returned_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map Update)
    as (N & -> & Store).
  rewrite <- Ex in Store.
  set (ticks := List.repeat Tick (clock - next (client full))) in *.
  assert (FreeTicks : forall num0, requests (List.repeat Tick num0) = []).
  { induction num0 as [|amount0 IH];[reflexivity|exact IH]. }
  assert (Paid : after_payment (response_point (actual i) rho own (at_clock saved clock) k K r 0)).
  { destruct r as [answer|err];[|exact I].
    destruct (saved_move_call a ty term (at_cell (S n)) (at_cell f) key (at_cell d)
      (S d) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      ret ys x answer) as (cb & Step & _).
    change (k answer = Invoke 129 [RMove (at_cell (S d))] cb) in Step.
    change (after_payment (at_host i rho own (at_clock saved clock) (k answer) K)).
    rewrite Step. exact I. }
  destruct (Quiet _ _ _ y post Ticks (FreeTicks _) Paid Tail ltac:(eexists;rewrite Back;reflexivity))
    as (last & rest1 & Split & Go & Rest & _).
  destruct (counted_frame _ _ _ Ticks _ _ _ _ Back Go) as (count & Last & Frame).
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  pose proof (routed_join _ _ _ _ _ Before Go) as Reached.
  assert (Whole : es = ((pre ++ fs) ++ ticks) ++ rest1) by (now rewrite Cut,Parts,Split,!app_assoc).
  assert (Len : List.length ((pre ++ fs) ++ ticks) <= List.length es) by (rewrite Whole,!length_app;lia).
  pose proof (immediate_reply _ _ _ Ready Ow Fit Earlier false _ _ _ _ _ _ _ _ _ _ Len Reached Last
    (literal_immediate a term ty n f key d)) as Zero. subst count.
  assert (Accepted : exists answer, r = Normal answer).
  { destruct r as [answer|err];[now exists answer|].
    exfalso. refine (NoThrow rho own k K
      (State (save_heap (S d) tag ys x N) clock) err Position _).
    eexists ((pre ++ fs) ++ ticks),last,rest1,_,(at_clock saved clock).
    exact (conj Whole (conj Reached (conj Rest (conj Last Next)))). }
  destruct Accepted as [answer ->].
  eexists slot,gen,t,original,g,w,sign,v,fs,y,post,_,_,full,saved,N,clock,answer,rs,tree,gen',rho,ticks,last,rest1.
  split;[exact Key|]. split;[exact Addr|].
  split;[change (table_in (memory (space R)) slot gen t);rewrite Heap;exact Table|].
  split;[change (values_kept (memory (space R)) t original);rewrite Heap;exact Kept|].
  split;[exact Map|]. split;[now rewrite Cut,Parts,app_assoc|]. split;[exact Head|]. split;[exact Tail|].
  split;[exact Located1|]. split;[exact Text|]. split;[reflexivity|]. split;[exact Split|].
  split;[exact Go|]. split;[exact Rest|]. split;[exact Last|]. split;[exact Next|]. split;[exact Position|].
  split;[exact Store|]. split;[rewrite Save;exact After|]. split;[rewrite Save;exact Values|]. split;[exact Map'|].
  split;[exact Beg|]. split.
  { rewrite Frame;[exact Preserved|]. apply Forall_forall. intros j InJ.
    apply repeat_spec in InJ. subst j. exact I. }
  set (result := saved_return ys x (Normal answer)).
  split.
  { assert (Later : recorded_after i init ((pre ++ fs) ++ ticks) last
          (fun full dest => recorded_cache i init full dest a N ((pre ++ fs) ++ ticks))).
    2: { split;[exact (Later es z rest1 Whole Rest Earlier Prior)|exact Later]. }
    intros full0 target suffix All More PastRows Prev.
    assert (ToEnd : runs y (ticks ++ suffix) target) by exact (routed_join _ _ _ _ _ Go More).
    assert (Parts0 : full0 = (pre ++ fs) ++ (ticks ++ suffix)) by now rewrite All,app_assoc.
    assert (Short : List.length pre < List.length full0).
    { rewrite Parts0,!length_app. destruct fs;[inversion Text|cbn [List.length];lia]. }
    refine (cache_through_terms i init full0 target a N (pre ++ fs) _
      _ (reads_terms_only _ _ _ _ (through_client _ _ _ y _ ticks _ _ Before
         ltac:(rewrite Back;eexists;reflexivity) Ticks))).
    intros state0 Life Keep Read.
    assert (Low : a < NativeUnrTableRouting.clock (state,pt)).
    { rewrite (active_member_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ Beg Lt Call At).
      destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as (cell & Get).
      exact (running_below _ _ _ _ _ _ _ _ At _ _ Get). }
    right. eexists pre,state,pt,tau,own,h,K,key,(S d),k,_,fs,_,_,(pre ++ fs),y,(ticks ++ suffix),target.
    split;[exact Short|]. split;[exact Beg|]. split;[exact Call|]. split;[exact Located1|]. split;[exact Text|].
    split;[rewrite Parts0,!length_app;lia|]. split;[exact Before|]. split;[exact Save|].
    split;[exact ToEnd|]. split;[reflexivity|]. split.
    - right. intros slot0 Slot0.
      refine (field_passes _ _ _ _ _ _ Ready Ow Fit PastRows Prev Life F_values_ (pre ++ fs) y (ticks ++ suffix) _
        ltac:(discriminate) Parts0 Before ToEnd _ _ Keep slot0 _).
      + rewrite Back. eexists. reflexivity.
      + exact (Nat.lt_le_trans _ _ _ Low (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier
          _ _ _ Head _ Beg ltac:(rewrite Cut,Parts,!length_app;lia))).
      + rewrite Save. exact Slot0.
    - rewrite (response_seen i rho own saved k K (Normal answer) clock _ (next (client full)) Next).
      unfold save_heap. rewrite NativeCxxLogic.fetch_there;[exact Read|].
      change (a <> S d). intro Bad.
      destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
      rewrite Bad in Obj. rewrite Obj in Init. discriminate Init. }
  assert (Write : through_calls i init pre (pre ++ fs) (cache_put a)).
  { refine (through_member i init pre (state,pt) first _ fs _ _ tau own h K 137
      [RLoc p;RLoc (at_cell key);RLoc (at_cell (S d))] k _ Beg Call eq_refl _ Located1 Text).
    right. split;[reflexivity|]. eexists. reflexivity. }
  assert (Skip : through_calls i init pre ((pre ++ fs) ++ ticks) (cache_put a)).
  { refine (through_join _ _ _ _ _ _ Write _).
    refine (through_client _ _ _ y _ ticks _ _ Before _ Ticks).
    rewrite Back. eexists. reflexivity. }
  split;[exact Skip|].
  assert (AtResult : result_at ((pre ++ fs) ++ ticks) i init es z rho own k K
      (State (save_heap (S d) tag ys x N) clock) (Normal answer)).
  { eexists last,rest1,_,(at_clock saved clock).
    exact (conj Whole (conj Reached (conj Rest (conj Last Next)))). }
  destruct (advance_quiet_response _ i init es z rho own k K (save_heap (S d) tag ys x N) clock (Normal answer)
     (NativeUnrTableCombination.sum_resumed ret result) (Automatic d :: F) (State N clock)
     (NativeUnrTableCombination.sum_reply result) Quiet AtResult) as (later & Flow & Seen).
  - exact (save_end (actual i) N clock a ty term (at_cell (S n)) (at_cell f) key (at_cell d)
      (S d) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      ret (Automatic d :: F) tag ys x (Normal answer)).
  - intros. exact I.
  - exists later. exact (conj (after_reads _ _ _ _ _ _ Skip Flow) Seen).
Qed.

Lemma cache_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre entry e rest tau own h F d term ty n f key L tag ys x c ds limits G budget st w sign v,
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let M := save_heap (S d) tag ys x L in let p := values_field a in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  calling (snd z) = Some dest -> es = pre ++ e :: rest ->
  runs (initial i init) pre entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> client_at i first (tau,Running cmd K (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G budget st ->
  cache_space st -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * p cmd first End Cut Beg Rem Call At Builder Room Valid Key.
  refine (cache_before_client _ _ _ _ _ Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d
    term ty n f key L tag ys x c ds limits G budget st w sign v _ _ _ Cut Beg Rem Call At Builder Room Valid Key).
  - destruct (called _ _ End) as (flag & old & op & notes & policy & Eq & _).
    exists old. now rewrite Eq.
  - exact (quiet_until_call _ _ End).
  - intros rho held cb frames state err Fail.
    exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier rho held cb frames state err dest End Fail).
Qed.

Definition physical_expression R s idx ys x :=
  fetch (memory s) (at_cell idx) = Some (enc_expression ys x) /\
  exists q tag t, addresses R (terms idx) = Some q /\
    table_in (memory (space R)) q tag t /\ holds_terms (memory (space R)) t ys.

Lemma current_physical_save : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s key d k ds limits G budget st w sign v ys x,
  let cmd := save_call a key (S d) k in
  runs (initial i init) es z -> declaration_path i init es z s a ->
  physical_expression (fst (fst z)) s (S d) ys x ->
  NativeKernelLinear.builder_at (memory s) a ds limits G budget st ->
  NativeUnrTablePathCoverage.cache_room 0 st -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch (memory s) (at_cell key) = Some (enc_typed w sign v) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/ cache_write i init es z s a.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Run Path Source Builder Room Valid Key.
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as [cell Here].
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cache_at_builder launched_cache _ _ Ready Ow Fit _ _ _ _ Run Earlier Prior Life)
    as [Known|Written];[|now right].
  assert (History : cache_access i init (List.length es) (fst (fst z)) s a) by (left;left;now left).
  apply (cache_from_access launched_cache _ _ _ Ready Ow Fit Earlier Prior) in History.
  2: { exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cached_table launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ History)
    as (slot & tag & t & rs & g & Addr & Table & Values & Keys & Map).
  destruct Source as (Read & q & tg & te & Terms & Physical & Held).
  left;left;left. unfold cmd,save_call,local_attachment. intros. destruct s as [M c].
  exact (AtValue _ _ _ _ a ds limits G budget st rs slot tag t w sign v key (S d) g x te ys 0 k q tg
    Addr Terms Physical Builder Room ltac:(vm_compute;discriminate) Table Values Map Valid Key Read Held).
Qed.

Lemma current_save : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s key d k ds limits G budget st w sign v ys x,
  let cmd := save_call a key (S d) k in
  runs (initial i init) es z -> declaration_path i init es z s a ->
  expression_source i init (List.length es) (fst (fst z)) s (at_cell (S d)) ys x ->
  NativeKernelLinear.builder_at (memory s) a ds limits G budget st ->
  NativeUnrTablePathCoverage.cache_room 0 st -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch (memory s) (at_cell key) = Some (enc_typed w sign v) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/ cache_write i init es z s a.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Run Path Source Builder Room Valid Key.
  exact (current_physical_save _ _ _ _ _ Ready Ow Fit Earlier Prior s key d k ds limits G budget st
    w sign v ys x Run Path (conj (proj1 Source) (expression_table launched_cache _ _ _ Ready Ow Fit Earlier Prior
      _ _ _ _ _ Source)) Builder Room Valid Key).
Qed.

Definition returned_rows start a i init es z rho own n F U clock ys x :=
  let cmd := prepared_exit n (CReturn (successful ys x)) in
  exists pre data site h post tree,
    let target := at_host i rho own h cmd F in let y := (data,(A.outside false site target,0)) in
    es = pre ++ post /\ runs (initial i init) pre y /\ runs y post z /\
    client_at i target (rho,Running cmd F (State U clock)) /\
    outgoing (fst data) = Some tree /\ rows tree = enc_terms ys /\
    snd (snd data) = None /\ through_calls i init start pre (cache_put a) /\
    recorded_cache i init es z a U pre.

Lemma saved_rows_before_client : forall origin i init es z rho own n F U clock ys x,
  forall pre data site h post a term ty f key d tag V y,
    let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
    let k := save_resume (expression_names env d) ret in
    let cmd := k y in let K := expression_stack d F in
    let M := save_heap (S d) tag ys x ((d,V)::U) in
    let first := at_host i rho own h cmd K in let pt := (data,(A.outside false site first,0)) in
    quiet_to z -> es = pre ++ post ->
    runs (initial i init) pre pt -> runs pt post z ->
    client_at i first (rho,Running cmd K (State M clock)) ->
    stored_terms (fst data) (S d) ys -> through_calls i init origin pre (cache_put a) ->
    recorded_cache i init es z a U pre ->
    returned_rows origin a i init es z rho own n F U clock ys x.
Proof.
  intros * Quiet Cut Beg Rem At (q & gen & tree & Addr & Stored & Rows) Paid RecordAt.
  destruct (saved_move_call a ty term (at_cell (S n)) (at_cell f) key (at_cell d)
    (S d) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
    ret ys x y) as (give & Call & Next).
  set (op := Invoke 129 [RMove (at_cell (S d))] give).
  set (after := prepared_exit n (CReturn (successful ys x))).
  change (cmd = op) in Call. unfold pt,first in Beg,Rem. unfold first in At. rewrite Call in Beg,Rem,At.
  pose proof (NativeUnrTableScaleReturn.local_give_trace (actual i) U d V F give tag ys x clock
    after [] (Running after F (State U clock)) Next ltac:(constructor)) as Trace.
  destruct (NativeUnrTableScaleReturn.traced_client i rho own h op K M clock _ after F U clock At Trace)
    as (final & Walk & Seen).
  destruct (Quiet _ _ _ _ _ Walk eq_refl I Rem (ex_intro _ site eq_refl))
    as ([out st] & tail & Split & Move & Last & _).
  pose proof (unarmed_gap _ _ _ Walk (data,(A.outside false site (at_host i rho own h op K),0))
    site _ eq_refl Move) as Here.
  cbn [snd] in Here. subst st.
  exists (pre ++ NativeUnrTableScaleReturn.give_events d []),out,site,final,tail,tree.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Move)|].
  split;[exact Last|]. split;[exact Seen|].
  destruct (NativeUnrTableScaleReturn.local_rows_given i rho own h F U d V after give data site _ _
    q gen tree tag ys x clock [] Next (Forall_nil _) At Walk Move Addr Stored) as [Off Clear].
  split;[exact Off|]. split;[exact Rows|]. split;[exact (Clear eq_refl)|].
  assert (Reads : only_reads i init pre (pre ++ NativeUnrTableScaleReturn.give_events d [])).
  { refine (through_client _ _ _ _ _ _ _ _ Beg _ Walk). eexists. reflexivity. }
  exact (conj (after_reads _ _ _ _ _ _ Paid Reads)
    (cache_through_terms _ _ _ _ _ _ _ _ RecordAt (reads_terms_only _ _ _ _ Reads))).
Qed.

Lemma saved_rows : forall origin i init es z rho own n F U clock ys x,
  forall dest pre data site h post a term ty f key d tag V y,
    let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
    let k := save_resume (expression_names env d) ret in
    let cmd := k y in let K := expression_stack d F in
    let M := save_heap (S d) tag ys x ((d,V)::U) in
    let first := at_host i rho own h cmd K in let pt := (data,(A.outside false site first,0)) in
    calling (snd z) = Some dest -> es = pre ++ post ->
    runs (initial i init) pre pt -> runs pt post z ->
    client_at i first (rho,Running cmd K (State M clock)) ->
    stored_terms (fst data) (S d) ys -> through_calls i init origin pre (cache_put a) ->
    recorded_cache i init es z a U pre ->
    returned_rows origin a i init es z rho own n F U clock ys x.
Proof.
  intros * End. exact (saved_rows_before_client origin i init es z rho own n F U clock ys x
    pre data site h post a term ty f key d tag V y (quiet_until_call _ _ End)).
Qed.

From CppL Require NativeUnrTableBuildCacheModel.

(* The actual insert fixes the Builder transition for any interpretation of
   its key and result. Both local cells must disappear before restoring fuel. *)
Definition saved_model a M d key ys x level restored N :=
  forall ds limits G St w s v e,
    NativeKernelLinear.builder_at M a ds limits G level St ->
    key < d -> fetch M (at_cell key) = Some (enc_typed w s v) ->
    NativeKernelLinearValues.key_fits (w,s,v) ->
    expr_same ys x e -> rows_fit ys -> fits_wide x ->
    LinearConsistency.described St w s v e -> Syntax.int_ty_ok w s = true ->
    NativeKernelLinear.builder_at N a ds limits G restored (Linear.with_value St w s v e).

Definition read_exit_from start i init es z a own n F M ys x d key :=
  exists rho N c,
    NativeKernelLinearMembers.moved a M N /\
    (exists later, through_calls i init start later (cache_put a) /\
      result_at later i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State N c) (Normal (successful ys x))) /\
    (forall level, NativeKernelLinear.level_at M a level -> NativeKernelLinear.level_at N a level) /\
    returned_rows start a i init es z rho own n F N c ys x /\
    (forall level, saved_model a M d key ys x level level N).

Definition read_exit i init es z a own n F M ys x d key :=
  exists start, read_exit_from start i init es z a own n F M ys x d key.

Lemma release_before_client : forall i init es z a pre entry tau own h F d term ty n f key V M tag ys x c,
  quiet_to z -> a < d ->
  NativeKernelLinearMembers.moved a M M ->
  cache_result i init es z a pre entry tau own h F d term ty n f key ((d,V)::M) tag ys x c ->
  read_exit_from pre i init es z a own n F M ys x d key.
Proof.
  intros * Quiet Low Same
    (slot & generation & t & original & g & w & s & v & fs & y & tail & start & site & full &
     saved & N & clock & value & rs & tree & gen & rho & ticks & last & rest &
     Fetched & _ & _ & Original & Map & Cut & Head & _ & _ & _ & _ & Split & Gap & Rest & Last & At & Position &
     Update & _ & _ & _ & Beg & Stored & [Recorded _] & Skip & origin & Write & Past).
  assert (Kept : exists U, N = (d,V)::U /\ NativeKernelLinearMembers.moved a M U).
  { assert (Cases : N = (d,V)::M \/ NativeKernelLinearMembers.moved a ((d,V)::M) N).
    { destruct Update as (j & [|] & _ & Change).
      - right. exact (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 Change))))).
      - left. exact (proj1 (proj2 (proj2 (proj2 Change)))). }
    destruct Cases as [->|(cl & ->)];[now exists M|].
    rewrite NativeCxxHeapLogic.update_cons_ne by lia. exists (update a cl M). split;[reflexivity|now exists cl]. }
  destruct Kept as (U & -> & Move).
  set (ret := fun u => Leave (prepared_exit n u)) in *.
  set (result := saved_return ys x (Normal value)) in *.
  exists rho,U,clock.
  split;[exact Move|].
  split.
  - destruct (advance_quiet_response origin i init es z rho own (NativeUnrTableCombination.sum_resumed ret result)
      (Automatic d :: F) _ clock (NativeUnrTableCombination.sum_reply result)
      (fun v => prepared_exit n (CReturn v)) F (State U clock) (Normal (successful ys x)) Quiet Past)
      as (later & Flow & Seen).
    + apply pass_leave. apply resting.
    + intros. exact I.
    + exists later. exact (conj (after_reads _ _ _ _ _ _ Write Flow) Seen).
  - split.
    { intros level Fuel.
      assert (Raised : NativeKernelLinear.level_at ((d,V)::M) a level).
      { now rewrite NativeKernelLinearConstraints.level_there by lia. }
      assert (Held : NativeKernelLinear.level_at ((d,V)::U) a level).
      { refine (level_field _ _ _ _ _ Raised).
        destruct Update as (j & [|] & _ & Change).
        - exact (NativeUnrTablePathStep.fuel_sibling a (values_field a) ((d,V)::M) true _ _
            eq_refl eq_refl (proj1 (proj2 (proj2 (proj2 Change))))).
        - now rewrite (proj1 (proj2 (proj2 (proj2 Change)))). }
      now rewrite NativeKernelLinearConstraints.level_there in Held by lia. }
    split.
    + destruct last as [data state]. cbn [snd] in Last. subst state.
      refine (saved_rows_before_client pre i init es z rho own n F U clock ys x ((pre ++ fs) ++ ticks)
        data site (at_clock saved clock) rest a term ty f key d tag V value Quiet _ _ Rest At Stored Skip _).
      * now rewrite Cut,Split,app_assoc.
      * exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Beg Head) Gap).
      * refine (cache_in_memory _ _ _ _ _ _ _ _ Recorded _).
        rewrite NativeCxxLogic.fetch_there by (change (a <> d);lia). reflexivity.
    + intros level ds limits G St width sign term0 e Model Early Key Valid Expr Fit Wide Desc OK.
      unfold save_heap in Fetched.
      rewrite !NativeCxxLogic.fetch_there in Fetched by (change (root (at_cell key)) with key;lia).
      rewrite Key in Fetched.
      pose proof (f_equal (fun o => match o with Some v => v | None => VUnit end) Fetched) as Equal.
      change (enc_typed width sign term0 = enc_typed w s v) in Equal.
      rewrite <- Equal in Position,Update.
      pose proof (map_fetch _ _ _ _ _ Map) as Read.
      cbn [memory] in Read. unfold save_heap in Read.
      rewrite NativeCxxLogic.fetch_there in Read by (change (root (values_field a)) with a;lia).
      pose proof (NativeUnrTablePathGuard.builder_above M a _ _ _ _ _ d V Model Low) as Raised.
      pose proof (NativeUnrTableBuildCacheModel.builder_after_save own h saved original t
        ((d,V)::M) a g width sign term0 ys x rs tree ((d,V)::U) gen clock full value
        _ ds limits G level St e Raised Read Original Valid Expr Fit Wide Desc OK Position Update) as New.
      apply NativeKernelLinearConstraints.builder_at_pop in New;[exact New|exact Low].
Qed.

Lemma release_read : forall i init es z dest a pre entry tau own h F d term ty n f key V M tag ys x c,
  calling (snd z) = Some dest -> a < d ->
  NativeKernelLinearMembers.moved a M M ->
  cache_result i init es z a pre entry tau own h F d term ty n f key ((d,V)::M) tag ys x c ->
  read_exit_from pre i init es z a own n F M ys x d key.
Proof.
  intros * End. exact (release_before_client i init es z a pre entry tau own h F d term ty n f key V M tag ys x c
    (quiet_until_call _ _ End)).
Qed.

From CppL Require Import NativeUnrTableBuildBoundary.
From CppL Require NativeUnrTableBuildCacheRestore NativeUnrTablePathStep NativeKernelLinearRanges.
From CppL Require NativeUnrTableSingleReturn NativeCxxOrderBridge.

Definition value_released_from before level i init es z a own n F M rho N c r :=
  exists f w s t k K L R,
    a < n /\ S (S n) <= f /\
    F = prepared_stack f (key_cell t f) (division_stack n k K) /\
    M = prepared_memory (memory (frame_at a L n true)) f w s t /\
    NativeKernelLinearMembers.moved a L R /\ NativeKernelLinear.level_at R a (S level) /\
    NativeUnrTableBuildCacheRestore.retained a N R /\
    fetch R (values_field a) = fetch N (values_field a) /\
    @NativeUnrTableClientPath.following BeforeGive event ask_event write_event (actual i)
      [ChangeCell false (NativeKernelLinearRanges.fuel_place a) (NativeUnrTablePathStep.raised_fuel level)]
      (ends (fun v => prepared_exit n (CReturn v)) F (State N c) r) (ends k K (State R c) r) /\
    (exists later, only_reads i init before later /\ result_at later i init es z rho own k K (State R c) r) /\
    (forall ds limits G St, S level <= fuel_bound ->
      NativeKernelLinear.builder_at N a ds limits G level St ->
      NativeKernelLinear.builder_at R a ds limits G (S level) St).

Definition value_released_at level i init es z a own n F M rho N c r :=
  exists before, value_released_from before level i init es z a own n F M rho N c r.

Definition value_released i init es z a own n F M rho N c r :=
  NativeKernelLinearMembers.moved a M N /\ NativeKernelLinear.level_at N a (Nat.pred fuel_bound) /\
  past_result i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State N c) r /\
  value_released_at (Nat.pred fuel_bound) i init es z a own n F M rho N c r.

Definition released_into (eligible : B.point -> Prop) i a own n F M r :=
  forall f w s t k K L, a < n -> S (S n) <= f ->
    F = prepared_stack f (key_cell t f) (division_stack n k K) ->
    M = prepared_memory (memory (frame_at a L n true)) f w s t ->
    forall rho saved, eligible (response_point (actual i) rho own saved k K r 0).

Lemma prepared_to_client : forall eligible before level i init es z a own n F M rho Q c r,
  level <= fuel_bound -> complete_walk eligible z -> released_into eligible i a own n F M r ->
  value_frame a n F M ->
  NativeKernelLinearMembers.moved a M Q -> NativeKernelLinear.level_at Q a level ->
  result_at before i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State Q c) r ->
  value_released_from before level i init es z a own n F M rho Q c r.
Proof.
  intros * Small End Live (f & w & s & t & k & K & L & Low & Later & -> & ->) Moved Level Done.
  destruct (NativeUnrTableBuildCacheRestore.caller_cell _ _ _ _ _ _ _ _ Low Later Moved)
    as (P & -> & Move).
  pose proof (NativeUnrTableBuildCacheRestore.returned_level _ _ _ _ _ _ _ _ Low Later Level) as Paid.
  destruct (NativeUnrTablePathStep.level_raise _ _ _ Paid) as (R & Restore).
  exists f,w,s,t,k,K,L,R.
  split;[exact Low|]. split;[exact Later|]. split;[reflexivity|]. split;[reflexivity|].
  pose proof (release_prepared (actual i) a P n R _ f c w s t k K r Low Paid Restore) as Leave.
  pose proof (@recorded_release_prepared BeforeGive event ask_event write_event (actual i)
    a P n R _ f c w s t k K r Low Paid Restore) as Release.
  rewrite NativeUnrTablePathStep.fuel_restored in Restore by (unfold fuel_bound in Small;lia).
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Restore) as [[saved Put] Full].
  split;[rewrite Put;now apply NativeKernelLinearMembers.moved_step|]. split;[exact Full|].
  split.
  { exact (NativeUnrTableBuildCacheRestore.retain_next _ _ _ _
      (proj1 (NativeUnrTableBuildCacheRestore.close_local _ _ _ _ _ _ _ Low Later))
      (NativeUnrTableBuildCacheRestore.retain_fuel _ _ _ _ Restore)). }
  split.
  { assert (Last : f < key_cell t f) by (unfold key_cell,after;destruct (owns_storage _);lia).
    unfold prepared_memory,norm_memory,frame_at.
    cbn [memory next born]. rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia).
    exact (NativeUnrTablePathStep.plain_sibling (values_field a) (NativeKernelLinearRanges.fuel_place a)
      _ _ _ _ eq_refl eq_refl eq_refl Restore). }
  split;[exact Release|]. split.
  - exact (advance_local_response eligible _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Done Leave
      (Live f w s t k K L Low Later eq_refl eq_refl rho)).
  - intros ds limits G St Fuel New.
    pose proof (NativeUnrTableBuildCacheRestore.returned_model _ _ _ _ _ _ _ _ _ _ _ _ Low Later New) as Bare.
    exact (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Bare Fuel Restore)).
Qed.

Lemma prepared_to_caller_from : forall before level i init es z a own n F M rho Q c r dest,
  level <= fuel_bound -> calling (snd z) = Some dest -> value_frame a n F M ->
  NativeKernelLinearMembers.moved a M Q -> NativeKernelLinear.level_at Q a level ->
  result_at before i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State Q c) r ->
  value_released_from before level i init es z a own n F M rho Q c r.
Proof.
  intros * Small End. refine (prepared_to_client (fun _ => True) before level i init es z a own n F M rho Q c r
    Small (complete_to_call _ _ _ End) _). unfold released_into. intros. exact I.
Qed.

Lemma prepared_to_caller_at : forall level i init es z a own n F M rho Q c r dest,
  level <= fuel_bound -> calling (snd z) = Some dest -> value_frame a n F M ->
  NativeKernelLinearMembers.moved a M Q -> NativeKernelLinear.level_at Q a level ->
  past_result i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State Q c) r ->
  value_released_at level i init es z a own n F M rho Q c r.
Proof.
  intros * Bound End Frame Changed Level [before Done]. exists before.
  exact (prepared_to_caller_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bound End Frame Changed Level Done).
Qed.

Lemma prepared_to_caller : forall i init es z a own n F M rho Q c r dest,
  calling (snd z) = Some dest -> value_frame a n F M ->
  NativeKernelLinearMembers.moved a M Q -> NativeKernelLinear.level_at Q a (Nat.pred fuel_bound) ->
  past_result i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State Q c) r ->
  value_released i init es z a own n F M rho Q c r.
Proof.
  intros * End Frame Changed Level Done.
  refine (conj Changed (conj Level (conj Done _))).
  exact (prepared_to_caller_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_pred_l _) End Frame Changed Level Done).
Qed.

Definition carried_at i init pre ys :=
  exists y tree, runs (initial i init) pre y /\ outgoing (fst (fst y)) = Some tree /\ rows tree = enc_terms ys.

Lemma same_clock_no_begin : forall i pi d events last,
  course drawing reply event count (stepping i) pi d events last -> ~ lost last ->
  count d = count last -> forall v, ~ In (BeginCell v) events.
Proof.
  intros * Run. induction Run as [d|d e mid events last Step Rest IH];intros Safe Equal v Birth.
  - contradiction.
  - destruct (course_interval _ _ _ _ _ Rest Safe) as (Live & Before & _).
    destruct Birth as [->|Birth].
    + pose proof (NativeUnrTableBirth.begin_advances _ _ _ _ _ Step). lia.
    + assert (First : course drawing reply event count (stepping i) pi d [e] mid)
        by (econstructor;[exact Step|constructor]).
      destruct (course_interval _ _ _ _ _ First Live) as (_ & Order & _).
      exact (IH Safe ltac:(lia) v Birth).
Qed.

Lemma released_rows_before : forall eligible start a i init es z rho own n F Q c ys x k K R level,
  complete_walk eligible z ->
  (forall h, eligible (at_host i rho own h (k (successful ys x)) K)) ->
  returned_rows start a i init es z rho own n F Q c ys x ->
  @NativeUnrTableClientPath.following BeforeGive event ask_event write_event (actual i)
    [ChangeCell false (NativeKernelLinearRanges.fuel_place a) (NativeUnrTablePathStep.raised_fuel level)]
    (Running (prepared_exit n (CReturn (successful ys x))) F (State Q c))
    (Running (k (successful ys x)) K (State R c)) ->
  exists pre, through_calls i init start pre (cache_put a) /\
    result_at pre i init es z rho own k K (State R c) (Normal (successful ys x)) /\
    carried_at i init pre ys /\ recorded_cache i init es z a Q pre.
Proof.
  intros * End Live (pre & data & site & h & post & tree & Cut & Beg & Rest & At & Off & Rows & Clear & Paid & Recorded) Trace.
  destruct (Trace (turn (actual i))) as (front & Enter & Writes).
  pose proof (NativeUnrTableClientPath.trace_course i (turn (actual i)) _ _ _ Enter rho) as Course.
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Enter
    by (generalize (actual i);intros [];reflexivity).
  set (cmd := prepared_exit n (CReturn (successful ys x))) in *.
  set (next := k (successful ys x)) in *.
  destruct (NativeUnrTableScaleReturn.traced_client i rho own h cmd F Q c front next K R c
    At (before_give_client _ _ _ _ Enter)) as (live & Walk & Seen).
  assert (Free : requests front = []) by (rewrite <- effect_requests;unfold effects;now rewrite Writes).
  destruct (End _ _ _ _ _ Walk Free (Live live) Rest (ex_intro _ site eq_refl))
    as ([out st] & tail & Split & Move & Last & _).
  pose proof (unarmed_gap _ _ _ Walk (data,(A.outside false site (at_host i rho own h cmd F),0))
    site _ eq_refl Move) as Here.
  cbn [snd] in Here. subst st.
  pose proof (routed_join _ _ _ _ _ Beg Move) as Prefix.
  assert (Reads : only_reads i init pre (pre ++ front)).
  { refine (through_client _ _ _ _ _ _ _ _ Beg _ Walk). eexists. reflexivity. }
  exists (pre ++ front). split;[exact (after_reads _ _ _ _ _ _ Paid Reads)|].
  split.
  { eexists _,tail,site,live. split;[now rewrite Cut,Split,app_assoc|].
    exact (conj Prefix (conj Last (conj eq_refl Seen))). }
  destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
  destruct (replayed _ _ _ _ Enter I rho own h Visible Tags) as (raw & Flow & _).
  split;[|exact (cache_through_terms _ _ _ _ _ _ _ _ Recorded (reads_terms_only _ _ _ _ Reads))].
  eexists _,tree. split;[exact Prefix|]. split;[|exact Rows].
  refine (NativeUnrTableConstraintRange.keeps_outgoing (Some tree) _ _ _ Flow data site _ Move _ _
    (or_introl Clear) Off).
  - unfold effects. rewrite Writes. constructor;[exact I|constructor].
  - intros v Born. exfalso. refine (same_clock_no_begin _ _ _ _ _ Course _ eq_refl v Born).
    intros [Bad|Bad];discriminate.
Qed.

Lemma released_rows : forall start a i init es z rho own n F Q c ys x k K R level dest,
  calling (snd z) = Some dest ->
  returned_rows start a i init es z rho own n F Q c ys x ->
  @NativeUnrTableClientPath.following BeforeGive event ask_event write_event (actual i)
    [ChangeCell false (NativeKernelLinearRanges.fuel_place a) (NativeUnrTablePathStep.raised_fuel level)]
    (Running (prepared_exit n (CReturn (successful ys x))) F (State Q c))
    (Running (k (successful ys x)) K (State R c)) ->
  exists pre, through_calls i init start pre (cache_put a) /\
    result_at pre i init es z rho own k K (State R c) (Normal (successful ys x)) /\
    carried_at i init pre ys /\ recorded_cache i init es z a Q pre.
Proof.
  intros * End. exact (released_rows_before (fun _ => True) start a i init es z rho own n F Q c ys x
    k K R level (complete_to_call _ _ _ End) (fun _ => I)).
Qed.

Definition caller_read_at level i init es z a own n F M ys x (post : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> Prop) :=
  exists f w s t k K L rho N c R,
    a < n /\ S (S n) <= f /\
    F = prepared_stack f (key_cell t f) (division_stack n k K) /\
    M = prepared_memory (memory (frame_at a L n true)) f w s t /\
    NativeKernelLinearMembers.moved a L R /\ NativeKernelLinear.level_at R a (S level) /\
    NativeUnrTableBuildCacheRestore.retained a N R /\
    (exists start, returned_rows start a i init es z rho own n F N c ys x) /\
    exists pre, result_at pre i init es z rho own k K (State R c) (Normal (successful ys x)) /\
      carried_at i init pre ys /\ post k K R pre rho c.

Definition caller_read i init es z a own n F M ys x :=
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F M ys x
    (fun _ _ R _ _ _ => exists d key, saved_model a M d key ys x (Nat.pred fuel_bound) fuel_bound R).

Lemma read_to_caller_before : forall eligible start level i init es z a own n F M ys x d key (post : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> Prop),
  S level <= fuel_bound -> complete_walk eligible z ->
  released_into eligible i a own n F M (Normal (successful ys x)) -> value_frame a n F M ->
  NativeKernelLinear.level_at M a level ->
  read_exit_from start i init es z a own n F M ys x d key ->
  (forall f w s t k K L R,
    F = prepared_stack f (key_cell t f) (division_stack n k K) ->
    M = prepared_memory (memory (frame_at a L n true)) f w s t ->
    NativeKernelLinearMembers.moved a L R ->
    saved_model a M d key ys x level (S level) R ->
    forall pre rho c, result_at pre i init es z rho own k K (State R c) (Normal (successful ys x)) ->
    through_calls i init start pre (cache_put a) -> recorded_cache i init es z a R pre -> post k K R pre rho c) ->
  caller_read_at level i init es z a own n F M ys x post.
Proof.
  intros * Small End Live Frame Level (rho & Q & c & Moved & (before & Cost & Done) & Keep & Rows & Update) Use.
  destruct (prepared_to_client eligible before level i init es z a own n F M rho Q c _
    (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Small) End Live Frame Moved (Keep _ Level) Done)
    as (f & w & s & t & k & K & L & R & Low & Later & Stack & Locals & Move & Full & Held & SameCache & Release & Past & Transfer).
  exists f,w,s,t,k,K,L,rho,Q,c,R.
  split;[exact Low|]. split;[exact Later|]. split;[exact Stack|]. split;[exact Locals|].
  split;[exact Move|]. split;[exact Full|]. split;[exact Held|]. split;[now exists start|].
  destruct (released_rows_before eligible start a i init es z rho own n F Q c ys x k K R level
    End (Live f w s t k K L Low Later Stack Locals rho) Rows Release)
    as (pre & Writes & Returned & Carry & History).
  exists pre. split;[exact Returned|]. split;[exact Carry|].
  refine (Use f w s t k K L R Stack Locals Move _ pre rho c Returned Writes
    (cache_in_memory _ _ _ _ _ _ _ _ History SameCache)).
  intros ds limits G St w0 s0 t0 e Model Early Key Valid Expr Fit Wide Desc OK.
  apply (Transfer _ _ _ _ Small).
  exact (Update _ _ _ _ _ _ _ _ _ Model Early Key Valid Expr Fit Wide Desc OK).
Qed.

Lemma read_to_caller_at : forall start level i init es z a own n F M ys x dest d key (post : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> Prop),
  S level <= fuel_bound -> calling (snd z) = Some dest -> value_frame a n F M ->
  NativeKernelLinear.level_at M a level ->
  read_exit_from start i init es z a own n F M ys x d key ->
  (forall f w s t k K L R,
    F = prepared_stack f (key_cell t f) (division_stack n k K) ->
    M = prepared_memory (memory (frame_at a L n true)) f w s t ->
    NativeKernelLinearMembers.moved a L R ->
    saved_model a M d key ys x level (S level) R ->
    forall pre rho c, result_at pre i init es z rho own k K (State R c) (Normal (successful ys x)) ->
    through_calls i init start pre (cache_put a) -> recorded_cache i init es z a R pre -> post k K R pre rho c) ->
  caller_read_at level i init es z a own n F M ys x post.
Proof.
  intros * Small End. refine (read_to_caller_before (fun _ => True) start level i init es z a own n F M ys x
    d key post Small (complete_to_call _ _ _ End) _). unfold released_into. intros. exact I.
Qed.

Lemma read_to_caller : forall i init es z a own n F M ys x dest d key,
  calling (snd z) = Some dest -> value_frame a n F M ->
  NativeKernelLinear.level_at M a (Nat.pred fuel_bound) ->
  read_exit i init es z a own n F M ys x d key ->
  caller_read i init es z a own n F M ys x.
Proof.
  intros * End Frame Level [start Read].
  refine (read_to_caller_at start (Nat.pred fuel_bound) _ _ _ _ _ _ _ _ _ _ _ _ d key _ (Nat.le_refl _) End Frame Level Read _).
  intros f w s t k K L R _ _ _ Model _ _ _ _ _ _. now exists d,key.
Qed.

Lemma literal_saved_in_run_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre entry e rest tau own h F d term ty n f key V M clock ds limits G level St w sign t v
    (post : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> Prop),
  let x := Semantics.twrap w sign v in
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let N := save_heap (S d) 0 [] x ((d,V)::M) in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  calling (snd z) = Some dest -> es = pre ++ e :: rest ->
  runs (initial i init) pre entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> client_at i first (tau,Running cmd K (State N clock)) ->
  a < d -> key < d -> S level <= fuel_bound -> value_frame a n F M ->
  NativeKernelLinear.builder_at M a ds limits G level St ->
  cache_space St ->
  fetch M (at_cell key) = Some (enc_typed w sign t) -> NativeKernelLinearValues.key_fits (w,sign,t) ->
  Normalize.read w sign t = ([],v) -> Syntax.int_ty_ok w sign = true -> fits_wide v ->
  (forall f' w' s' t' k' K' L R,
    F = prepared_stack f' (key_cell t' f') (division_stack n k' K') ->
    M = prepared_memory (memory (frame_at a L n true)) f' w' s' t' ->
    NativeKernelLinearMembers.moved a L R ->
    saved_model a M d key [] x level (S level) R ->
    fits_wide x -> expr_same [] x (Linear.enone x) ->
    NativeKernelLinear.builder_at R a ds limits G (S level) (Linear.with_value St w sign t (Linear.enone x)) ->
    forall prefix rho c, result_at prefix i init es z rho own k' K' (State R c) (Normal (successful [] x)) ->
    through_calls i init pre prefix (cache_put a) -> recorded_cache i init es z a R prefix -> post k' K' R prefix rho c) ->
  cache_result i init es z a pre entry tau own h F d term ty n f key ((d,V)::M) 0 [] x clock /\
  read_exit i init es z a own n F M [] x d key /\
  caller_read_at level i init es z a own n F M [] x post.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Cut Beg Rem Call At Low Time Amount Frame Model Room Key Valid Shape Width Wide Use.
  assert (Builder : NativeKernelLinear.builder_at N a ds limits G level St).
  { refine (NativeUnrTablePathGuard.builder_above ((d,V)::M) a _ _ _ _ _ (S d) _ _ ltac:(lia)).
    exact (NativeUnrTablePathGuard.builder_above M a _ _ _ _ _ d _ Model Low). }
  assert (Stored : fetch N (at_cell key) = Some (enc_typed w sign t)).
  { unfold N,save_heap. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell];lia). exact Key. }
  pose proof (cache_in_run i init es z a Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d term ty n f key
    ((d,V)::M) 0 [] x clock ds limits G level St w sign t End Cut Beg Rem Call At Builder
    Room Valid Stored) as Saved.
  pose proof (release_read i init es z dest a pre entry tau own h F d term ty n f key V M 0 [] x clock
    End Low (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) Saved) as Back.
  split;[exact Saved|]. split;[now exists pre|].
  refine (read_to_caller_at pre level _ _ _ _ _ _ _ _ _ _ _ _ d key _ Amount End Frame
    (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Model) Back _).
  intros f' w' s' t' k' K' L R Stack Heap Move Update prefix rho c Return Flow History.
  pose proof (NativeKernelLinearSteps.twrap_wide w sign v Width Wide) as FitX.
  assert (Same : expr_same [] x (Linear.enone x)) by repeat constructor.
  refine (Use f' w' s' t' k' K' L R Stack Heap Move Update FitX Same _ prefix rho c Return Flow History).
  refine (Update ds limits G St w sign t (Linear.enone x) Model Time Key Valid Same I FitX _ Width).
  split;[constructor|]. rewrite Shape. reflexivity.
Qed.

Lemma literal_saved_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre entry e rest tau own h F d term ty n f key V M clock ds limits G level St w sign t v
    (post : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> Prop),
  let x := Semantics.twrap w sign v in
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let N := save_heap (S d) 0 [] x ((d,V)::M) in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  calling (snd z) = Some dest -> es = pre ++ e :: rest ->
  runs (initial i init) pre entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> client_at i first (tau,Running cmd K (State N clock)) ->
  a < d -> key < d -> S level <= fuel_bound -> value_frame a n F M ->
  NativeKernelLinear.builder_at M a ds limits G level St ->
  fetch M (values_field a) = Some (map_value T_values []) ->
  fetch M (at_cell key) = Some (enc_typed w sign t) -> NativeKernelLinearValues.key_fits (w,sign,t) ->
  Normalize.read w sign t = ([],v) -> Syntax.int_ty_ok w sign = true -> fits_wide v ->
  (forall f' w' s' t' k' K' L R,
    F = prepared_stack f' (key_cell t' f') (division_stack n k' K') ->
    M = prepared_memory (memory (frame_at a L n true)) f' w' s' t' ->
    NativeKernelLinearMembers.moved a L R ->
    saved_model a M d key [] x level (S level) R ->
    fits_wide x -> expr_same [] x (Linear.enone x) ->
    NativeKernelLinear.builder_at R a ds limits G (S level) (Linear.with_value St w sign t (Linear.enone x)) ->
    forall prefix rho c, result_at prefix i init es z rho own k' K' (State R c) (Normal (successful [] x)) ->
    through_calls i init pre prefix (cache_put a) -> recorded_cache i init es z a R prefix -> post k' K' R prefix rho c) ->
  read_exit i init es z a own n F M [] x d key /\
  caller_read_at level i init es z a own n F M [] x post.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Cut Beg Rem Call At Low Time Amount Frame Model Empty Key Valid Shape Width Wide Use.
  exact (proj2 (literal_saved_in_run_with i init es z a Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d term ty
    n f key V M clock ds limits G level St w sign t v post End Cut Beg Rem Call At Low Time Amount Frame Model
    (uncharged_space _ (empty_cache_room _ _ _ _ _ _ _ Model Empty)) Key Valid Shape Width Wide Use)).
Qed.

Definition literal_caller prefix_rows i init es z a :=
  (exists pre d post, es = pre ++ post /\ prior_tree i init pre d /\ previous_write i init pre) \/
  exists own n F M x d key ds limits G w sign t,
    let St := NativeUnrTableFreshTerms.constraints_only prefix_rows in
    fetch M (at_cell key) = Some (enc_typed w sign t) /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    read_exit i init es z a own n F M [] x d key /\
    caller_read_at (Nat.pred fuel_bound) i init es z a own n F M [] x
      (fun _ _ R _ _ _ => saved_model a M d key [] x (Nat.pred fuel_bound) fuel_bound R /\
        NativeKernelLinear.builder_at R a ds limits G fuel_bound (Linear.with_value St w sign t (Linear.enone x))).

Lemma literal_to_caller : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  after_literal prefix_rows i init es z a -> literal_caller prefix_rows i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior dest End
    (pre & entry & suffix & tau & own & h & K & key & d & k & Cut & Beg & Tail & Call & _ &
      (term & ty & n & f & F & L & c & x & Stack & Resume & At & Empty & V & M & defs & lm & ctx &
         Locals & Low & Frame & Model & w & sign & t & v & Time & Key & Valid & Shape & Width & Wide & Value) &
      [Pending|(_ & _ & e & rest & _site & _es & _y & _post &
          _out & _back & _num & Split & _)]).
  - left. exists pre,d,suffix. exact (conj Cut Pending).
  - right. subst suffix L K k x.
    change (fetch (save_heap (S d) 0 [] (Semantics.twrap w sign v) ((d,V)::M)) (values_field a) = Some (map_value T_values [])) in Empty.
    unfold save_heap in Empty. rewrite !NativeCxxLogic.fetch_there in Empty by
      (change (root (values_field a)) with a;lia).
    exists own,n,F,M,(Semantics.twrap w sign v),d,key,defs,lm,ctx,w,sign,t.
    split;[exact Key|]. split;[exact Model|].
    refine (literal_saved_in_run i init es z a Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d term ty n f key V M c
      defs lm ctx (Nat.pred fuel_bound) _ w sign t v _ End Cut Beg Tail Call At Low Time (Nat.le_refl _) Frame
      Model Empty Key Valid Shape Width Wide _).
    intros f' w' s' t' k' K' L R _ _ _ Update _ _ New prefix0 rho c0 _ _ _. exact (conj Update New).
Qed.
From CppL Require NativeUnrTableSystemResume.
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Definition after_save_with (keep : list event -> Prop) (loss : Prop) tag i init es z a state own M term ty n f key d F w s poly ys x :=
  let L := (d,Cell 0 (NativeUnrTablePathValue.read_object w s poly))::M in
  (loss /\
   exists c, state = State (save_heap (S d) tag ys x L) c) \/
  (exists pre, keep pre /\ read_exit_from pre i init es z a own n F M ys x d key /\
   NativeKernelLinear.level_at M a (Nat.pred fuel_bound) /\
   exists entry tau h c, cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c).

Definition after_save_by := after_save_with (fun _ => True).

Definition after_save_at tag i init es z a state :=
  after_save_by (cache_write i init es z state a) tag i init es z a state.

Lemma save_stored_in_run_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M term ty n f key d F w sign poly tag ys x pre data suffix out tau h c rho held mem op J,
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  let entry := (data,(A.outside false out first,0)) in
  let P := expression_cells M d w sign poly tag ys x in
  let dest := at_host i rho held mem op J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a ->
  a < d -> fetch M ty = Some (type_value w sign) -> save_input a d key M w sign ->
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running cmd K (State P c)) ->
  physical_expression (fst data) (State P c) (S d) ys x ->
  forall loss : Prop, (pre = es -> cache_write i init es z (src held mem) a ->
    memory (src held mem) = P -> loss) ->
  forall keep : list event -> Prop, keep pre ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  after_save_with keep loss tag i init es z a (src held mem) own M term ty n f key d F w sign poly ys x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Ty
    (KeyLow & Below & ds & limits & G & U & t & Builder & Room & Valid & Key) Cut Beg Rem At Source loss Recover keep Kept.
  pose proof (proj1 (expression_builder M a d ds limits G _ U ty w sign poly tag ys x Below Builder Ty)) as Model.
  assert (Get : fetch P (at_cell key) = Some (enc_typed w sign t)).
  { unfold P,expression_cells. rewrite !NativeCxxLogic.fetch_there by (change (root (at_cell key)) with key;lia).
    exact Key. }
  destruct suffix as [|e rest].
  - assert (Eq : z = entry) by (inversion Rem;reflexivity).
    rewrite app_nil_r in Cut. subst pre z.
    change (Some first = Some dest) in End. unfold first,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
    rewrite View in Path,Recover |- *.
    destruct (current_physical_save _ _ _ _ _ Ready Ow Fit Earlier Prior (State P c) key d k ds limits G _ U
      w sign t ys x Beg Path Source Model Room Valid Get) as [Done|Changed].
    + left. exact Done.
    + right. left. split;[exact (Recover eq_refl Changed eq_refl)|exists c;reflexivity].
  - set (L := (d,Cell 0 (NativeUnrTablePathValue.read_object w sign poly))::M).
    pose proof (cache_in_run i init es z a Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d term ty n f key
      L tag ys x c ds limits G _ U w sign t End Cut Beg Rem eq_refl At Model (uncharged_space _ Room) Valid Get) as Served.
    right. right. exists pre. split;[exact Kept|]. split.
    + exact (release_read i init es z dest a pre entry tau own h F d term ty n f key _ M tag ys x c End Low
        (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) Served).
    + split;[exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder)|].
      exists entry,tau,h,c. exact Served.
Qed.

Lemma save_stored_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M term ty n f key d F w sign poly tag ys x pre data suffix out tau h c rho held mem op J,
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  let entry := (data,(A.outside false out first,0)) in
  let P := expression_cells M d w sign poly tag ys x in
  let dest := at_host i rho held mem op J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a ->
  a < d -> fetch M ty = Some (type_value w sign) -> save_input a d key M w sign ->
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running cmd K (State P c)) ->
  physical_expression (fst data) (State P c) (S d) ys x ->
  forall loss : Prop, (pre = es -> cache_write i init es z (src held mem) a ->
    memory (src held mem) = P -> loss) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  after_save_by loss tag i init es z a (src held mem) own M term ty n f key d F w sign poly ys x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Ty Input Cut Beg Rem At Source loss Recover.
  exact (save_stored_in_run_with i init es z a Ready Ow Fit Earlier Prior own M term ty n f key d F w sign poly tag
    ys x pre data suffix out tau h c rho held mem op J End Path Low Ty Input Cut Beg Rem At Source loss Recover
    (fun _ => True) I).
Qed.

Lemma save_to_caller {keep : list event -> Prop} : forall i init es z a state own M term ty n f key d F w s poly tag ys x dest (loss : Prop),
  calling (snd z) = Some dest -> value_frame a n F M ->
  after_save_with keep loss tag i init es z a state own M term ty n f key d F w s poly ys x ->
  loss \/ caller_read i init es z a own n F M ys x.
Proof.
  intros * End Frame [[Written _]|(pre & _ & Read & Level & _)].
  - now left.
  - right. exact (read_to_caller _ _ _ _ _ _ _ _ _ _ _ _ d key End Frame Level (ex_intro _ pre Read)).
Qed.

Definition after_save i init es z a state own M :=
  after_save_with (NativeUnrTableSingleReturn.clear_fields i init a)
    (cache_write i init es z state a /\ fetch M (cache_field a) <> Some (map_value T_values []))
    1 i init es z a state own M.

Lemma save_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M term ty n f key d F w sign poly ys x pre data suffix out tau h c rho held mem op J,
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  let entry := (data,(A.outside false out first,0)) in
  let P := expression_cells M d w sign poly 1 ys x in
  let dest := at_host i rho held mem op J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a ->
  a < d -> fetch M ty = Some (type_value w sign) -> save_input a d key M w sign ->
  NativeUnrTableSingleReturn.clear_fields i init a pre ->
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running cmd K (State P c)) ->
  expression_source i init (List.length es) (fst data) (State P c) (at_cell (S d)) ys x ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  after_save i init es z a (src held mem) own M term ty n f key d F w sign poly ys x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Ty Input Clear Cut Beg Rem At Source.
  refine (save_stored_in_run_with _ _ _ _ _ Ready Ow Fit Earlier Prior own M term ty n f key d F w sign poly 1
    ys x pre data suffix out tau h c rho held mem op J End Path Low Ty Input Cut Beg Rem At
    (conj (proj1 Source) (expression_table launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ Source))
    _ _ (NativeUnrTableSingleReturn.clear_fields i init a) Clear).
  intros <- Written Equal. split;[exact Written|]. intros Empty.
  refine (NativeUnrTableSystemResume.cache_not_written _ _ _ _ _ _ Ready Ow Fit Earlier
    (proj1 Clear F_values_ ltac:(discriminate) ltac:(discriminate)) _ Written).
  rewrite Equal. unfold P,expression_cells.
  rewrite !NativeCxxLogic.fetch_there by (change (root (cache_field a)) with a;lia). exact Empty.
Qed.

Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).

Definition cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount :=
  let rows := [(0,amount)] in let x := factor_constant poly w route in
  match serve (actual i) c 0 term_need with
  | Some _ => False
  | None =>
      match route,w with
      | None,_ | Some [],0 => after_save i init es z a state own M term ty n f key d F w s poly rows x
      | Some ps,_ => coefficient_exit i init es z tau own M n a term ty f key d F w s poly (Some ps) c amount
      end
  end.

Lemma exit_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own M term ty n f key d F w s poly route c amount rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  a < d -> fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_exit i init es z (src held mem) tau own M n a term ty f key d F w s poly route c amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Ty Input Served.
  pose proof Served as Next. unfold coefficient_exit,coefficient_exit_with in Next. unfold cache_exit.
  destruct (serve (actual i) c 0 term_need) as [err|] eqn:Cost.
  { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (serve_kind _ _ _ _ _ Cost) Next). }
  destruct Next as (pre & data & suffix & out & h & Cut & Start & Rem & Clear & At & Source).
  pose proof (save_in_run i init es z a Ready Ow Fit Earlier Prior own M term ty n f key d F w s poly [(0,amount)]
    (factor_constant poly w route) pre data suffix out tau h (S c) rho held mem op J End Path Low Ty Input Clear Cut) as Save.
  destruct route as [[|p ps]|].
  - destruct w;[exact (Save Start Rem At Source)|now right].
  - destruct w;now right.
  - exact (Save Start Rem At Source).
Qed.

From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTableBuildFactorResult NativeUnrTablePathBound.
From CppL Require NativeKernelInterface.

From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableBuildWrapTail
  NativeUnrTableBuildBounded NativeUnrTableRangeSteps NativeUnrTableBuildWrapTools NativeUnrTableBuildWrapRow
  NativeUnrTableConstraintRange NativeUnrTableRegistrationTerms NativeUnrTableScaleText
  NativeUnrTableSubtractRange NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require NativeUnrSource NativeUnrMarks NativeUnrTableInsert.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.

Lemma first_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry post tau own h K M c a g ix v more code ret rho held mem cmd J,
  let ps := (ix,v)::more in let n := List.length (enc_terms more) in let p := terms a in
  let first := at_host i tau own h (scan_begin p (S n) code ret) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix entry -> runs entry post z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst (fst entry)) a ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (scan_item p g n code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (scan_item p g n code ret) K (State M c)) /\
    stored_terms (fst (fst y)) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End View Map (slot & tag & t & Addr & Stored & Rows).
  destruct post as [|e post].
  - assert (Eq : entry = z) by now inversion Tail.
    rewrite Eq,End in Here. unfold dest,first in Here. injection Here as Rho Op Stack Held Mem.
    subst rho cmd J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,scan_begin. rewrite View. intros.
    refine (AtQuery _ _ _ _ T_terms (enc_terms ps) g p 133 t slot tag _
      Addr (or_intror (or_introl eq_refl)) _ Map Stored).
    rewrite <- Rows. apply NativeUnrTableInsert.rows_cells.
  - destruct (first_body i init es z Ready Ow Fit Earlier Prior prefix entry e post tau own h K
      M c p g T_terms (V_index ix) (V_wide v) (enc_terms more) code ret rho held mem cmd J Cut Beg Tail Here End View Map I)
      as [Done|(before & y & suffix & out & saved & Flow & Split & Before & Keep & Call & Live & _ & Headers & Blocks)].
    { now left. }
    right. exists before,y,suffix,out,saved. split;[exact Flow|].
    split;[exact Split|]. split;[exact Before|]. split;[exact Keep|].
    split;[exact Call|]. split;[exact Live|].
    exists slot,tag,t. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Rows].
Qed.

Lemma one_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry post tau own h K M c a g ix v code ret rho held mem cmd J,
  let ps := [(ix,v)] in let p := terms a in
  let first := at_host i tau own h (one_begin p code ret) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix entry -> runs entry post z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst (fst entry)) a ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (one_item p g code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (one_item p g code ret) K (State M c)) /\
    stored_terms (fst (fst y)) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End View Map Stored.
  exact (first_in_run i init es z Ready Ow Fit Earlier Prior prefix entry post tau own h K M c
    a g ix v [] code ret rho held mem cmd J Cut Beg Tail Here End View Map Stored).
Qed.

Local Abbreviation at_range a ty d b := (wrap_body a (at_cell (S d)) ty b).
Local Abbreviation wrap_after a ty d b := (wrap_next a (at_cell (S d)) ty b).
Local Abbreviation range_stack env d b ret K :=
  (pair_stack b (Caller (finite_result env d ret) :: K)).

Lemma finite_scan_at : forall E M n a term ty f key d K w s poly c ret x fields gen ps,
  let env := prepared_env a term ty n f key in
  let P := expression_cells M d w s poly gen ps x in
  let N := wide_pair c x x P in let y := S (S c) in
  let code := scan_begin (terms (S d)) (List.length (enc_terms ps)) (at_range a ty d c) (wrap_after a ty d c) in
  let F := range_stack env d c ret K in
  S d < c -> NativeCxxLogic.below c P -> fits_wide x ->
  fetch P (at_cell a) = Some (VObj C_Builder fields) -> fetch P ty = Some (type_value w s) ->
  lookup (S d) N = Some (Cell gen (enc_expression ps x)) /\
  passage E [] (Running (finite_store env d ret (RVal (V_wide x))) K
      (State (expression_cells M d w s poly gen ps 0) c))
    (Running code F (State N y)).
Proof.
  intros * Low Small Fit Builder Ty.
  assert (Read : lookup (S d) N = Some (Cell gen (enc_expression ps x))).
  { unfold N,wide_pair. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  split;[exact Read|].
  refine (passage_join E [] _ _ [] _
    (finite_call E M n a term ty f key d K w s poly gen ps c ret x fields Fit Builder) _).
  refine (passage_join E [] _ _ [] _
    (begin_wrap E P c a (at_cell (S d)) ty (finite_result env d ret) K ps x w s Small
      (NativeCxxLogic.fetch_here _ _ _ [] _) Fit Ty) _).
  destruct range_marks as (Mark & _ & First & Past & Star & Next).
  unfold wrap_range,scale_terms,NativeUnrSource.range_from. rewrite Mark,First,Past,Star,Next.
  cbn [sequel load]. eapply pass_load.
  - exact (NativeCxxLogic.fetch_member N (at_cell (S d)) F_terms _ (map_value T_terms (enc_terms ps))
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) eq_refl).
  - reflexivity.
  - reflexivity.
  - apply resting.
Qed.

Lemma finite_scan : forall E M n a term ty f key d K w s poly c ret x fields amount,
  let ps := [(0,amount)] in let env := prepared_env a term ty n f key in
  let P := expression_cells M d w s poly 1 ps x in
  let N := wide_pair c x x P in let y := S (S c) in
  let code := one_begin (terms (S d)) (at_range a ty d c) (wrap_after a ty d c) in
  let F := range_stack env d c ret K in
  S d < c -> NativeCxxLogic.below c P -> fits_wide x ->
  fetch P (at_cell a) = Some (VObj C_Builder fields) -> fetch P ty = Some (type_value w s) ->
  lookup (S d) N = Some (Cell 1 (enc_expression ps x)) /\
  passage E [] (Running (finite_store env d ret (RVal (V_wide x))) K
      (State (expression_cells M d w s poly 1 ps 0) c))
    (Running code F (State N y)).
Proof.
  intros * Low Small Fit Builder Ty.
  exact (finite_scan_at E M n a term ty f key d K w s poly c ret x fields 1 ps Low Small Fit Builder Ty).
Qed.

Lemma carried_terms : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre data site es z tau own h cmd K M c rho saved op F N d,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  let last := at_host i rho own saved op F in
  runs (initial i init) pre x -> runs x es z -> List.length pre + List.length es <= n ->
  snd z = (A.outside false site last,0) ->
  client_at i first (tau,Running cmd K (State M c)) ->
  client_at i last (rho,Running op F (State N d)) ->
  course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
    (tau,Running cmd K (State M c)) es (rho,Running op F (State N d)) ->
  host_walk first es last ->
  forall a g old ps v, lookup a M = Some (Cell g old) ->
  lookup a N = Some (Cell g (enc_expression ps v)) ->
  stored_terms (fst data) a ps -> stored_terms (fst (fst z)) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Beg Tail Len End At Done Course Walk.
  intros * Read Found (slot & tag & t & Addr & Stored & Rows).
  pose proof (expression_preserved _ _ _ Ready Ow Fit Earlier pre data site es z tau own h cmd K M c
    rho saved op F N d Beg Tail Len End At Done Course Walk a g old ps v slot Read Found) as Preserved.
  destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior x es z Tail pre (terms a) slot tag t Len Beg
    Preserved Addr Stored) as (Address & Table & _).
  exists slot,tag,t. exact (conj Address (conj Table Rows)).
Qed.

Definition wrap_item_at origin i init es z a own M n term ty f key d F w s poly gen ix amount more :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := (ix,amount)::more in let x := Linear.centered w (snd poly) in
  let P := expression_cells M d w s poly gen ps x in
  exists tau b pre y suffix out saved,
    let start := scan_item (terms (S d)) gen (List.length (enc_terms more)) (at_range a ty d b) (wrap_after a ty d b) in
    let J := range_stack env d b ret K in let last := at_host i tau own saved start J in
    let N := wide_pair b x x P in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out last,0) /\ client_at i last (tau,Running start J (State N (S (S b)))) /\
    S d < b /\ NativeCxxLogic.below b P /\ stored_terms (fst (fst y)) (S d) ps.

Definition wrap_item i init es z a own M n term ty f key d F w s poly amount :=
  exists origin, NativeUnrTableSingleReturn.clear_fields i init a origin /\
    wrap_item_at origin i init es z a own M n term ty f key d F w s poly 1 0 amount [].

Definition scalar_raised i init es z own M n F :=
  exists tau b err, NativeCxxLogic.only_allocation err /\
    past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b) (Thrown err).

Lemma centered_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre data site post tau own h M c a term ty n f key d F w s poly gen ix amount more
    ds limits G r St rho held mem op J,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := (ix,amount)::more in let L := expression_cells M d w s poly gen ps 0 in
  let cmd := finite_end env d ret in let first := at_host i tau own h cmd K in
  let y := (data,(A.outside false site first,0)) in let dest := at_host i rho held mem op J in
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  stored_terms (fst data) (S d) ps ->
  NativeCxxLogic.below d M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> fits_wide (snd poly) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scalar_raised i init es z own M n F \/ wrap_item_at pre i init es z a own M n term ty f key d F w s poly gen ix amount more.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Source Low Builder Ty Width Wide.
  destruct (expression_builder M a d ds limits G r St ty w s poly gen ps 0 Low Builder Ty) as [Model Read].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
  set (k := finite_store env d ret).
  destruct (scalar_report (replying (environment i) (table_reply i (turn (actual i)))) true L (S c) ty w s
    (snd poly) (NativeCxxLogic.below_later _ (S c) _ Small (Nat.le_succ_diag_r _)) Read Width Wide)
    as (b & result & Later & Good & Report).
  destruct (helper_synchronized i tau own h cmd K L c k b result a ds limits G r St 432 _
    Ow Fit Model At Later (begin_centered (actual i) M n a term ty f key d K w s poly gen ps c ret Wide)
    ltac:(vm_compute;reflexivity) Report) as (picks & live & gap & Walk & Through & Seen & _).
  destruct result as [answer|err].
  2: { right. left. exists picks,b,err. split;[exact Good|].
       destruct (client_prefix _ _ _ Walk data site post z dest Tail End) as (R & after & Split & Go & Rest).
       refine (advance_result i init es z picks own k K L b (Thrown err) _ _ _ _ [] dest End _ _).
       - exists (pre ++ gap),(R,(A.outside false site (response_point (actual i) picks own live k K (Thrown err) 0),0)),after,site,live.
         split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
         exact (conj Rest (conj eq_refl Seen)).
       - apply pass_drop. apply pass_drop. apply resting. }
  set (x := Linear.centered w (snd poly)).
  change (answer = RVal (V_wide x)) in Good. subst answer.
  pose proof (NativeKernelLinearSteps.centered_wide _ _ _ Width Wide) as Zfit.
  set (P := expression_cells M d w s poly gen ps x).
  destruct (expression_builder M a d ds limits G r St ty w s poly gen ps x Low Builder Ty) as [Next TypeAt].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Next) as [fs Get].
  assert (Old : lookup (S d) L = Some (Cell gen (enc_expression ps 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  pose proof (Small _ _ Old) as Bound.
  assert (Fresh : S d < b) by lia.
  assert (Below : NativeCxxLogic.below b P).
  { unfold P,expression_cells. do 2 (apply NativeCxxLogic.below_cons;[|lia]).
    exact (NativeCxxLogic.below_later d b M Low ltac:(lia)). }
  destruct (finite_scan_at (actual i) M n a term ty f key d K w s poly b ret x fs gen ps Fresh Below Zfit Get TypeAt)
    as [Found Step].
  set (N := wide_pair b x x P).
  set (code := scan_begin (terms (S d)) (List.length (enc_terms ps)) (at_range a ty d b) (wrap_after a ty d b)).
  set (U := range_stack env d b ret K).
  destruct (client_passage i picks own live (k (RVal (V_wide x))) K L b code U N (S (S b)) [] Seen Step)
    as (suffix & saved & Scan & Trace & Access).
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Scan) as Full.
  destruct (client_prefix _ _ _ Full data site post z dest Tail End) as (R & after & Split & Go & Rest).
  set (last := at_host i picks own saved code U).
  set (point := (R,(A.outside false site last,0))).
  assert (Len : es = (pre ++ (gap ++ suffix)) ++ after) by now rewrite Cut,Split,app_assoc.
  assert (Size : List.length pre + List.length (gap ++ suffix) <= List.length es)
    by (rewrite Cut,Split,!length_app;lia).
  assert (Physical : stored_terms (fst (fst point)) (S d) ps).
  { refine (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data site (gap ++ suffix) point
      tau own h cmd K L c picks saved code U N (S (S b)) Beg Go Size eq_refl At Access _ Full
      (S d) gen _ ps x Old Found Source).
    - eapply course_app;[exact (proj1 Through)|exact Trace].
  }
  assert (Map : map_at T_terms (enc_terms ps) gen (State N (S (S b))) (terms (S d))).
  { exists (enc_expression ps x). split;[exact Found|]. split;[now left|reflexivity]. }
  destruct (first_in_run i init es z Ready Ow Fit Earlier Prior (pre ++ (gap ++ suffix)) point after picks own
    saved U N (S (S b)) (S d) gen ix amount more (at_range a ty d b) (wrap_after a ty d b) rho held mem op J
    Len (routed_join _ _ _ _ _ Beg Go) Rest eq_refl End
    (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Access) Map Physical)
    as [Done|(before & y0 & tail & out & h0 & ScanFlow & Eq & Start & Rem & Here & Live & Table)].
  { now left. }
  right. right. exists picks,b,before,y0,tail,out,h0.
  split;[exact (through_join _ _ _ _ _ _ (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Full) ScanFlow)|].
  split;[exact Eq|]. split;[exact Start|]. split;[exact Rem|]. split;[exact Here|].
  exact (conj Live (conj Fresh (conj Below Table))).
Qed.

Lemma centered_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre data site post tau own h M c a term ty n f key d F w s poly amount
    ds limits G r St rho held mem op J,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := [(0,amount)] in let L := expression_cells M d w s poly 1 ps 0 in
  let cmd := finite_end env d ret in let first := at_host i tau own h cmd K in
  let y := (data,(A.outside false site first,0)) in let dest := at_host i rho held mem op J in
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  expression_source i init (List.length es) (fst data) (State L c) (at_cell (S d)) ps 0 ->
  NativeCxxLogic.below d M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> fits_wide (snd poly) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scalar_raised i init es z own M n F \/ wrap_item_at pre i init es z a own M n term ty f key d F w s poly 1 0 amount [].
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Source Low Builder Ty Width Wide.
  destruct (expression_table launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ Source)
    as (slot & tag & t & Addr & Stored & _ & _ & _ & Rows & _).
  exact (centered_rows i init es z Ready Ow Fit Earlier Prior pre data site post tau own h M c
    a term ty n f key d F w s poly 1 0 amount [] ds limits G r St rho held mem op J
    Cut Beg Tail End At ltac:(exists slot,tag,t;exact (conj Addr (conj Stored Rows))) Low Builder Ty Width Wide).
Qed.

Lemma finite_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own M term ty n f key d F w s poly route c amount rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  Syntax.int_ty_ok w s = true -> fits_wide (snd poly) ->
  coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (route = Some [] -> w <> 0 -> serve (actual i) c 0 term_need = None ->
   scalar_raised i init es z own M n F \/ wrap_item i init es z a own M n term ty f key d F w s poly amount).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Ty
    (_ & Low & ds & limits & G & St & t & Builder & _) Width Wide Exit.
  destruct route as [[|p ps]|];try solve [right;discriminate].
  destruct w as [|w];[right;intros _ Bad;contradiction|].
  unfold coefficient_exit,coefficient_exit_with in Exit. destruct (serve (actual i) c 0 term_need) as [err|] eqn:Paid.
  { right. intros _ _ Bad. discriminate. }
  destruct Exit as (pre & data & post & out & h & Cut & Start & Rem & Clear & At & Source).
  destruct (centered_in_run _ _ _ _ Ready Ow Fit Earlier Prior pre data out post tau own h M (S c)
    a term ty n f key d F (S w) s poly amount ds limits G _ St rho held mem op J
    Cut Start Rem End At Source Low Builder Ty Width Wide) as [Done|Next];[now left|right;intros].
  destruct Next as [Fail|Item];[now left|right]. exists pre. exact (conj Clear Item).
Qed.
From CppL Require Import NativeUnrTableScaleReturn NativeUnrTableBuildWrapRow NativeUnrTablePathGuard.
From CppL Require NativeUnrTableBuildWrapSums.

From CppL Require Import NativeUnrTableIterators.
Local Abbreviation row_iter q j := (RVal (VIter q j)).
Local Abbreviation range_loop := (NativeUnrSource.turns_over 123 125).

Definition cursor_body p g index count remaining (code : place -> prog control) ret :=
  let q := stamped g p in code (NativeUnrSource.row_at q index) (turn_cont q index count remaining code ret).

Lemma next_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g ps index remaining code ret rho held mem cmd J,
  let p := terms a in let q := stamped g p in let n := List.length (enc_terms ps) in
  let op := turn_cont q index n (S remaining) code ret CNext in
  let first := at_host i tau own h op K in let x := (data,(A.outside false site first,0)) in
  let run := cursor_body p g (S index) n remaining code ret in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op K (State M c)) ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst data) a ps -> S index < n ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre R suffix out,
    let start := at_host i tau own h run K in let y := (R,(A.outside false out start,0)) in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running run K (State M c)) /\
    (forall f rows, stored_terms (fst data) f rows -> stored_terms (fst R) f rows).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Map Source Valid.
  set (next := fun it => range_loop (S remaining) it (row_iter q n) code ret).
  destruct (terms_cursor_from _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    a g ps index 125 next rho held mem cmd J Cut Beg Tail End At Map Source
    (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r _) Valid) (or_intror eq_refl))
    as [Done|(before & r & suffix & out & NextFlow & Split & Before & Keep & Seen & Saved)];[now left|].
  set (resume := fun x => (match x with RLoc l => code l | _ => fault Control end)
    (turn_cont q (S index) n remaining code ret)).
  assert (Eq : next (iterator_reply 125 q index) = Invoke 123 [row_iter q (S index)] resume).
  { unfold next. change (range_loop (S remaining) (row_iter q (S index)) (row_iter q n) code ret = Invoke 123 [row_iter q (S index)] resume).
    cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot].
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Valid)). reflexivity. }
  change (es = before ++ suffix) in Split.
  unfold q,p in Eq. rewrite Eq in Before,Keep,Seen.
  destruct (terms_cursor_from _ _ _ _ Ready Ow Fit Earlier Prior before r out suffix tau own h K M c
    a g ps (S index) 123 resume rho held mem cmd J Split Before Keep End Seen Map
    (Saved _ _ Source) Valid (or_introl eq_refl))
    as [Done|(pre & R & rest & last & ReadFlow & Length & Start & Path & AtItem & Preserved)];[now left|].
  right. exists pre,R,rest,last. split;[exact (through_join _ _ _ _ _ _ NextFlow ReadFlow)|].
  split;[exact Length|]. split;[exact Start|]. split;[exact Path|]. split;[exact AtItem|].
  intros f rows Stored. exact (Preserved _ _ (Saved _ _ Stored)).
Qed.

Lemma one_return : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g ix v code ret ctl rho held mem cmd J,
  let ps := [(ix,v)] in let p := terms a in
  let op := turn_cont (stamped g p) 0 1 0 code ret ctl in
  let first := at_host i tau own h op K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op K (State M c)) ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst data) a ps ->
  (ctl = CNext \/ exists u, ctl = CReturn u) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out,
    let start := at_host i tau own h (ret ctl) K in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (ret ctl) K (State M c)) /\
    stored_terms (fst (fst y)) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Map Source [->|[ans ->]].
  2: { right. exists prefix,x,post,site. exact (conj Cut (conj Beg (conj Tail (conj eq_refl (conj At Source))))). }
  set (next := fun it => NativeUnrSource.turns_over 123 125 0 it (RVal (VIter (stamped g p) 1)) code ret).
  destruct (terms_cursor _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    a g ps 0 125 next rho held mem cmd J Cut Beg Tail End At Map Source (Nat.lt_0_succ _) (or_intror eq_refl))
    as [Done|(before & r & suffix & out & Split & Before & Keep & Seen & Saved)];[now left|].
  right. exists before,(r,(A.outside false out (at_host i tau own h (ret CNext) K),0)),suffix,out.
  exact (conj Split (conj Before (conj Keep (conj eq_refl (conj Seen (Saved _ _ Source)))))).
Qed.

Lemma follow_expressions_from : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c cmd op J N d cost dest,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State M c)) ->
  passage (actual i) cost (Running cmd K (State M c)) (Running op J (State N d)) ->
  exists pre R suffix saved,
    let target := at_host i tau own saved op J in
    let y := (R,(A.outside false site target,0)) in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i target (tau,Running op J (State N d)) /\
    forall a g old ps v, lookup a M = Some (Cell g old) -> lookup a N = Some (Cell g (enc_expression ps v)) ->
      stored_terms (fst data) a ps -> stored_terms (fst R) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Steps.
  destruct (client_passage _ _ _ _ _ _ _ _ _ _ _ _ _ At Steps)
    as (gap & live & Walk & Course & Seen).
  destruct (client_prefix _ _ _ Walk data site post z dest Tail End) as (R & after & Split & Go & Rest).
  exists (prefix ++ gap),R,after,live.
  split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)|].
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
  split;[exact Rest|]. split;[exact Seen|].
  intros * Old New Table.
  exact (carried_terms _ _ _ Ready Ow Fit Earlier Prior prefix data site gap _ tau own h cmd K M c
    tau live op J N d Beg Go ltac:(rewrite Cut,Split,!length_app;lia) eq_refl At Seen Course Walk
    a g old ps v Old New Table).
Qed.

Lemma follow_expressions : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c cmd op J N d cost dest,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State M c)) ->
  passage (actual i) cost (Running cmd K (State M c)) (Running op J (State N d)) ->
  exists pre R suffix saved,
    let target := at_host i tau own saved op J in
    let y := (R,(A.outside false site target,0)) in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i target (tau,Running op J (State N d)) /\
    forall a g old ps v, lookup a M = Some (Cell g old) -> lookup a N = Some (Cell g (enc_expression ps v)) ->
      stored_terms (fst data) a ps -> stored_terms (fst R) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Steps.
  destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    cmd op J N d cost dest Cut Beg Tail End At Steps) as (pre & R & suffix & saved & _ & Run).
  now exists pre,R,suffix,saved.
Qed.

Lemma follow_terms_from : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g old ps v cmd op J N d cost dest,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State M c)) ->
  lookup a M = Some (Cell g old) -> lookup a N = Some (Cell g (enc_expression ps v)) ->
  stored_terms (fst data) a ps ->
  passage (actual i) cost (Running cmd K (State M c)) (Running op J (State N d)) ->
  exists pre R suffix saved,
    let target := at_host i tau own saved op J in
    let y := (R,(A.outside false site target,0)) in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i target (tau,Running op J (State N d)) /\ stored_terms (fst R) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old New Table Steps.
  destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    cmd op J N d cost dest Cut Beg Tail End At Steps) as (pre & R & suffix & saved & Flow & Eq & First & Last & Live & Keep).
  exists pre,R,suffix,saved. split;[exact Flow|]. split;[exact Eq|]. split;[exact First|]. split;[exact Last|].
  exact (conj Live (Keep a g old ps v Old New Table)).
Qed.

Lemma follow_terms : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g old ps v cmd op J N d cost dest,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State M c)) ->
  lookup a M = Some (Cell g old) -> lookup a N = Some (Cell g (enc_expression ps v)) ->
  stored_terms (fst data) a ps ->
  passage (actual i) cost (Running cmd K (State M c)) (Running op J (State N d)) ->
  exists pre R suffix saved,
    let target := at_host i tau own saved op J in
    let y := (R,(A.outside false site target,0)) in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i target (tau,Running op J (State N d)) /\ stored_terms (fst R) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old New Table Steps.
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    a g old ps v cmd op J N d cost dest Cut Beg Tail End At Old New Table Steps)
    as (pre & R & suffix & saved & _ & Run).
  now exists pre,R,suffix,saved.
Qed.

Definition wrap_returned_at origin i init es z (a : nat) own M n term ty f key d F w s poly gen ps :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let x := Linear.centered w (snd poly) in
  let P := expression_cells M d w s poly gen ps x in
  exists tau b lo hi pre data site suffix saved,
    let start := finite_ready env d b ret in let J := Automatic b :: K in
    let target := at_host i tau own saved start J in
    let y := (data,(A.outside false site target,0)) in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i target (tau,Running start J (State (range_cells P b lo hi) (S b))) /\
    b > S d /\ fits_wide lo /\ fits_wide hi /\ stored_terms (fst data) (S d) ps.

Definition wrap_returned i init es z a own M n term ty f key d F w s poly amount :=
  exists origin, NativeUnrTableSingleReturn.clear_fields i init a origin /\
    wrap_returned_at origin i init es z a own M n term ty f key d F w s poly 1 [(0,amount)].

Lemma range_rows_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a d ty b tau own H P gen ps x ds limits G r St rho held mem op J,
  let q := at_cell (S d) in let p := terms (S d) in
  let code := wrap_body a q ty b in let leave := wrap_next a q ty b in
  let count := List.length (enc_terms ps) in let dest := at_host i rho held mem op J in
  calling (snd z) = Some dest -> a < d -> S d < b -> NativeCxxLogic.below b P ->
  NativeKernelLinear.builder_at P a ds limits G r St ->
  lookup (S d) P = Some (Cell gen (enc_expression ps x)) ->
  every (fun pair => fst pair < List.length (Linear.svars St)) ps -> rows_fit ps ->
  forall remaining index lo hi c pre data site post h,
  let N := wide_pair b lo hi P in let start := cursor_body p gen index count remaining code leave in
  let first := at_host i tau own h start H in let y := (data,(A.outside false site first,0)) in
  S index + remaining = count -> S (S b) <= c ->
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  client_at i first (tau,Running start H (State N c)) -> stored_terms (fst data) (S d) ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists before u rest last live l v d1 ctl,
    let target := at_host i tau own live (leave ctl) H in
    let pt := (u,(A.outside false last target,0)) in
    only_reads i init pre before /\
    es = before ++ rest /\ runs (initial i init) before pt /\ runs pt rest z /\
    client_at i target (tau,Running (leave ctl) H (State (wide_pair b l v P) d1)) /\
    S (S b) <= d1 /\ row_outcome ctl l v /\ stored_terms (fst u) (S d) ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Fresh Below Model Field Indices FitRows.
  set (slot := stamped gen p).
  assert (Length : count = List.length ps) by (unfold count,enc_terms;now rewrite length_map).
  assert (Get : forall lo hi, lookup (S d) (wide_pair b lo hi P) = Some (Cell gen (enc_expression ps x))).
  { intros. unfold wide_pair. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Mapped : forall lo hi c, map_at T_terms (enc_terms ps) gen (State (wide_pair b lo hi P) c) p).
  { intros. exists (enc_expression ps x). split;[apply Get|]. split;[now left|reflexivity]. }
  induction remaining as [remaining IH] using lt_wf_ind.
  intros index lo hi c pre data site post h N start first y Size Time Cut Beg Tail At Table.
  destruct (nth_error ps index) as [[ix amount]|] eqn:Pos.
  2: { apply nth_error_None in Pos. lia. }
  pose proof (every_nth _ _ _ _ _ Indices Pos) as Index.
  pose proof (proj2 (every_nth _ _ _ _ _ FitRows Pos)) as FitV.
  set (donor := NativeUnrSource.row_at slot index).
  set (cont := turn_cont slot index count remaining code leave).
  assert (Kept : NativeKernelLinear.builder_at N a ds limits G r St).
  { unfold N,wide_pair. apply builder_above;[apply builder_above;[exact Model|lia]|lia]. }
  pose proof (map_row _ _ _ _ _ index _ _ (Mapped lo hi c) (NativeKernelLinear.nth_terms _ _ _ Pos)) as Pair.
  destruct (bound_at_row (actual i) N b a q ty donor ix amount c cont H ds limits G _ St Kept Pair Index)
    as (ptr & width & sign & Fetch & OK & _ & Enter).
  pose proof (NativeCxxLogic.fetch_member N donor F_second _ (V_wide amount) Pair eq_refl) as Coeff.
  destruct (bounds_step (actual i) P b a q ty donor ptr c cont H lo hi width sign amount
    Below Time Coeff Fetch FitV OK) as (d1 & l & v & ctl & Next & Result & Leave).
  set (N1 := wide_pair b l v P).
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior pre data site post tau own h H N c (S d)
    gen _ ps x start (cont ctl) H N1 d1 [] dest Cut Beg Tail End At (Get lo hi)
    (Get l v) Table (passage_join _ [] _ _ [] _ Enter Leave))
    as (prefix & r0 & suffix & live & Flow & Split & Start & Rem & Seen & Held).
  destruct ctl as [| | |answer];try contradiction.
  2: { right. exists prefix,r0,suffix,site,live,l,v,d1,(CReturn answer). split;[exact Flow|].
       split;[exact Split|]. split;[exact Start|]. split;[exact Rem|]. split;[exact Seen|].
       exact (conj (Nat.le_trans _ _ _ Time Next) (conj Result Held)). }
  destruct remaining as [|m].
  - set (k := fun it => range_loop 0 it (row_iter slot count) code leave).
    destruct (terms_cursor_from _ _ _ _ Ready Ow Fit Earlier Prior prefix r0 site suffix tau own live H N1 d1
      (S d) gen ps index 125 k rho held mem op J Split Start Rem End Seen (Mapped l v d1) Held
      ltac:(lia) (or_intror eq_refl))
      as [Done|(before & u & rest & last & Move & Eq & Head & Run & Back & Stored)];[now left|].
    assert (Finish : k (iterator_reply 125 slot index) = leave CNext).
    { change (range_loop 0 (row_iter slot (S index)) (row_iter slot count) code leave = leave CNext).
      replace count with (S index) by lia.
      cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot]. now rewrite Nat.eqb_refl. }
    unfold slot,p in Finish. rewrite Finish in Head,Run,Back.
    right. exists before,u,rest,last,live,l,v,d1,CNext. split;[exact (through_join _ _ _ _ _ _ Flow Move)|].
    split;[exact Eq|]. split;[exact Head|]. split;[exact Run|]. split;[exact Back|].
    exact (conj (Nat.le_trans _ _ _ Time Next) (conj Result (Stored _ _ Held))).
  - destruct (next_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix r0 site suffix tau own live H N1 d1
      (S d) gen ps index m code leave rho held mem op J Split Start Rem End Seen (Mapped l v d1) Held ltac:(lia))
      as [Done|(before & u & rest & last & Move & Eq & Head & Run & Back & Stored)];[now left|].
    destruct (IH m (Nat.lt_succ_diag_r _) (S index) l v d1 before u last rest live ltac:(lia)
      (Nat.le_trans _ _ _ Time Next) Eq Head Run Back (Stored _ _ Held))
      as [Done|(before' & u' & post' & last' & h' & l' & v' & c' & ctl' & RestFlow & Final)];[now left|].
    right. exists before',u',post',last',h',l',v',c',ctl'.
    exact (conj (through_join _ _ _ _ _ _ Flow (through_join _ _ _ _ _ _ Move RestFlow)) Final).
Qed.

Lemma wrap_rows_in_run : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly gen ix amount more rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  a < d -> NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> w <> 0 ->
  rows_fit ((ix,amount)::more) -> (exists ds limits G St,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    every (fun pair => fst pair < List.length (Linear.svars St)) ((ix,amount)::more)) ->
  wrap_item_at origin i init es z a own M n term ty f key d F w s poly gen ix amount more ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_returned_at origin i init es z a own M n term ty f key d F w s poly gen ((ix,amount)::more).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Width Nonzero FitRows
    (ds & limits & G & St & Builder & Index)
    (tau & b & pre & [data node] & post & out & h & From & Cut & Beg & Tail & Here & At & Fresh & Below & Table).
  cbn [snd] in Here. subst node.
  set (env := prepared_env a term ty n f key) in *.
  set (K := expression_stack d F) in *.
  set (ret := after_range env (prepared_exit n) d) in *.
  set (ps := (ix,amount)::more) in *.
  set (x := Linear.centered w (snd poly)) in *.
  set (P := expression_cells M d w s poly gen ps x) in *.
  set (N := wide_pair b x x P) in *.
  set (q := at_cell (S d)).
  set (leave := wrap_after a ty d b).
  set (H := range_stack env d b ret K).
  set (dest := at_host i rho held mem op J).
  destruct (expression_builder M a d ds limits G _ St ty w s poly gen ps x Small Builder Ty)
    as [Model Read].
  destruct (range_rows_in_run i init es z Ready Ow Fit Earlier Prior a d ty b tau own H P gen ps x
    ds limits G _ St rho held mem op J End Low Fresh Below Model (NativeCxxHeapLogic.lookup_cons_eq _ _ _)
    Index FitRows (List.length (enc_terms more)) 0 x x (S (S b)) pre data out post h
    eq_refl (le_n _) Cut Beg Tail At Table)
    as [Done|(before & u & rest & last & live & lo & hi & d1 & ctl & Loop & Parts & Head & Run & Back & Next & Result & Stored)].
  { now left. }
  set (N1 := wide_pair b lo hi P) in *.
  pose proof (NativeKernelLinearConstraints.type_machine _ _ Width Nonzero) as Machine.
  assert (Get : lookup (S d) N1 = Some (Cell gen (enc_expression ps x))).
  { unfold N1,wide_pair. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (wrap_tail_returns (actual i) P b a q ty w s lo hi d1 (finite_result env d ret) K ctl
    Below Next Result Read Machine) as (b1 & l & v & Time & L & V & Done).
  assert (Last : lookup (S d) (range_cells P b1 l v) = Some (Cell gen (enc_expression ps x))).
  { unfold range_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by (lia).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior before u last rest tau own live H N1 d1 (S d)
    gen _ ps x (leave ctl) (finite_ready env d b1 ret) (Automatic b1::K) (range_cells P b1 l v) (S b1)
    [] dest Parts Head Run End Back Get Last Stored
    (passage_join _ [] _ _ [] _ Done (finite_binds _ _ _ _ _ _ _ _ _)))
    as (old & result & trail & saved & Leave & Eq & Before & After & AtEnd & Origin).
  right. exists tau,b1,l,v,old,result,last,trail,saved.
  split;[exact (through_join _ _ _ _ _ _ From (through_join _ _ _ _ _ _ Loop Leave))|].
  split;[exact Eq|]. split;[exact Before|]. split;[exact After|]. split;[exact AtEnd|].
  split;[lia|]. exact (conj L (conj V Origin)).
Qed.

Lemma wrap_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  a < d -> NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> w <> 0 -> fits_wide amount -> registered_factor a M ->
  wrap_item i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_returned i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Width Nonzero FitV
    (ds & limits & G & St & Builder & Index) (origin & Clear & Entry).
  destruct (wrap_rows_in_run origin i init es z Ready Ow Fit Earlier Prior a own M n term ty f key d F w s poly
    1 0 amount [] rho held mem op J End Low Small Ty Width Nonzero ltac:(split;[split;[unfold fits_index;cbn;lia|exact FitV]|exact I])
    ltac:(exists ds,limits,G,St;exact (conj Builder (conj Index I))) Entry) as [Done|After];[now left|right].
  exists origin. exact (conj Clear After).
Qed.

Definition single_caller i init es z state a own M n F w poly route c amount :=
  serve (actual i) c 0 term_need = None /\
  ((route = None \/ (route = Some [] /\ w = 0)) ->
  (cache_write i init es z state a /\ fetch M (cache_field a) <> Some (map_value T_values [])) \/
    caller_read i init es z a own n F M [(0,amount)] (factor_constant poly w route)).

Lemma single_to_caller : forall i init es z state a tau own M n term ty f key d F w s poly route c amount dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount ->
  single_caller i init es z state a own M n F w poly route c amount.
Proof.
  intros * End Frame _ Exit.
  unfold cache_exit in Exit. destruct (serve (actual i) c 0 term_need) as [err|] eqn:Cost.
  - contradiction.
  - split;[exact Cost|]. intros [->|[-> ->]];
      exact (save_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Exit).
Qed.

Definition raised_to_caller i init es z a own M n F :=
  exists tau c err, NativeCxxLogic.only_allocation err /\
    past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M c) (Thrown err) /\
    value_released i init es z a own n F M tau M c (Thrown err).

Lemma release_scalar : forall i init es z a own M n F d key w s dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  scalar_raised i init es z own M n F -> raised_to_caller i init es z a own M n F.
Proof.
  intros * End Frame (_ & _ & ds & limits & G & St & t & Builder & _) (tau & c & err & Kind & Past).
  exists tau,c,err. split;[exact Kind|]. split;[exact Past|].
  exact (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame
    (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)
    (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder) Past).
Qed.

Definition cache_payment_at (escape : (nat -> bool) -> NativeCxxLogic.heap -> nat ->
    list NativeUnrMachine.frame -> Prop)
    (finish : (nat -> bool) -> NativeCxxLogic.heap -> nat ->
    list NativeUnrMachine.frame -> nat -> Normalize.poly -> option (list place) -> nat -> Z -> Prop)
    i init es z state a
    (wrap : (nat -> bool) -> NativeCxxLogic.heap -> nat -> place -> place -> nat -> nat -> nat ->
      list NativeUnrMachine.frame -> nat -> bool -> Normalize.poly -> Z -> Prop)
    tau own U n term ty f key d F w s poly b cf route (res : ending rv) :=
  let ret := fun v => prepared_exit n (CReturn v) in
    (res = Normal (NativeUnrTablePathFind.as_index 0) /\ save_input a d key U w s /\
     factor_charge (escape own U n F) i init es z own U n a term ty f key d F w s poly b cf route
       (fun picks clock => let amount := operand_amount route w cf in
          coefficient_exit i init es z picks own U n a term ty f key d F w s poly route clock amount /\
          cache_exit i init es z state picks own U n a term ty f key d F w s poly route clock amount /\
          finish own U n F w poly route clock amount /\
          (route = Some [] -> w <> 0 -> serve (actual i) clock 0 term_need = None ->
           escape own U n F \/ wrap own U n term ty f key d F w s poly amount)) \/
     (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err /\
       past_result i init es z tau own ret F (State U (after err (S b))) (rejected_answer (actual i) b err)) \/
     exists e, res = Thrown e /\ past_result i init es z tau own ret F (State U b) (Thrown e)).

Definition cache_payment_by finish i init es z state a wrap tau own U n term ty f key d F w s poly b cf route :=
  exists res, cache_payment_at (scalar_raised i init es z) finish i init es z state a wrap tau own U n term ty f key d F w s poly b cf route res.
Definition cache_payment_with := cache_payment_by (fun _ _ _ _ _ _ _ _ _ => True).
Definition cache_payment i init es z state a :=
  cache_payment_with i init es z state a (wrap_item i init es z a).

Definition cache_after_index escape finish i init es z state a wrap tau own k K ty w s parts res :=
  exists term n f key d M cf ms v F U b,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    let route := first_route poly d in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinearMembers.moved a M U /\
    cache_payment_at escape (finish term ty f key d) i init es z state a wrap tau own U n term ty f key d F w s poly b cf route res.
Definition cache_selection_at escape finish i init es z state a wrap tau own k K ty w s parts :=
  branch w s parts <> Direct \/ exists res, cache_after_index escape finish i init es z state a wrap tau own k K ty w s parts res.

Definition cache_selection_by finish i init es z :=
  cache_selection_at (scalar_raised i init es z) (fun _ _ _ _ _ => finish) i init es z.
Definition cache_selection_with := cache_selection_by (fun _ _ _ _ _ _ _ _ _ => True).
Definition cache_selection i init es z state a :=
  cache_selection_with i init es z state a (wrap_item i init es z a).

From CppL Require NativeUnrTablePathBorrow NativeUnrTablePathState NativeKernelLinearValueModel.

Definition next_factor_by (keep : list event -> Prop) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in
  let cmd := NativeUnrTablePathBorrow.borrow_call a ty (NativeUnrTablePathState.factor_slot p) k in
  let L := expression_cells M d w s poly g rows 0 in
  exists pre data site tau h suffix fs cf,
    let start := at_host i tau own h cmd K in let y := (data,(A.outside false site start,0)) in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running cmd K (State L c)) /\
    (stored_terms (fst data) (S d) rows /\ keep pre) /\
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    fetch L p = Some (NativeKernelLinear.enc_monomial (fs,cf)) /\
    fetch L ty = Some (type_value w s) /\
    gathered_at prefix_rows a L w s poly j rows.

Definition next_factor := next_factor_by (fun _ => True).

Lemma next_factor_keep : forall (P Q : list event -> Prop) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c,
  (forall pre, P pre -> Q pre) ->
  next_factor_by P prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  next_factor_by Q prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros * Step (pre & data & site & tau & h & suffix & fs & cf & Cut & Start & Rem & At & [Terms Known] & Rest).
  exists pre,data,site,tau,h,suffix,fs,cf.
  exact (conj Cut (conj Start (conj Rem (conj At (conj (conj Terms (Step pre Known)) Rest))))).
Qed.

Lemma next_factor_plain : forall (P : list event -> Prop) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c,
  next_factor_by P prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof. intros. eapply next_factor_keep;[|eassumption];intros;exact I. Qed.

Arguments next_factor_plain {P prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c} _.

Lemma next_factor_in_run : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n F w s poly j g rows term ty f key d tail c pre data site tau h suffix dest fs cf,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let p := NativeUnrTablePathValue.item_at d 0 j in
  let cmd := after_operand env (prepared_exit n) d w (Some (p::tail)) CNext in
  let L := expression_cells M d w s poly g rows 0 in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  calling (snd z) = Some dest -> es = pre ++ suffix ->
  runs (initial i init) pre x -> runs x suffix z ->
  client_at i first (tau,Running cmd K (State L c)) ->
  NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) ->
  (exists t, Normalize.read w s t = poly) ->
  nth_error (fst poly) j = Some (fs,cf) ->
  gathered_at prefix_rows a M w s poly j rows -> stored_terms (fst data) (S d) rows ->
  forall keep : list event -> Prop, (forall later, only_reads i init pre later -> keep later) ->
  next_factor_by keep prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Cut Beg Rem At Small Ty [t Read] Pos
    (ds & limits & G & St & ts & Builder & Paid & Room & Progress) Terms keep Kept.
  destruct (expression_builder M a d ds limits G _ St ty w s poly g rows 0 Small Builder Ty)
    as [Model TypeAt].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
  assert (Look : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w s poly))).
  { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Look Pos) as Item.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)).
  set (call := NativeUnrTablePathBorrow.borrow_call a ty (NativeUnrTablePathState.factor_slot p) k).
  assert (Go : passage (actual i) [] (Running cmd K (State L c)) (Running call K (State L c))).
  { exact (NativeUnrTablePathValue.loop_variable_call (actual i) a ty term (at_cell (S n))
      (at_cell f) (at_cell key) (at_cell d) (at_cell (S d)) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (polynomial_type env)
      subtract_kind None (term_step (Nat.eqb w 0)) p tail
      (after_terms env (prepared_exit n) d (Nat.eqb w 0)) K L c fs cf fields Get Item). }
  assert (Here : lookup (S d) L = Some (Cell g (enc_expression rows 0)))
    by apply NativeCxxHeapLogic.lookup_cons_eq.
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior pre data site suffix tau own h K L c
    (S d) g _ rows 0 cmd call K L c [] dest Cut Beg Rem End At Here Here Terms Go)
    as (front & R & rest & live & Flow & Split & Start & More & Now & Held).
  exists front,R,site,tau,live,rest,fs,cf.
  split;[exact Split|]. split;[exact Start|]. split;[exact More|]. split;[exact Now|].
  split;[exact (conj Held (Kept _ Flow))|]. split;[exact Pos|]. split.
  { apply (NativeKernelLinearValueModel.read_monomial w s t fs cf).
    rewrite Read. exact (nth_error_In _ _ Pos). }
  split;[exact Item|]. split;[exact TypeAt|]. exists ds,limits,G,St,ts.
  exact (conj Model (conj Paid (conj Room Progress))).
Qed.

From CppL Require NativeUnrTablePathProduct NativeUnrTableVariableRender NativeKernelTrees.
From CppL Require Import NativeUnrTablePathBorrow.

Lemma factor_render_quiet : forall i tau own h k K M c a ty q w s parts ds limits G r St,
  let cmd := borrow_call a ty q k in let first := at_host i tau own h cmd K in
  client_at i first (tau,Running cmd K (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (NativeUnrTablePathProduct.factor_vector parts) ->
  root q <> a -> NativeCxxValue.path q <> [] ->
  exists L tail ret events saved,
    let P := memory (frame_at a L c true) in let J := division_stack c k K in
    let arg := borrowed ty q in let op := call_render ty q ret in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    variable_key a arg c (SSeq find_stmt tail) = op /\
    a < c /\ took_level a M (S r) L /\ NativeKernelLinear.level_at L a r /\
    NativeKernelLinear.builder_at P a ds limits G r St /\
    fetch P ty = Some (type_value w s) /\ fetch P q = Some (NativeUnrTablePathProduct.factor_vector parts) /\
    requests events = [] /\ host_walk first events (at_host i tau own saved op J) /\
    client_at i (at_host i tau own saved op J) (tau,Running op J (State P (S (S c)))) /\
    forall pi, course drawing reply event count (stepping i) pi
      (tau,Running cmd K (State M c)) events (tau,Running op J (State P (S (S c)))).
Proof.
  intros * At Model Ty Away Get Other Path.
  destruct variable_method_site as [rest Site]. destruct (find_stmt_site _ Site) as (tail & ->).
  destruct (NativeUnrTablePathProduct.factors_entry a ty q k K M c w s parts _ Site Ty) as (read & Start & Bind).
  destruct (Start i tau own h At) as (es & saved & NoCost & Walk & Steps & Seen).
  assert (Free : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q);[contradiction|apply andb_false_r]. }
  destruct (fresh_peek i tau own saved q read (Caller k :: K) (State M c) _ Get Free Seen)
    as (Step & Active & More).
  rewrite Bind in Step,Active,More.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Fuel & _ & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Earlier : a < c) by exact (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low).
  assert (Small : (Z.of_nat (S r) < 4294967296)%Z) by (change (S r <= 4096) in Bound;lia).
  assert (Charge : exists L, took_level a M (S r) L).
  { eapply NativeKernelLinearRanges.assign_fetched with (v := V_index (S r)).
    - repeat constructor.
    - eapply NativeCxxLogic.fetch_member;[exact Fuel|reflexivity]. }
  destruct Charge as [L Debit].
  destruct (scope_at a M c (S r) L (borrowed ty q) (SSeq find_stmt tail) (Caller k :: K)
    Earlier Small Fuel Debit) as (body & Scope & ->).
  destruct (begin_variable a (borrowed ty q) c (SSeq find_stmt tail)) as [ret Call].
  rewrite Call in Scope.
  destruct (Scope i tau own saved Active) as (fs & after & NoFee & Enter & Into & View).
  assert (Keep : forall p v, root p <> a -> fetch M p = Some v ->
    fetch (memory (frame_at a L c true)) p = Some v).
  { intros * Apart Source. cbn [frame_at born memory next]. rewrite NativeCxxLogic.fetch_there.
    - unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Debit Apart).
    - pose proof (NativeCxxLogic.fetch_root _ _ _ _ Source Low). lia. }
  exists L,tail,ret,(es ++ Action Access :: fs),after.
  split;[exact Site|]. split;[exact Call|]. split;[exact Earlier|]. split;[exact Debit|].
  split;[exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Debit))|].
  split;[exact (NativeUnrTableBuildPrefix.builder_scope _ _ _ _ _ _ _ c _ Model ltac:(lia) Debit)|].
  split;[exact (Keep _ _ Away Ty)|]. split;[exact (Keep _ _ Other Get)|].
  split.
  { unfold requests in *. rewrite flat_map_app,NoCost. exact NoFee. }
  split;[eapply NativeUnrTableArguments.walks_together;[exact Walk|econstructor;[exact More|exact Enter]]|].
  split;[exact View|]. intro pi. eapply course_app;[exact (Steps pi)|].
  econstructor;[exact (Step _)|exact (Into pi)].
Qed.

Lemma factor_render : forall i tau own h k K M c a ty q w s parts ds limits G r St,
  let cmd := borrow_call a ty q k in let first := at_host i tau own h cmd K in
  client_at i first (tau,Running cmd K (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (NativeUnrTablePathProduct.factor_vector parts) ->
  root q <> a -> NativeCxxValue.path q <> [] ->
  exists L tail ret events saved,
    let P := memory (frame_at a L c true) in let J := division_stack c k K in
    let arg := borrowed ty q in let op := call_render ty q ret in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    variable_key a arg c (SSeq find_stmt tail) = op /\
    a < c /\ took_level a M (S r) L /\ NativeKernelLinear.level_at L a r /\
    NativeKernelLinear.builder_at P a ds limits G r St /\
    fetch P ty = Some (type_value w s) /\ fetch P q = Some (NativeUnrTablePathProduct.factor_vector parts) /\
    host_walk first events (at_host i tau own saved op J) /\
    client_at i (at_host i tau own saved op J) (tau,Running op J (State P (S (S c)))) /\
    forall pi, course drawing reply event count (stepping i) pi
      (tau,Running cmd K (State M c)) events (tau,Running op J (State P (S (S c)))).
Proof.
  intros * At Model Ty Away Get Other Path.
  destruct (factor_render_quiet i tau own h k K M c a ty q w s parts ds limits G r St At Model Ty Away Get Other Path)
    as (L & tail & ret & events & saved & Site & Call & Old & Debit & Level & Scope & TypeHere & Read & _ & Run).
  exists L,tail,ret,events,saved.
  exact (conj Site (conj Call (conj Old (conj Debit (conj Level (conj Scope (conj TypeHere (conj Read Run)))))))).
Qed.

Definition reached_key_by (keep : list event -> Prop) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists pre data site tau h suffix fs cf P b rest ds limits G St ts,
    let u := Normalize.rfactors w s fs in
    let cmd := find_call a b (found_after a arg c rest w s u b) in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    let start := at_host i tau own h cmd frames in let y := (data,(A.outside false site start,0)) in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running cmd frames (State N (S b))) /\
    (stored_terms (fst data) (S d) rows /\ keep pre) /\
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows.

Definition reached_key := reached_key_by (fun _ => True).

(* The same borrowed-key path is used by the first recursive operand
   and by the factor loop. The guest stack, heap and choice stream
   advance together all the way to find. *)
Lemma factor_key : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest pre data site suffix tau own h k K L c a ty q w s fs ds limits G r St,
  let cmd := borrow_call a ty q k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  calling (snd z) = Some dest -> es = pre ++ suffix -> runs (initial i init) pre x -> runs x suffix z ->
  client_at i first (tau,Running cmd K (State L c)) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fetch L ty = Some (type_value w s) -> root ty <> a ->
  fetch L q = Some (NativeUnrTablePathProduct.factor_vector fs) ->
  root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> fs <> [] -> fits_size (List.length fs) ->
  every NativeKernelTrees.term_fits fs ->
  exists frontier D later picks live P b rest,
    let u := Normalize.rfactors w s fs in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    let op := find_call a b (found_after a (borrowed ty q) c rest w s u b) in
    let F := Automatic b :: division_stack c k K in
    let last := at_host i picks own live op F in let y := (D,(A.outside false site last,0)) in
    suffix = frontier ++ later /\ runs x frontier y /\ runs y later z /\
    client_at i last (picks,Running op F (State N (S b))) /\
    host_walk first frontier last /\
    course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
      (tau,Running cmd K (State L c)) frontier (picks,Running op F (State N (S b))) /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\ a < c /\ S (S c) <= b /\
    took_level a L (S r) P /\ NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Cut Beg Rem At Builder Ty Away Arg Other Path Valid Nonempty Size Good.
  destruct (factor_render i tau own h k K L c a ty q w s fs ds limits G r St At Builder Ty Away Arg
    Other Path)
    as (P & rest & ret & front & before & Site & Call & Old & Debit & Level & Scoped & Get & Facts & Enter & View & Open).
  set (R := memory (frame_at a P c true)) in *.
  set (J := division_stack c k K) in *.
  destruct (NativeUnrTableVariableRender.render_path i tau own before ret J R (S (S c))
    ty q w s fs a ds limits G r St Ow Fit View Scoped Get Facts Valid Nonempty Size Good)
    as (events & picks & held & b & result & _ & Run & Through & Back & Later & _ & Post).
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Enter _ _ Run) as Walk.
  destruct result as [answer|err].
  2: { destruct (client_prefix _ _ _ Walk data site suffix z dest Rem End) as (D & after & Split & Go & Rest).
       exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier (pre ++ (front ++ events))
         _ after z site picks own held J (State R b) err dest _ (routed_join _ _ _ _ _ Beg Go)
         Rest eq_refl Back End Post).
       rewrite Cut,Split,!length_app. lia. }
  destruct Post as [-> Key].
  set (u := Normalize.rfactors w s fs) in *.
  set (arg := borrowed ty q) in *.
  destruct (resolve_key a arg c rest w s u b ret Call) as [search Resume].
  pose proof (found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as Search. subst search.
  set (after := found_after a arg c rest w s u b).
  destruct (install_key a ty w s u R b ret after J Resume Get i picks own held Back)
    as (more & live & _ & Into & Steps & Seen).
  set (N := (b,Cell 0 (enc_typed w s u)) :: R).
  pose proof (running_below _ _ _ _ _ _ _ _ Back) as Below.
  assert (Fresh : NativeCxxLogic.extends R N).
  { unfold N. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Below|apply le_n]. }
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Into) as Full.
  destruct (client_prefix _ _ _ Full data site suffix z dest Rem End) as (D & later & Split & Go & Rest).
  exists ((front ++ events) ++ more),D,later,picks,live,P,b,rest.
  split;[exact Split|]. split;[exact Go|]. split;[exact Rest|]. split;[exact Seen|]. split;[exact Full|].
  split.
  - eapply course_app;[|exact (Steps _)]. eapply course_app;[exact (Open _)|exact (proj1 Through)].
  - split;[exact Site|]. split;[exact Old|]. split;[exact Later|]. split;[exact Debit|].
    exact (conj Key (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Scoped Fresh)).
Qed.

Lemma factor_search : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n F w s poly j g rows term ty f key d tail c dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  a < d -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinear.polynomial_fits w s poly ->
  forall keep : list event -> Prop, (forall pre later, keep pre -> only_reads i init pre later -> keep later) ->
  next_factor_by keep prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->

  reached_key_by keep prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Low Away Valid Poly keep Keep
    (pre & data & site & tau & h & suffix & fs & cf & Cut & Beg & Rem & At & [Terms Known] & Pos & Nonempty & Mono & Ty &
      ds & limits & G & St & ts & Builder & Paid & Room & Gather).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (q := NativeUnrTablePathState.factor_slot p) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)).
  assert (Arg : fetch L q = Some (NativeUnrTablePathProduct.factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (Size & Good & _).
  destruct (factor_key i init es z Ready Ow Fit Earlier dest pre data site suffix tau own h k K L c
    a ty q w s fs ds limits G r St End Cut Beg Rem At Builder Ty Away Arg
    ltac:(change (d <> a);lia) ltac:(discriminate) Valid Nonempty Size Good)
    as (frontier & D & later & picks & live & P & b & rest & Split & Go & Rest & Seen & Full &
      Route & Site & Old & Later & Debit & Key & New).
  set (u := Normalize.rfactors w s fs) in *.
  set (after := found_after a (borrowed ty q) c rest w s u b).
  set (J := division_stack c k K).
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)).

  set (last := at_host i picks own live (find_call a b after) (Automatic b :: J)).
  set (y := (D,(A.outside false site last,0))).
  exists (pre ++ frontier),D,site,picks,live,later,fs,cf,P,b,rest,ds,limits,G,St,ts.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
  split;[exact Rest|]. split;[exact Seen|]. split. split.
  { assert (Before : lookup (S d) L = Some (Cell g (enc_expression rows 0)))
      by apply NativeCxxHeapLogic.lookup_cons_eq.
    assert (SizeOf : S d < c) by exact (running_below _ _ _ _ _ _ _ _ At _ _ Before).
    assert (After : lookup (S d) N = Some (Cell g (enc_expression rows 0))).
    { unfold N,frame_at. cbn [born memory next].
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
      destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [[saved Put] _].
      rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. exact Before. }
    refine (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data site frontier y tau own h
      (borrow_call a ty q k) K L c picks live (find_call a b after) (Automatic b :: J) N (S b)
      Beg Go _ eq_refl At Seen Route Full (S d) g _ rows 0 Before After Terms).
    rewrite Cut,Split,!length_app. lia. }
  { exact (Keep _ _ Known (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Full)). }
  split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Site|]. split;[exact Old|].
  split;[exact Later|]. split;[exact Debit|]. split;[exact Key|].
  split;[exact New|].
  exact (conj Builder (conj Paid (conj Room Gather))).
Qed.

Definition first_coefficient (poly : Normalize.poly) := snd (List.hd ([],0%Z) (fst poly)).

Definition progress_with prefix_rows (finish : place -> place -> nat -> nat -> nat -> bool -> list place -> Prop)
    i init es z state a own M n F w poly route c amount :=
  single_caller i init es z state a own M n F w poly route c amount /\
  (forall p ps, route = Some (p::ps) -> serve (actual i) c 0 term_need = None ->
   exists term ty f key d s,
    p = NativeUnrTablePathValue.item_at d 0 1 /\
    ps = term_locations d 2 (List.length (skipn 2 (fst poly))) /\
    value_frame a n F M /\ save_input a d key M w s /\
    NativeUnrTableFreshTerms.normalized_slot f M /\ a < d /\ root ty <> a /\
    Syntax.int_ty_ok w s = true /\ (exists t, Normalize.read w s t = poly) /\
    next_factor prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)] term ty f key d ps (S c) /\
    finish term ty f key d s ps).

Definition factor_progress prefix_rows :=
  progress_with prefix_rows (fun _ _ _ _ _ _ _ => True).

Definition key_progress prefix_rows i init es z state a own M n F w poly route c amount :=
  progress_with prefix_rows (fun term ty f key d s ps =>
    raised_to_caller i init es z a own M n F \/
    reached_key prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)] term ty f key d ps (S c))
    i init es z state a own M n F w poly route c amount.

Lemma progress_or : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall state a tau own M n term ty f key d F w s poly route c amount dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> route = first_route poly d ->
  amount = operand_amount route w (first_coefficient poly) ->
  gathered_at prefix_rows a M w s poly 1 [(0,Linear.centered w (first_coefficient poly))] ->
  forall (done : Prop) finish, (forall ps,
    ps = term_locations d 2 (List.length (skipn 2 (fst poly))) ->
    next_factor_by (NativeUnrTableSingleReturn.clear_fields i init a) prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)]
    term ty f key d ps (S c) -> done \/ finish term ty f key d s ps) ->
  cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount ->
  done \/ progress_with prefix_rows finish i init es z state a own M n F w poly route c amount.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Norm Low Away Ty Valid Read Route Cost Progress done finish Complete Next.
  pose proof (single_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Input Next) as Single.
  destruct route as [[|p ps]|];try solve [right;split;[exact Single|discriminate]].
  pose proof (proj1 Single) as Paid.
  symmetry in Route. rename Route into Eq.
  unfold cache_exit in Next. rewrite Paid in Next.
  assert (Position : exists fs cf, nth_error (fst poly) 1 = Some (fs,cf) /\
    p = NativeUnrTablePathValue.item_at d 0 1 /\ ps = term_locations d 2 (List.length (skipn 2 (fst poly)))).
  { unfold first_route in Eq. destruct (Linear.single (fst poly) (snd poly));[discriminate|].
    destruct (fst poly) as [|m [|[fs cf] ms]];try discriminate Eq.
    exists fs,cf. injection Eq as E1 E2. exact (conj eq_refl (conj (eq_sym E1) (eq_sym E2))). }
  destruct Position as (fs & cf & Pos & -> & Tail).
  change (amount = Linear.centered w (first_coefficient poly)) in Cost. rewrite <- Cost in Progress.
  assert (Continue : coefficient_exit i init es z tau own M n a term ty f key d F w s poly
    (Some (NativeUnrTablePathValue.item_at d 0 1::ps)) c amount) by (destruct w;exact Next).
  unfold coefficient_exit,coefficient_exit_with in Continue. rewrite Paid in Continue.
  destruct Continue as (pre & data & suffix & site & h & Cut & Beg & Rem & Clear & At & Source).
  enough (H : next_factor_by (NativeUnrTableSingleReturn.clear_fields i init a) prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)] term ty f key d ps (S c)).
  { destruct (Complete ps Tail H) as [Done|Later];[now left|right].
    split;[exact Single|]. intros q qs Same _. injection Same as <- <-.
    exists term,ty,f,key,d,s.
    split;[reflexivity|]. split;[exact Tail|]. split;[exact Frame|]. split;[exact Input|].
    split;[exact Norm|]. split;[exact Low|]. split;[exact Away|]. split;[exact Valid|]. split;[exact Read|].
    exact (conj (next_factor_plain H) Later). }
  refine (next_factor_in_run prefix_rows i init es z Ready Ow Fit Earlier Prior a own M n F w s poly 1 1
    [(0,amount)] term ty f key d ps (S c) pre data site tau h suffix dest fs cf
    End Cut Beg Rem _ (proj1 (proj2 Input)) Ty Read Pos Progress _ _ _).
  - destruct w;exact At.
  - destruct (expression_table launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ Source)
      as (slot & tag & t & Addr & Stored & _ & _ & _ & Rows & _).
    exists slot,tag,t. exact (conj Addr (conj Stored Rows)).
  - intros later Flow. exact (NativeUnrTableSingleReturn.clear_through_reads _ _ _ _ _ Clear Flow).
Qed.

Lemma progress_from : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall state a tau own M n term ty f key d F w s poly route c amount dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> route = first_route poly d ->
  amount = operand_amount route w (first_coefficient poly) ->
  gathered_at prefix_rows a M w s poly 1 [(0,Linear.centered w (first_coefficient poly))] ->
  forall finish, (forall ps, next_factor prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)]
    term ty f key d ps (S c) -> finish term ty f key d s ps) ->
  cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount ->
  progress_with prefix_rows finish i init es z state a own M n F w poly route c amount.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Norm Low Away Ty Valid Read Route Cost Progress finish Complete Next.
  destruct (progress_or prefix_rows i init es z Ready Ow Fit Earlier Prior state a tau own M n term ty f key d F w s poly
    route c amount dest End Frame Input Norm Low Away Ty Valid Read Route Cost Progress
    False finish (fun ps _ H => or_intror (Complete ps (next_factor_plain H))) Next) as [Bad|Done];[contradiction|exact Done].
Qed.

Lemma first_progress : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall state a tau own M n term ty f key d F w s poly route c amount dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> route = first_route poly d ->
  amount = operand_amount route w (first_coefficient poly) ->
  gathered_at prefix_rows a M w s poly 1 [(0,Linear.centered w (first_coefficient poly))] ->
  cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount ->
  factor_progress prefix_rows i init es z state a own M n F w poly route c amount.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Norm Low Away Ty Valid Read Route Cost Progress.
  exact (progress_from prefix_rows i init es z Ready Ow Fit Earlier Prior state a tau own M n term ty f key d F w s poly
    route c amount dest End Frame Input Norm Low Away Ty Valid Read Route Cost Progress
    (fun _ _ _ _ _ _ _ => True) (fun _ _ => I)).
Qed.

Lemma written_index : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) escape finish wrap,
  (forall poly n F d j f U, access poly n F d j f U -> save_input a d j U w s) ->
  (forall poly n F d j f U, access poly n F d j f U -> scalar_raised i init es z own U n F -> escape own U n F) ->
  (forall picks U n term f key d F poly route clock amount, access poly n F d key f U ->
     a < d -> root ty <> a -> fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
     NativeKernelLinear.polynomial_fits w s poly ->
     route = first_route poly d -> amount = operand_amount route w (first_coefficient poly) ->
     cache_exit i init es z (src held mem) picks own U n a term ty f key d F w s poly route clock amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
     finish term ty f key d own U n F w poly route clock amount) ->
  (forall U n term f key d F poly amount, access poly n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> (exists cf, amount = Linear.centered w cf) ->
     wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  forall res, index_selection access i init es z a tau own k K ty w s parts res ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_after_index escape finish i init es z (src held mem) a wrap tau own k K ty w s parts res.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access escape finish wrap InputOf Release Complete Resume res
    (term & n & f & key & d & M & cf & ms & v & F & U & b &
    Stack & Callback & Low & Away & Typed & Valid & Poly & Move & Done).
  set (poly := ((parts,cf)::ms,v)) in *.
  set (route := first_route poly d) in *.
  enough (Later : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    cache_payment_at escape (finish term ty f key d) i init es z (src held mem) a wrap tau own U n term ty f key d F w s poly b cf route res).
  { destruct Later as [Now|After];[now left|right].
    exists term,n,f,key,d,M,cf,ms,v,F,U,b.
    exact (conj Stack (conj Callback (conj Low (conj Away (conj Typed (conj Valid (conj Poly (conj Move After)))))))). }
  destruct Done as [[Index [Grant [Early|[Debt|(
    picks & clock & prefix & last & suffix & out & saved & Cut & Start & Rem & Here & At & Wide & Below & Origin & Exit)]]]]|Rest].
  - right. left. split;[exact Index|]. split;[exact (InputOf _ _ _ _ _ _ _ Grant)|left;exact (Release _ _ _ _ _ _ _ Grant Early)].
  - right. left. split;[exact Index|]. split;[exact (InputOf _ _ _ _ _ _ _ Grant)|right;now left].
  - pose proof (InputOf _ _ _ _ _ _ _ Grant) as Input.
    assert (Read : fetch U ty = Some (type_value w s)).
    { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Typed. }
    destruct (exit_in_run i init es z a Ready Ow Fit Earlier Prior picks own U term ty n f key d F w s poly route clock
      (operand_amount route w cf) rho held mem op J End Path Low Read Input Exit) as [Now|Next];[now left|].
    destruct (finite_in_run _ _ _ _ a Ready Ow Fit Earlier Prior picks own U term ty n f key d F w s poly route clock
      (operand_amount route w cf) rho held mem op J End Read Input Valid
      (NativeKernelLinearSteps.residue_wide _ _ _ Valid (proj1 (proj2 Poly))) Exit)
      as [Now|Finite];[now left|].
    set (amount := operand_amount route w cf) in *.
    destruct (Complete _ _ _ _ _ _ _ _ _ _ _ _ Grant Low Away Read Valid Poly eq_refl eq_refl Next)
      as [Now|Progress];[now left|].
    enough (Current : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      (route = Some [] -> w <> 0 -> serve (actual i) clock 0 term_need = None ->
       escape own U n F \/ wrap own U n term ty f key d F w s poly amount)).
    { destruct Current as [Now|ReadyAt];[now left|].
      right. left. split;[exact Index|]. split;[exact Input|right;right].
      exists picks,clock,prefix,last,suffix,out,saved.
      split;[exact Cut|]. split;[exact Start|]. split;[exact Rem|]. split;[exact Here|]. split;[exact At|].
      split;[exact Wide|]. split;[exact Below|]. split;[exact Origin|]. split;[exact Exit|]. split;[exact Next|].
      exact (conj Progress ReadyAt). }
    destruct route as [[|p ps]|];try solve [right;discriminate].
    destruct (Nat.eq_dec w 0) as [Zero|Width];[right;intros _ Bad;contradiction|].
    destruct (serve (actual i) clock 0 term_need);[right;intros _ _ Bad;discriminate|].
    destruct (Finite eq_refl Width eq_refl) as [Raised|Item].
    { right. intros. left. exact (Release _ _ _ _ _ _ _ Grant Raised). }
    destruct (Resume U n term f key d F poly amount Grant Low Away Read Valid Width Wide (ex_intro _ cf eq_refl) Item)
      as [Now|After];[now left|right;intros;now right].
  - right. now right.
Qed.

Lemma written_or : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) escape finish wrap,
  (forall poly n F d j f U, access poly n F d j f U -> save_input a d j U w s) ->
  (forall poly n F d j f U, access poly n F d j f U -> scalar_raised i init es z own U n F -> escape own U n F) ->
  (forall picks U n term f key d F poly route clock amount, access poly n F d key f U ->
     a < d -> root ty <> a -> fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
     NativeKernelLinear.polynomial_fits w s poly ->
     route = first_route poly d -> amount = operand_amount route w (first_coefficient poly) ->
     cache_exit i init es z (src held mem) picks own U n a term ty f key d F w s poly route clock amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
     finish own U n F w poly route clock amount) ->
  (forall U n term f key d F poly amount, access poly n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> (exists cf, amount = Linear.centered w cf) ->
     wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  selection_by access i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_at escape (fun _ _ _ _ _ => finish) i init es z (src held mem) a wrap tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access escape finish wrap InputOf Release Complete Resume
    [Other|[res After]];[right;now left|].
  destruct (written_index _ _ _ _ _ Ready Ow Fit Earlier Prior tau own k K ty w s parts rho held mem op J
    End Path access escape (fun _ _ _ _ _ => finish) wrap InputOf Release Complete Resume res After)
    as [Done|Later];[now left|right;right;now exists res].
Qed.

Lemma written_progress : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) escape finish wrap,
  (forall poly n F d j f U, access poly n F d j f U -> save_input a d j U w s) ->
  (forall poly n F d j f U, access poly n F d j f U -> scalar_raised i init es z own U n F -> escape own U n F) ->
  (forall picks U n term f key d F poly route clock amount, access poly n F d key f U ->
     a < d -> root ty <> a -> fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
     NativeKernelLinear.polynomial_fits w s poly ->
     route = first_route poly d -> amount = operand_amount route w (first_coefficient poly) ->
     cache_exit i init es z (src held mem) picks own U n a term ty f key d F w s poly route clock amount ->
     finish own U n F w poly route clock amount) ->
  (forall U n term f key d F poly amount, access poly n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> (exists cf, amount = Linear.centered w cf) ->
     wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  selection_by access i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_at escape (fun _ _ _ _ _ => finish) i init es z (src held mem) a wrap tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access escape finish wrap InputOf Release Complete.
  refine (written_or i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts
    rho held mem op J End Path access escape finish wrap InputOf Release _).
  intros picks U n term f key d F poly route clock amount Grant Low Away Read Valid Poly Route Cost Next.
  right. exact (Complete _ _ _ _ _ _ _ _ _ _ _ _ Grant Low Away Read Valid Poly Route Cost Next).
Qed.

Lemma written_centered_at : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) escape finish wrap,
  (forall n F d j f U, access n F d j f U -> save_input a d j U w s) ->
  (forall n F d j f U, access n F d j f U -> scalar_raised i init es z own U n F -> escape own U n F) ->
  (forall picks U n term f key d F poly route clock amount, access n F d key f U ->
     cache_exit i init es z (src held mem) picks own U n a term ty f key d F w s poly route clock amount ->
     finish own U n F w poly route clock amount) ->
  (forall U n term f key d F poly amount, access n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> (exists cf, amount = Linear.centered w cf) ->
     wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  selection_with access i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_at escape (fun _ _ _ _ _ => finish) i init es z (src held mem) a wrap tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access escape finish wrap Input Release Complete.
  refine (written_progress _ _ _ _ _ Ready Ow Fit Earlier Prior tau own k K ty w s parts rho held mem op J
    End Path (fun _ => access) escape finish wrap (fun _ => Input) (fun _ => Release) _).
  intros picks U n term f key d F poly route clock amount Grant _ _ _ _ _ _ _.
  exact (Complete picks U n term f key d F poly route clock amount Grant).
Qed.

Lemma written_centered : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) finish wrap,
  (forall n F d j f U, access n F d j f U -> save_input a d j U w s) ->
  (forall picks U n term f key d F poly route clock amount, access n F d key f U ->
     cache_exit i init es z (src held mem) picks own U n a term ty f key d F w s poly route clock amount ->
     finish own U n F w poly route clock amount) ->
  (forall U n term f key d F poly amount, access n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> (exists cf, amount = Linear.centered w cf) ->
     wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  selection_with access i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_by finish i init es z (src held mem) a wrap tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access finish wrap Input.
  exact (written_centered_at _ _ _ _ _ Ready Ow Fit Earlier Prior tau own k K ty w s parts rho held mem op J
    End Path access (scalar_raised i init es z) finish wrap Input (fun _ _ _ _ _ _ _ Raise => Raise)).
Qed.

Lemma written_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  forall (access : nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) wrap,
  (forall n F d j f U, access n F d j f U -> save_input a d j U w s) ->
  (forall U n term f key d F poly amount, access n F d key f U -> a < d -> root ty <> a ->
     fetch U ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
     fits_wide amount -> wrap_item i init es z a own U n term ty f key d F w s poly amount ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
       wrap own U n term ty f key d F w s poly amount) ->
  selection_with access i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_with i init es z (src held mem) a wrap tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path access wrap Input Resume.
  refine (written_centered _ _ _ _ _ Ready Ow Fit Earlier Prior tau own k K ty w s parts rho held mem op J
    End Path access (fun _ _ _ _ _ _ _ _ _ => True) wrap Input _ _).
  { intros. exact I. }
  intros U n term f key d F poly amount Grant Low Away Read Valid Width Wide _.
  exact (Resume U n term f key d F poly amount Grant Low Away Read Valid Width Wide).
Qed.

Lemma written_selection : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  selected_cache i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection i init es z (src held mem) a tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Selected.
  exact (written_with i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts rho held mem op J
    End Path (fun _ _ d j _ U => save_input a d j U w s) (wrap_item i init es z a)
    (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Item => or_intror Item) Selected).
Qed.

Definition wrapped_cache i init es z a own U n term ty f key d F w s poly amount :=
  wrap_item i init es z a own U n term ty f key d F w s poly amount /\
  wrap_returned i init es z a own U n term ty f key d F w s poly amount.

Lemma selection_in_cache : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty q n f idx b sf cv result yes no w s parts M T,
  NativeUnrTableFreshTerms.factor_site prefix_rows i init es a n k K ty w s parts ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_with i init es z (src held mem) a (wrapped_cache i init es z a) tau own k K ty w s parts.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Site Selection.
  destruct (selected_from prefix_rows _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty q n f idx b sf cv result
    yes no w s parts M T rho held mem op J End (proj1 Site) (fun _ _ _ _ => True)
    (fun _ _ d j _ U => save_input a d j U w s /\ registered_factor a U)
    (or_intror (conj Site (fun _ _ _ _ _ _ Saved Reg _ => conj Saved Reg))) Selection)
    as [Done|Later];[now left|].
  refine (written_with i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts
    rho held mem op J End Path (fun _ _ d j _ U => save_input a d j U w s /\ registered_factor a U)
    (wrapped_cache i init es z a) (fun _ _ _ _ _ _ H => proj1 H) _ Later).
  intros U count term addr key d F poly amount [Input Reg] Low _ Read Valid Width Wide Item.
  destruct (wrap_in_run i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Low (proj1 (proj2 Input)) Read Valid Width Wide Reg Item)
    as [Now|After];[now left|right;now split].
Qed.

Definition after_cache_registration i init es z state a :=
  registration_result (cache_selection_with i init es z state a (wrapped_cache i init es z a)) i init es z a.
