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

Lemma immediate_reply : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall armed prefix y site tau own h k K r num,
  List.length prefix <= n -> runs (initial i init) prefix y ->
  snd y = (A.outside armed site (response_point (actual i) tau own h k K r 0),num) ->
  (forall v m bits code, k v <> NativeUnrLibrary.turn_number (S m) bits (fun _ => code)) ->
  num = 0.
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Run Back Immediate.
  destruct num as [|num];[reflexivity|].
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run []
      (reply_at (actual i)) (begun i init) (Stay _ _ _ _) Len
      (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (plan & node & _ & Observed & _).
  rewrite Back in Observed.
  destruct Observed as [_ (E & picks & owner & store & code & frames & bits & Eq & _)].
  destruct r as [v|err];[|discriminate].
  apply False_rect. apply (Immediate v num bits code). injection Eq. intros. assumption.
Qed.

Lemma literal_immediate : forall a term ty n f key d v m bits code,
  let env := prepared_env a term ty n f key in
  let k := save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)) in
  k v <> NativeUnrLibrary.turn_number (S m) bits (fun _ => code).
Proof.
  intros. unfold k,save_resume.
  lazymatch goal with |- context [resolver ?cmd] =>
      let hd := eval hnf in cmd in change cmd with hd end.
  rewrite cache_mark.
  lazymatch goal with |- ?lhs <> _ => let hd := eval hnf in lhs in change lhs with hd end.
  rewrite save_mark.
  lazymatch goal with |- ?lhs <> _ => let hd := eval hnf in lhs in change lhs with hd end.
  rewrite save_move,save_give. discriminate.
Qed.

Definition literal_written i init es z a pre (entry : NativeUnrTableRouting.point) fs y post site tau own h K key d k :=
  exists term ty n f F L c x w sign v slot tag g full saved N clock r rs tree gen rho,
    let idx := S d in let p := values_field a in let row := (enc_typed w sign v,enc_expression [] x) in
    let cmd := save_call a key idx k in let M := save_heap idx 0 [] x L in
    let ret := fun u => Leave (prepared_exit n u) in
    let result := saved_return [] x r in
    let dest := response_point (actual i) rho own (at_clock saved clock) k K r 0 in
    K = expression_stack d F /\ k = save_resume (expression_names (prepared_env a term ty n f key) d) ret /\
    client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M c)) /\
    fetch M (at_cell key) = Some (fst row) /\
    addresses (fst (fst entry)) p = Some slot /\
    table_in (memory (space (fst (fst entry)))) slot tag Leaf /\ map_at T_values [] g (State M c) p /\
    es = (pre ++ fs) ++ post /\ runs (initial i init) (pre ++ fs) y /\ runs y post z /\
    snd y = (A.outside false site dest,0) /\
    client_at i dest (rho,ends k K (State (save_heap idx 0 [] x N) clock) r) /\
    NativeUnrTableValuesClient.value_position Leaf (fst row) r /\
    values_saved own h saved [] Leaf L p g row rs tree N gen clock full r /\
    table_in (memory (space (fst (fst y)))) slot tag tree /\
    values_kept (memory (space (fst (fst y)))) tree rs /\
    map_at T_values rs gen (State (save_heap idx 0 [] x N) clock) p /\
    past_result i init es z rho own (NativeUnrTableCombination.sum_resumed ret result)
      (Automatic d :: F) (State N clock) (NativeUnrTableCombination.sum_reply result).

Lemma literal_write : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre entry fs y post site tau own h K key d k s back num,
  let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
  calling (snd z) = Some dest -> es = (pre ++ fs) ++ post ->
  runs (initial i init) pre entry -> runs entry fs y -> runs y post z ->
  literal_frame prefix_rows i a tau own h K key d k ->
  saving_value i init (List.length es) (fst (fst entry)) (src own h) cmd ->
  locate (fst (fst entry)) first = Some s -> body (AtSite s first) fs (AtClient site back) ->
  snd y = (A.outside false site back,num) -> fst (fst y) = save (fst (fst entry)) site ->
  literal_written i init es z a pre entry fs y post site tau own h K key d k.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Cut Beg Head Tail
    (term & ty & n & f & F & L & c & x & Stack & Resume & At & Empty & _)
    (a' & addr & idx & cb & w & sign & v & seq & x' & ds & limits & G & budget & st & limit &
     Eq & Access & Source & Builder & Room & Bound & Valid & Key) Found Text Back Save.
  unfold cmd,save_call,values_field in Eq. injection Eq as <- <- <- <-.
  set (M := save_heap (S d) 0 [] x L) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  rewrite View in Access,Source,Builder,Key. cbn [memory] in Builder,Key.
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as [cell Here].
  apply (cache_from_access NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior) in Access.
  2: { exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cached_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ Access)
    as (slot & tag & t & rows & g & Addr & Table & Kept & Keys & Map).
  pose proof (map_fetch _ _ _ _ _ Map) as Cache. cbn [memory] in Cache.
  change (fetch M (values_field a) = Some (map_value T_values rows)) in Cache.
  change (fetch M (values_field a) = Some (map_value T_values [])) in Empty.
  rewrite Empty in Cache. injection Cache as <-.
  destruct t.
  2: { pose proof (shown_length _ _ _ _ (proj1 Kept)) as Size.
       cbn [cells] in Size. rewrite length_app in Size. cbn [List.length] in Size. lia. }
  destruct (expression_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ Source)
    as (q & tg & te & Terms & Physical & Held).
  pose proof (proj1 Source) as Expr. cbn [memory] in Expr.
  assert (Init : fetch M (at_cell (S d)) = Some (enc_expression [] x))
    by exact (NativeCxxLogic.fetch_here (S d) 0 (enc_expression [] x) [] L).
  assert (Ex : enc_expression [] x = enc_expression seq x').
  { exact (f_equal (fun o => match o with Some v => v | None => VUnit end)
      (eq_trans (eq_sym Init) Expr)). }

  destruct entry as [state pt].
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Small.
  set (R := fst state) in *.
  change (table_in (memory (space R)) slot tag Leaf) in Table.
  change (values_kept (memory (space R)) Leaf []) in Kept.
  change (table_in (memory (space R)) q tg te) in Physical.
  change (holds_terms (memory (space R)) te seq) in Held.
  destruct (space R) as [D m] eqn:Heap.
  pose proof (value_site i R tau own h k K M c D m a [] slot key (S d) g x' te seq q tg
    Heap Addr Terms Physical Map Expr At) as Located.
  change (locate R (at_host i tau own h (save_call a key (S d) k) K) = Some s) in Found.
  unfold save_call in Found. rewrite Located in Found. injection Found as <-.
  destruct (values_insert_segment_ranked i a ds limits G budget st [] M c D m (calls R) (claims R)
    slot tag Leaf w sign v key (S d) g x' te seq tau own h k K (turn (actual i)) limit
    Builder Room Bound Table Kept Map Small Valid Key Expr Held At)
    as (full & physical & policy & prior & events & rho & saved & Q & clock & r & rs & tree & gen &
      Position & _ & _ & Move & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      Next & After & Values & Map' & Update).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Move eq_refl) as [_ Same].
  injection Same as -> ->.
  destruct (returned_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map Update)
    as (N & -> & Store).
  rewrite <- Ex in Store.
  assert (Clock : clock = next (client full)).
  { destruct r.
    - destruct Store as (j & [|] & _ & _ & _ & _ & _ & Step);[|exact (proj2 Step)].
      destruct Step as [Step _]. change (clock = next (client full) + 0) in Step. now rewrite Nat.add_0_r in Step.
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 Store))))). }
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  assert (Len : List.length (pre ++ fs) <= List.length es) by (rewrite Cut,!length_app;lia).
  rewrite <- Clock,Nat.sub_diag in Back.
  assert (Immediate : forall v n bits code, k v <> NativeUnrLibrary.turn_number (S n) bits (fun _ => code)).
  { rewrite Resume. intros. apply literal_immediate. }
  pose proof (immediate_reply _ _ _ Ready Ow Fit Earlier false _ _ _ _ _ _ _ _ _ _ Len Before Back Immediate) as Zero.
  subst num.

  exists term,ty,n,f,F,L,c,x,w,sign,v,slot,tag,g,full,saved,N,clock,r,rs,tree,gen,rho.
  split;[exact Stack|]. split;[exact Resume|]. split;[exact At|]. split;[exact Key|].
  split;[exact Addr|]. split;[change (table_in (memory (space R)) slot tag Leaf);rewrite Heap;exact Table|]. split;[exact Map|].
  split;[exact Cut|]. split;[exact Before|]. split;[exact Tail|]. split;[exact Back|].
  split;[exact Next|]. split;[exact Position|]. split;[exact Store|].
  split;[rewrite Save;exact After|]. split;[rewrite Save;exact Values|]. split;[exact Map'|].
  set (ret := fun u => Leave (prepared_exit n u)).
  set (env := prepared_env a term ty n f key).
  set (result := saved_return [] x r).
  refine (advance_result i init es z rho own k K (save_heap (S d) 0 [] x N) clock r
     (NativeUnrTableCombination.sum_resumed ret result) (Automatic d :: F) (State N clock)
     (NativeUnrTableCombination.sum_reply result) [] dest End _ _).
  - eexists (pre ++ fs),y,post,_,(at_clock saved clock).
    exact (conj Cut (conj Before (conj Tail (conj Back Next)))).
  - rewrite Stack,Resume.
    exact (save_end (actual i) N clock a ty term (at_cell (S n)) (at_cell f) key (at_cell d)
      (S d) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      ret (Automatic d :: F) 0 [] x r).
Qed.

Definition after_literal prefix_rows i init es z a :=
  exists prefix entry suffix tau own h K key d k,
    let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    calling (snd entry) = Some first /\ literal_birth i init prefix entry tau own h cmd K d /\
    literal_frame prefix_rows i a tau own h K key d k /\
    ((prior_tree i init prefix d /\ previous_write i init prefix) \/
     known_read i init (List.length es) (fst (fst entry)) (src own h) (terms (S d)) /\
     saving_value i init (List.length es) (fst (fst entry)) (src own h) cmd /\
     exists e rest s fs y post site back num,
       suffix = e :: rest /\ locate (fst (fst entry)) first = Some s /\
       suffix = fs ++ post /\ runs entry fs y /\ runs y post z /\
       body (AtSite s first) fs (AtClient site back) /\
       snd y = (A.outside false site back,num) /\ fst (fst y) = save (fst (fst entry)) site /\
       client_ending back /\ literal_written i init es z a prefix entry fs y post site tau own h K key d k).

Lemma literal_in_run : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  literal_request prefix_rows i init es z a ->
  (row_origin i init (List.length es) (fst (fst z)) op (src held mem) /\
   exists tau own h K builder key d k, calling (snd z) =
     Some (at_host i tau own h (save_call builder key (S d) k) K)) \/ after_literal prefix_rows i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End
    (prefix & entry & suffix & tau & own & h & K & key & d & k & Cut & Beg & Tail & Call & Birth & Frame & Saving).
  assert (Len : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
  destruct (literal_history _ _ _ Ready Ow Fit Earlier prefix entry tau own h
    (save_call a key (S d) k) K d Len Call Birth) as [Pending|Known].
  - right. exists prefix,entry,suffix,tau,own,h,K,key,d,k.
    split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact Call|]. split;[exact Birth|].
    split;[exact Frame|].
    left. split;[exact Pending|].
    destruct Pending as (pre & post & data & site & picks & owner & live & F & bind & Split & Start & _ & Debt).
    rewrite Split. apply write_prefix.
    destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start
      ltac:(rewrite Split,length_app in Len;lia) (ex_intro _ site eq_refl)) as [Write|[[_ Empty] _]].
    + exact Write.
    + exfalso. exact (Debt Empty).
  - specialize (Saving (or_introl Known)). destruct suffix as [|e rest].
    + assert (Same : entry = z) by (inversion Tail;reflexivity). subst entry.
      left. split;[|exists tau,own,h,K,a,key,d,k;exact Call].
      rewrite End in Call. injection Call as -> -> -> -> ->. right. right. left. exact Saving.
    + destruct (member_until _ _ _ _ _ _ Tail Call End) as
        (s & fs & y & post & site & back & num & Found & Parts & Head & Rest & Text & Back & Save & Ended & _).
      right. exists prefix,entry,(e::rest),tau,own,h,K,key,d,k.
      split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact Call|]. split;[exact Birth|].
      split;[exact Frame|]. right. split;[exact Known|]. split;[exact Saving|].
      exists e,rest,s,fs,y,post,site,back,num. split;[reflexivity|]. split;[exact Found|].
      split;[exact Parts|]. split;[exact Head|]. split;[exact Rest|].
      assert (Free : NativeUnrTableLoan.delivered false (AtClient site back) = false)
        by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
      change (snd y = (A.outside (NativeUnrTableLoan.delivered false (AtClient site back)) site back,num)) in Back.
      rewrite Free in Back.
      split;[exact Text|]. split;[exact Back|]. split;[exact Save|]. split;[exact Ended|].
      exact (literal_write prefix_rows i init es z a Ready Ow Fit Earlier Prior _ prefix entry fs y post site tau own h K key d k
        s back num End ltac:(now rewrite Cut,Parts,app_assoc) Beg Head Rest Frame Saving Found Text Back Save).
Qed.
