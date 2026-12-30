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

Lemma counted_gap : forall p events q, host_walk p events q ->
  forall x site n y, snd x = (A.outside false site p,n) -> runs x events y ->
  exists m, snd y = (A.outside false site q,m).
Proof.
  intros * Walk. induction Walk as [p|p e w fs q One More IH];intros x site n y At Path.
  - inversion Path;subst. now exists n.
  - destruct x as [data state]. cbn [snd] in At. subst state.
    inversion Path as [|? j [t v] ? ? Step Rest];subst.
    destruct (non_table_step_exact _ _ _ One) as [Off Move].
    assert (No : calling (A.outside false site p,n) = None).
    { destruct n;cbn [calling A.outside];now rewrite Off || reflexivity. }
    destruct (picked _ _ _ _ _ Step) as (a & Selected & Next).
    unfold select in Selected. rewrite No in Selected. injection Selected as <-.
    unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step in Next. cbn [A.active A.outside] in Next.
    rewrite Off,Move in Next.
    injection Next as <-. refine (IH _ site _ y _ Rest). reflexivity.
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

Definition cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c :=
  let env := prepared_env a term ty n f key in let ret := fun u => Leave (prepared_exit n u) in
  let k := save_resume (expression_names env d) ret in let K := expression_stack d F in
  let M := save_heap (S d) tag ys x L in let p := values_field a in
  exists slot generation t original g w s v fs y tail start site full saved N clock r rs tree gen rho ticks last rest,
    let result := saved_return ys x r in
    let dest := response_point (actual i) rho own (at_clock saved clock) k K r 0 in
    fetch M (at_cell key) = Some (enc_typed w s v) /\
    addresses (fst (fst entry)) p = Some slot /\ table_in (memory (space (fst (fst entry)))) slot generation t /\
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
    past_result i init es z rho own (NativeUnrTableCombination.sum_resumed ret result)
      (Automatic d :: F) (State N clock) (NativeUnrTableCombination.sum_reply result).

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
  NativeUnrTablePathCoverage.cache_room 0 st -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  cache_result i init es z a pre entry tau own h F d term ty n f key L tag ys x c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * p cmd first End Cut Beg Rem Call At Builder Room Valid Key.
  destruct (member_until _ _ _ _ _ _ Rem Call End) as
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
    slot gen t w sign v key (S d) g x' te seq tau own h k K (turn (actual i)) 0
    Builder Room ltac:(vm_compute;discriminate) Table Kept Map Small Valid Key Expr Held At)
    as (full & physical & policy & prior & events & rho & saved & Q & clock & r & rs & tree & gen' &
      Position & _ & _ & Move & Ticks & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      Next & After & Values & Map' & Update).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Move eq_refl) as [_ Same].
  injection Same as -> ->.
  destruct (returned_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map Update)
    as (N & -> & Store).
  rewrite <- Ex in Store.
  set (ticks := List.repeat Tick (clock - next (client full))) in *.
  destruct (to_next_call _ _ _ Ticks y post z dest Tail ltac:(rewrite Back;eexists;reflexivity) End)
    as (last & rest1 & Split & Go & Rest & _).
  destruct (counted_gap _ _ _ Ticks _ _ _ _ Back Go) as [count Last].
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  pose proof (routed_join _ _ _ _ _ Before Go) as Reached.
  assert (Whole : es = ((pre ++ fs) ++ ticks) ++ rest1) by (now rewrite Cut,Parts,Split,!app_assoc).
  assert (Len : List.length ((pre ++ fs) ++ ticks) <= List.length es) by (rewrite Whole,!length_app;lia).
  pose proof (immediate_reply _ _ _ Ready Ow Fit Earlier false _ _ _ _ _ _ _ _ _ _ Len Reached Last
    (literal_immediate a term ty n f key d)) as Zero. subst count.
  eexists slot,gen,t,original,g,w,sign,v,fs,y,post,_,_,full,saved,N,clock,r,rs,tree,gen',rho,ticks,last,rest1.
  split;[exact Key|]. split;[exact Addr|].
  split;[change (table_in (memory (space R)) slot gen t);rewrite Heap;exact Table|].
  split;[exact Map|]. split;[now rewrite Cut,Parts,app_assoc|]. split;[exact Head|]. split;[exact Tail|].
  split;[exact Located1|]. split;[exact Text|]. split;[reflexivity|]. split;[exact Split|].
  split;[exact Go|]. split;[exact Rest|]. split;[exact Last|]. split;[exact Next|]. split;[exact Position|].
  split;[exact Store|]. split;[rewrite Save;exact After|]. split;[rewrite Save;exact Values|]. split;[exact Map'|].
  set (result := saved_return ys x r).
  refine (advance_result i init es z rho own k K (save_heap (S d) tag ys x N) clock r
     (NativeUnrTableCombination.sum_resumed ret result) (Automatic d :: F) (State N clock)
     (NativeUnrTableCombination.sum_reply result) [] dest End _ _).
  - eexists ((pre ++ fs) ++ ticks),last,rest1,_,(at_clock saved clock).
    exact (conj Whole (conj Reached (conj Rest (conj Last Next)))).
  - exact (save_end (actual i) N clock a ty term (at_cell (S n)) (at_cell f) key (at_cell d)
      (S d) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      ret (Automatic d :: F) tag ys x r).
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
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as [cell Here].
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cache_at_builder launched_cache _ _ Ready Ow Fit _ _ _ _ Run Earlier Prior Life)
    as [Known|Written];[|now right].
  left. right. right. left. exists a,key,(S d),k,w,sign,v,ys,x,ds,limits,G,budget,st,0.
  split;[reflexivity|]. split;[left;left;now left|]. split;[exact Source|].
  split;[exact Builder|]. split;[exact Room|]. split;[vm_compute;discriminate|]. exact (conj Valid Key).
Qed.

Definition read_exit i init es z a own n F M ys x :=
  exists rho N c r,
    NativeKernelLinearMembers.moved a M N /\
    (r = Normal (successful ys x) \/ exists err, r = Thrown err) /\
    past_result i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State N c) r.

Lemma release_read : forall i init es z dest a pre entry tau own h F d term ty n f key V M tag ys x c,
  calling (snd z) = Some dest -> a < d ->
  NativeKernelLinearMembers.moved a M M ->
  cache_result i init es z a pre entry tau own h F d term ty n f key ((d,V)::M) tag ys x c ->
  read_exit i init es z a own n F M ys x.
Proof.
  intros * End Low Same
    (slot & generation & t & original & g & w & s & v & fs & y & tail & start & site & full &
     saved & N & clock & r & rs & tree & gen & rho & ticks & last & rest &
     _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Update & _ & _ & _ & Past).
  assert (Kept : exists U, N = (d,V)::U /\ NativeKernelLinearMembers.moved a M U).
  { assert (Cases : N = (d,V)::M \/ NativeKernelLinearMembers.moved a ((d,V)::M) N).
    { destruct r;[|left;exact (proj1 (proj2 (proj2 (proj2 Update))))].
      destruct Update as (j & [|] & _ & Change).
      - right. exact (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 Change))))).
      - left. exact (proj1 (proj2 (proj2 (proj2 Change)))). }
    destruct Cases as [->|(cl & ->)];[now exists M|].
    rewrite NativeCxxHeapLogic.update_cons_ne by lia. exists (update a cl M). split;[reflexivity|now exists cl]. }
  destruct Kept as (U & -> & Move).
  set (ret := fun u => Leave (prepared_exit n u)) in *.
  set (result := saved_return ys x r) in *.
  exists rho,U,clock,(match r with Normal _ => Normal (successful ys x) | Thrown e => Thrown e end).
  split;[exact Move|]. split;[destruct r;[now left|right;now eexists]|].
  refine (advance_result i init es z rho own (NativeUnrTableCombination.sum_resumed ret result)
    (Automatic d :: F) _ clock (NativeUnrTableCombination.sum_reply result) _ _ _ _ [] dest End Past _).
  destruct r;[apply pass_leave|apply pass_drop];apply resting.
Qed.

Definition after_save i init es z a state own M term ty n f key d F w s poly ys x :=
  let L := (d,Cell 0 (NativeUnrTablePathValue.read_object w s poly))::M in
  (cache_write i init es z state a /\
   exists c, state = State (save_heap (S d) 1 ys x L) c) \/
  (read_exit i init es z a own n F M ys x /\
   exists pre entry tau h c, cache_result i init es z a pre entry tau own h F d term ty n f key L 1 ys x c).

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
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running cmd K (State P c)) ->
  expression_source i init (List.length es) (fst data) (State P c) (at_cell (S d)) ys x ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  after_save i init es z a (src held mem) own M term ty n f key d F w sign poly ys x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Ty
    (KeyLow & Below & ds & limits & G & U & t & Builder & Room & Valid & Key) Cut Beg Rem At Source.
  pose proof (proj1 (expression_builder M a d ds limits G _ U ty w sign poly 1 ys x Below Builder Ty)) as Model.
  assert (Get : fetch P (at_cell key) = Some (enc_typed w sign t)).
  { unfold P,expression_cells. rewrite !NativeCxxLogic.fetch_there by (change (root (at_cell key)) with key;lia).
    exact Key. }
  destruct suffix as [|e rest].
  - assert (Eq : z = entry) by (inversion Rem;reflexivity).
    rewrite app_nil_r in Cut. subst pre z.
    change (Some first = Some dest) in End. unfold first,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
    rewrite View in Path |- *.
    destruct (current_save _ _ _ _ _ Ready Ow Fit Earlier Prior (State P c) key d k ds limits G _ U
      w sign t ys x Beg Path Source Model Room Valid Get) as [Done|Changed].
    + left. exact Done.
    + right. left. split;[exact Changed|exists c;reflexivity].
  - set (L := (d,Cell 0 (NativeUnrTablePathValue.read_object w sign poly))::M).
    pose proof (cache_in_run i init es z a Ready Ow Fit Earlier Prior dest pre entry e rest tau own h F d term ty n f key
      L 1 ys x c ds limits G _ U w sign t End Cut Beg Rem eq_refl At Model Room Valid Get) as Served.
    right. right. split.
    + exact (release_read i init es z dest a pre entry tau own h F d term ty n f key _ M 1 ys x c End Low
        (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) Served).
    + exists pre,entry,tau,h,c. exact Served.
Qed.

Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).

Definition cache_exit i init es z state tau own M n a term ty f key d F w s poly route c amount :=
  let rows := [(0,amount)] in let x := factor_constant poly w route in
  match serve (actual i) c 0 term_need with
  | Some err => past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M (S c)) (Thrown err)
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
  pose proof Served as Next. unfold coefficient_exit in Next. unfold cache_exit.
  destruct (serve (actual i) c 0 term_need);[now right|].
  destruct Next as (pre & data & suffix & out & h & Cut & Start & Rem & At & Source).
  pose proof (save_in_run i init es z a Ready Ow Fit Earlier Prior own M term ty n f key d F w s poly [(0,amount)]
    (factor_constant poly w route) pre data suffix out tau h (S c) rho held mem op J End Path Low Ty Input Cut) as Save.
  destruct route as [[|p ps]|].
  - destruct w;[exact (Save Start Rem At Source)|now right].
  - destruct w;now right.
  - exact (Save Start Rem At Source).
Qed.

From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTableBuildFactorResult NativeUnrTablePathBound.
From CppL Require NativeKernelInterface.

Definition cache_payment i init es z state a tau own U n term ty f key d F w s poly b cf route :=
  let ret := fun v => prepared_exit n (CReturn v) in
    (save_input a d key U w s /\
     factor_paid_with i init es z own U n a term ty f key d F w s poly b cf route
       (fun picks clock => let amount := operand_amount route w cf in
          coefficient_exit i init es z picks own U n a term ty f key d F w s poly route clock amount /\
          cache_exit i init es z state picks own U n a term ty f key d F w s poly route clock amount) \/
     (exists err, NativeKernelInterface.core_error err /\
       past_result i init es z tau own ret F (State U (after err (S b))) (rejected_answer (actual i) b err)) \/
     exists e, past_result i init es z tau own ret F (State U b) (Thrown e)).

Definition cache_selection i init es z state a tau own k K ty w s parts :=
  branch w s parts <> Direct \/
  exists term n f key d M cf ms v F U b,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    let route := first_route poly d in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinearMembers.moved a M U /\
    cache_payment i init es z state a tau own U n term ty f key d F w s poly b cf route.

Lemma written_selection : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K ty w s parts rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) -> declaration_path i init es z (src held mem) a ->
  selected_cache i init es z a tau own k K ty w s parts ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection i init es z (src held mem) a tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path [Other|(term & n & f & key & d & M & cf & ms & v & F & U & b &
    Stack & Callback & Low & Away & Typed & Valid & Poly & Move & Done)].
  { right. now left. }
  set (poly := ((parts,cf)::ms,v)) in *.
  set (route := first_route poly d) in *.
  enough (Later : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    cache_payment i init es z (src held mem) a tau own U n term ty f key d F w s poly b cf route).
  { destruct Later as [Now|After];[now left|right;right].
    exists term,n,f,key,d,M,cf,ms,v,F,U,b.
    exact (conj Stack (conj Callback (conj Low (conj Away (conj Typed (conj Valid (conj Poly (conj Move After)))))))). }
  destruct Done as [[Input [Early|[Debt|(
    picks & clock & prefix & last & suffix & out & saved & Cut & Start & Rem & Here & At & Wide & Below & Origin & Exit)]]]|Rest].
  - right. left. split;[exact Input|now left].
  - right. left. split;[exact Input|right;now left].
  - assert (Read : fetch U ty = Some (type_value w s)).
    { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Typed. }
    destruct (exit_in_run i init es z a Ready Ow Fit Earlier Prior picks own U term ty n f key d F w s poly route clock
      (operand_amount route w cf) rho held mem op J End Path Low Read Input Exit) as [Now|Next];[now left|].
    right. left. split;[exact Input|right;right].
    exists picks,clock,prefix,last,suffix,out,saved.
    split;[exact Cut|]. split;[exact Start|]. split;[exact Rem|]. split;[exact Here|]. split;[exact At|].
    split;[exact Wide|]. split;[exact Below|]. split;[exact Origin|]. now split.
  - right. now right.
Qed.

Lemma selection_in_cache : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty q n f idx b sf cv result yes no w s parts M T,
  NativeUnrTableFreshTerms.factor_site i init es a n k K ty w s parts ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection i init es z (src held mem) a tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Site Selection.
  destruct (selected_from _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty q n f idx b sf cv result
    yes no w s parts M T rho held mem op J End (proj1 Site)
    (fun d j U => save_input a d j U w s) (or_intror (conj Site (fun _ _ _ Saved => Saved))) Selection)
    as [Done|Later];[now left|].
  exact (written_selection i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts
    rho held mem op J End Path Later).
Qed.

Definition after_cache_registration i init es z state a :=
  registration_result (cache_selection i init es z state a) i init es z a.
