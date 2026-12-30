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

From CppL Require Import NativeUnrTableFactorSave NativeUnrTableVariableState
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildReturn
  NativeUnrTableFactorReturn NativeUnrTableLimitReturn NativeUnrTableBuildBoundary
  NativeUnrTablePathBorrow NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTableCompared
  NativeUnrTableLastCache NativeUnrTableQueries
  NativeUnrTableSecured NativeUnrTableRecorded NativeUnrTableRegistrationNext NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTablePathValue NativeUnrTablePathState
  NativeKernelLinearValues NativeKernelLinearMembers NativeKernelLinear NativeUnrTablePathStep
  NativeUnrTablePathCoverage NativeUnrTableRegistrationPhysical NativeKernelInterface.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

From CppL Require Import NativeUnrTableBuildFactorResult NativeUnrTableFactorLookup
  NativeUnrTableDepth NativeUnrTablePathMove NativeUnrTablePathConversion
  NativeUnrTableBuildPrefixFlow NativeUnrTableSubtractResult.
From CppL Require NativeUnrTableVariableInsertion NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic
  NativeUnrTablePathContinuation NativeUnrTablePathProduct NativeKernelLinearConstraints
  NativeKernelLinearValueModel NativeKernelLinearSteps.

From CppL Require Import NativeUnrTableFactorMiss NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationPhysical NativeUnrTablePathRank NativeUnrTablePathProduct
  NativeUnrTablePathStep NativeUnrTableRegistrationTerms.
From CppL Require NativeUnrTableVariableLayout NativeKernelLinearRanges NativeUnrBufferClient.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.
From CppL Require Import NativeUnrTablePathWrite NativeUnrTablePathEmplace NativeUnrTableAllocation
  NativeUnrTableRegionUpdate NativeUnrTableCacheTag NativeUnrTableRegistrationNext.
From CppL Require NativeUnrTableLiteralReturn NativeUnrTableCallbacks NativeUnrTableLoan NativeUnrTableDonors.
From CppL Require Import NativeUnrTableSingleReturn NativeUnrTableCoefficientReturn.

Definition bound_started i init es z tau own k K M f ix p ps :=
  let n := S (S (S f)) in let F := Automatic f :: K in
  let L := (f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M in
  exists pre data post site h,
    let target := at_host i tau own h k F in
    let x := (data,(A.outside false site target,0)) in
    es = pre ++ post /\ runs (initial i init) pre x /\ runs x post z /\
    client_at i target (tau,Running k F (State L n)) /\
    stored_terms (fst data) p ps /\ stored_terms (fst data) f [(ix,1%Z)] /\
    outgoing (fst data) = None.

Lemma start_bound : forall i init es z a idx ix,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M f key frame t ty factors kind cur tail cont ret q p ps val rho cmd J held mem,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f in
  let dest := at_host i rho held mem cmd J in
  idx < f -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  p < f -> fetch M (at_cell p) = Some val -> calling (snd z) = Some dest ->
  routed_term i init es z tau own c K M f p ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  pending_expression i init es z \/
  match serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)] with
  | Some err => past_result i init es z tau own (fun _ => k) (Automatic f :: K)
      (State ((f,Cell 0 (enc_expression [] 0)) :: M) (S (S (S f)))) (Thrown err)
  | None => bound_started i init es z tau own k K M f ix p ps
  end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Fresh Index Size Old Get Call
    (prefix & data & post & site & h & Split & Start & Rem & At & Terms).
  destruct (single_to_insert i init es z a idx ix Ready Ow Fit Earlier Prior prefix data post site tau own h K M f
    key frame t ty factors kind cur tail cont ret q rho cmd J held mem Split Start Rem At Fresh Index Size Call)
    as [Done|[Pending|(events & final & x & e & suffix & Length & Prefix & Rest & Move & Safe & StateAt & Ix & Empty & Clear)]];
    [now left|right;now left|right;right].
  set (first := at_host i tau own h c K) in *.
  set (member := single_call f (at_cell idx) k) in *.
  set (F := Automatic f :: K) in *.
  set (request := at_host i tau own final member F) in *.
  set (y := (data,(A.outside false site first,0))) in *.
  set (pt := (x,(A.outside false site request,0))) in *.
  pose proof (routed_join _ _ _ _ _ Start Prefix) as Reach.
  assert (Lt : List.length (prefix ++ events) < List.length es)
    by (rewrite Length,!length_app;cbn [List.length];lia).
  destruct (single_return_at i init (List.length es) Ready Ow Fit Earlier Prior
    (prefix ++ events) x site e suffix z dest tau own final F k M f idx ix
    Lt Reach Rest Call StateAt Ix Size Empty)
    as (fs & r & afterPut & out & saved & Back & Head & Tail & ReturnAt & Save & EndAt &
       Update & (slot & tag & tree & stamp & Addr & Stored & Map) & _).
  assert (Whole : es = ((prefix ++ events) ++ fs) ++ afterPut) by now rewrite Length,Back,app_assoc.
  pose proof (routed_join _ _ _ _ _ Reach Head) as Before.
  unfold single_result in ReturnAt,EndAt,Map.
  destruct (serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
  { exists ((prefix ++ events) ++ fs),r,afterPut,out,saved.
    exact (conj Whole (conj Before (conj Tail (conj ReturnAt EndAt)))). }
  assert (Keep : stored_terms (fst (fst r)) p ps).
  { destruct Terms as (l & g & t0 & Address & Physical & Rows).
    assert (Live : p < NativeUnrTableRouting.clock y).
    { change (p < next (client h) + 0).
      destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. lia. }
    assert (Obj : fetch (memory (src own final)) (at_cell p) = Some val).
    { rewrite StateAt. cbn [memory].
      rewrite NativeCxxLogic.fetch_there by (change (p <> f);lia). exact Get. }
    assert (Short : List.length prefix + List.length events <= List.length es)
      by (rewrite Length,!length_app;lia).
    pose proof (live_terms _ _ _ Ready Ow Fit Earlier prefix _ events pt site first p false site
      (turn (actual i)) tau own final member F _ 0 Start Prefix Short eq_refl Move eq_refl Live Obj) as Frame.
    assert (Quiet : client_suffix (terms p) y events).
    { exists site,first,request. split;[reflexivity|]. split;[exact Move|].
      refine (unchanged_field _ _ _ (terms p) Move _ y site pt eq_refl Prefix Frame).
      rewrite Safe. reflexivity. }
    destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
      _ _ _ Ready Ow Fit Earlier Prior _ _ pt Prefix prefix (terms p) l g t0 Short Start
      (client_table_frame _ _ _ Ready Ow Fit Earlier _ _ _ Prefix _ (terms p) l Start Short Live Quiet)
      Address Physical) as (Found & Present & _).
    rewrite Save. exists l,g,t0. split;[exact Found|]. split;[|exact Rows].
    refine (saved_table _ _ _ _ _ _ _ (proj1 (Update _ Addr)) Found _ Present).
    intro Same. subst l.
    destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
      _ _ _ Ready Ow Fit Earlier Prior (prefix ++ events) x _ tau own final F 137
      [RLoc (terms f);RLoc (at_cell idx);RVal (V_wide 1)] (fun _ => k) Lt Reach eq_refl)
      as (_ & _ & _ & Owned & _).
    pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Found) as Eq.
    unfold same_place in Eq. change (root (terms p)) with p in Eq. change (root (terms f)) with f in Eq.
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Old)) in Eq. discriminate. }
  assert (New : stored_terms (fst (fst r)) f [(ix,1%Z)]).
  { exists slot,tag,tree. split;[rewrite Save;exact Addr|]. split;[exact Stored|].
    pose proof (map_fetch _ _ _ _ _ Map) as View.
    unfold fetch in View. change (root (terms f)) with f in View.
    cbn [fst memory] in View. rewrite NativeCxxHeapLogic.lookup_cons_eq in View.
    change (Some (map_value T_terms (enc_terms [(ix,1%Z)])) = Some (map_value T_terms (rows tree))) in View.
    injection View as Eq. exact (eq_sym Eq). }
  assert (Free : outgoing (fst (fst r)) = None) by (rewrite Save;exact Clear).
  destruct r as [data' state]. cbn [snd] in ReturnAt. subst state.
  exists ((prefix ++ events) ++ fs),data',afterPut,out,saved.
  exact (conj Whole (conj Before (conj Tail (conj EndAt (conj Keep (conj New Free)))))).
Qed.

Definition registered_bound i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists fs cf b ds limits G St ts idx cv result yes no clock T rho tick V x y h,
    let ix := List.length (Linear.svars St) in
    let u := Normalize.rfactors w s fs in
    let J := Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K in
    let ret := after_selected a arg c b final_index idx in
    let body := SSeq (division_selection cv result yes no) SSkip in
    let next := with_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
      ty (NativeUnrTablePathState.factor_slot p) variable_kind None body ret (index_exit Return c) (at_cell clock) tick in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    S d < c /\ S (S c) <= b /\ b < idx /\ idx < clock /\ clock < tick /\
    fits_index ix /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) Linear.empty w s (fst poly)
      j St ts rows /\
    T = (clock,x) :: (idx,y) :: (b,h) :: memory (frame_at a V c true) /\
    NativeKernelLinearMembers.moved a L V /\
    NativeKernelLinear.level_at V a (Nat.pred (Nat.pred fuel_bound)) /\
    NativeKernelLinear.builder_at T a ds limits G (Nat.pred (Nat.pred fuel_bound)) (indexed_state St w s u) /\
    NativeCxxLogic.below tick T /\ fetch T (at_cell idx) = Some (V_index ix) /\
    fetch T (at_cell clock) = Some (enc_of_term u) /\
    bound_started i init es z rho own next J T tick ix (S d) rows.

Lemma register_bound_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem cmd stack, calling (snd z) = Some (at_host i rho held mem cmd stack) ->
  forall own M n F w s poly j g rows term ty f key d tail c,
  value_frame a n F M -> a < d ->
  next_factor i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  recorded_factor i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  pending_expression i init es z \/ registration_failure i init es z a own n F M \/
  registered_bound i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Frame Low
    (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & Launch & _)
    (fs & cf & P & b & ds & limits & G & St & ts & idx & xs & test & ok & bad & result & yes & no & Q & clock &
     Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather &
     Time & Missing & Get & Fits & After & Push & StateR & tree & T & tau & tick &
     Size & Elapsed & Below & Update & StateT & Typed & Index & At).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (J := Automatic clock :: Automatic idx :: frames) in *.
  set (R := (clock,Cell 0 (enc_of_term u)) :: Q) in *.
  set (cont := registration_continuation a arg c b idx test ok bad result yes no clock) in *.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ StateR) as [fields Read].
  set (q := NativeUnrTablePathState.factor_slot p) in *.
  set (cv := conversion_branch test ok bad) in *.
  set (tail0 := SSeq (division_selection cv result yes no) SSkip) in *.
  set (ret := after_selected a arg c b final_index idx) in *.
  assert (Before : S d < c)
    by (exact (running_below _ _ _ _ _ _ _ _ Launch _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))).
  destruct (NativeUnrTableVariableLayout.recorded_layout a L c r P b idx (Cell 0 (enc_typed w s u))
    (Cell 0 (V_index (List.length xs))) Q _ clock (Cell 0 (enc_of_term u)) tree (enc_typed w s u)
    (List.length xs) T Old ltac:(lia) Time ltac:(lia) Debit Push Update)
    as (V & x & y & h & Layout & _ & _ & Move).
  assert (Level : NativeKernelLinear.level_at V a r).
  { pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ StateT) as Fuel.
    rewrite Layout in Fuel. unfold NativeKernelLinear.level_at,frame_at in Fuel. cbn [born memory next] in Fuel.
    rewrite !NativeCxxLogic.fetch_there in Fuel by (cbn [root];lia). exact Fuel. }
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Below Read Typed) as (Bound & _ & Keep & _).
  assert (Ix : fetch T (at_cell idx) = Some (V_index (List.length xs))) by (rewrite Keep by lia;exact Index).
  assert (Term : fetch T (at_cell clock) = Some (enc_of_term u)).
  { rewrite Keep by lia. apply NativeCxxLogic.fetch_here. }
  assert (Expr : fetch T (at_cell (S d)) = Some (enc_expression rows 0)).
  { destruct Move as [cl Put]. rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by (change (root (at_cell (S d))) with (S d);lia).
    unfold fetch. change (root (at_cell (S d))) with (S d).
    rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxLogic.fetch_here. }
  assert (IxLow : idx < tick) by lia.
  assert (OldD : S d < tick) by lia.
  destruct (start_bound i init es z a idx (List.length xs) Ready Ow Fit Earlier Prior tau own J T tick
    (at_cell b) (at_cell (S c)) (RClass 9%positive) ty q variable_kind None tail0 ret
    (index_exit Return c) (at_cell clock) (S d) rows _ rho cmd stack held mem IxLow Ix Fits OldD Expr End At)
    as [Done|[Pending|Next]];[now left|right;now left|right;right].
  destruct (serve (actual i) (S (S tick)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
  - left.
    destruct (level_raise _ _ _ Level) as [W Put].
    pose proof (release_raised (actual i) a V c W r (S (S (S tick))) k K err Old Level Put) as Release.
    rewrite fuel_restored in Put by (vm_compute;reflexivity).
    destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Put) as [[saved SetW] Full].
    refine (failed_factor i init es z a own M n F w s poly g rows term ty f key d j tail tau
      (S (S (S tick))) err W _ End Frame Low _ Full _).
    + rewrite SetW. now apply NativeKernelLinearMembers.moved_step.
    + refine (advance_result _ _ _ _ _ _ _ _ _ _ _ k K (State W (S (S (S tick)))) (Thrown err)
        [] _ End Next _).
      rewrite Layout. apply pass_drop. apply pass_drop. apply pass_drop. apply pass_drop. exact Release.
  - right. exists fs,cf,b,ds,limits,G,St,ts,idx,cv,result,yes,no,clock,T,tau,tick,V,x,y,h.
    rewrite <- Size. split;[exact Pos|]. split;[exact Nonempty|].
    split;[exact Before|]. split;[exact Later|]. split;[exact Time|].
    split;[exact After|]. split;[exact Elapsed|]. split;[exact Fits|]. split;[exact Missing|].
    split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|]. split;[exact Gather|].
    split;[exact Layout|]. split;[exact Move|]. split;[exact Level|]. split;[exact StateT|].
    split;[exact (NativeCxxLogic.below_later _ _ _ Bound Elapsed)|].
    exact (conj Ix (conj Term Next)).
Qed.
