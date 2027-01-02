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

Definition bound_started origin i init es z tau own k K M f ix p ps :=
  let n := S (S (S f)) in let F := Automatic f :: K in
  let L := (f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M in
  exists pre data post site h,
    let target := at_host i tau own h k F in
    let x := (data,(A.outside false site target,0)) in
    terms_only i init origin pre /\
    es = pre ++ post /\ runs (initial i init) pre x /\ runs x post z /\
    client_at i target (tau,Running k F (State L n)) /\
    stored_terms (fst data) p ps /\ stored_terms (fst data) f [(ix,1%Z)] /\
    outgoing (fst data) = None.

Lemma start_bound : forall origin i init es z a idx ix,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M f key frame t ty factors kind cur tail cont ret q p ps val rho cmd J held mem,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f in
  let dest := at_host i rho held mem cmd J in
  idx < f -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  p < f -> fetch M (at_cell p) = Some val -> calling (snd z) = Some dest ->
  read_at i init es z tau own c K M f (fun pre R => pre = origin /\ stored_terms R p ps) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  pending_expression i init es z \/
  match serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)] with
  | Some err => past_result i init es z tau own (fun _ => k) (Automatic f :: K)
      (State ((f,Cell 0 (enc_expression [] 0)) :: M) (S (S (S f)))) (Thrown err)
  | None => bound_started origin i init es z tau own k K M f ix p ps
  end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Fresh Index Size Old Get Call
    (prefix & data & post & site & h & Split & Start & Rem & At & <- & Terms).
  destruct (single_to_insert i init es z a idx ix Ready Ow Fit Earlier Prior prefix data post site tau own h K M f
    key frame t ty factors kind cur tail cont ret q rho cmd J held mem Split Start Rem At Fresh Index Size Call)
    as [Done|[[Pending _]|(events & final & x & e & suffix & Length & Prefix & Rest & Move & Safe & StateAt & Ix & Empty & Clear)]];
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
       Update & (slot & tag & tree & stamp & Addr & Stored & Map) & from & FoundAt & Text).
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
  split.
  { refine (through_join _ _ _ (prefix ++ events) _ _ _ _).
    - exact (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ site eq_refl) Move).
    - refine (through_member i init (prefix ++ events) _ _ from fs out _ tau own final F 137
        [RLoc (terms f);RLoc (at_cell idx);RVal (V_wide 1)] (fun _ => k)
        terms_receiver Reach eq_refl eq_refl _ FoundAt Text).
      right. exists f. eexists. reflexivity. }
  exact (conj Whole (conj Before (conj Tail (conj EndAt (conj Keep (conj New Free)))))).
Qed.

Definition registered_bound open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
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
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows /\
    T = (clock,x) :: (idx,y) :: (b,h) :: memory (frame_at a V c true) /\
    NativeKernelLinearMembers.moved a L V /\
    NativeKernelLinear.level_at V a (Nat.pred (Nat.pred fuel_bound)) /\
    NativeKernelLinear.builder_at T a ds limits G (Nat.pred (Nat.pred fuel_bound)) (indexed_state St w s u) /\
    NativeCxxLogic.below tick T /\ fetch T (at_cell idx) = Some (V_index ix) /\
    fetch T (at_cell clock) = Some (enc_of_term u) /\
    exists origin, current_variables open_case i init es z a V origin /\
      bound_started origin i init es z rho own next J T tick ix (S d) rows.

Lemma register_bound_in_run : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem cmd stack, calling (snd z) = Some (at_host i rho held mem cmd stack) ->
  forall own M n F w s poly j g rows term ty f key d tail c,
  value_frame a n F M -> a < d ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  recorded_factor open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  pending_expression i init es z \/
  registered_bound open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End. intros * Frame Low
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
  destruct At as (anchor & dataAt & afterAt & outAt & liveAt & Split & BeforeAt & Remaining & Current & [TermsAt Guard]).
  destruct (start_bound anchor i init es z a idx (List.length xs) Ready Ow Fit Earlier Prior tau own J T tick
    (at_cell b) (at_cell (S c)) (RClass 9%positive) ty q variable_kind None tail0 ret
    (index_exit Return c) (at_cell clock) (S d) rows _ rho cmd stack held mem IxLow Ix Fits OldD Expr End
    ltac:(exists anchor,dataAt,afterAt,outAt,liveAt;exact (conj Split (conj BeforeAt (conj Remaining
      (conj Current (conj eq_refl TermsAt)))))))
    as [Done|[Pending|Next]];[now left|right;now left|right;right].
  destruct (serve (actual i) (S (S tick)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|] eqn:Cost.
  - exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (serve_kind _ _ _ _ _ Cost) Next).
  - exists fs,cf,b,ds,limits,G,St,ts,idx,cv,result,yes,no,clock,T,tau,tick,V,x,y,h.
    rewrite <- Size. split;[exact Pos|]. split;[exact Nonempty|].
    split;[exact Before|]. split;[exact Later|]. split;[exact Time|].
    split;[exact After|]. split;[exact Elapsed|]. split;[exact Fits|]. split;[exact Missing|].
    split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|]. split;[exact Gather|].
    split;[exact Layout|]. split;[exact Move|]. split;[exact Level|]. split;[exact StateT|].
    split;[exact (NativeCxxLogic.below_later _ _ _ Bound Elapsed)|].
    split;[exact Ix|]. split;[exact Term|]. exists anchor. split;[|exact Next].
    refine (current_layout _ _ _ _ _ _ _ _ _ Guard _ _ _).
    all: rewrite Layout; unfold frame_at; cbn [born memory next];
      rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity.
Qed.

From CppL Require Import NativeUnrTablePathBound
  NativeUnrTablePathCoverage NativeUnrTableConstraintRange NativeUnrTableBuildOutside.
From CppL Require NativeUnrTableVariableSelect NativeUnrTableRegistrationClient.
From CppL Require Import NativeUnrTableBuildLimitText NativeUnrTableRegistrationConstrain.
Import BodySteps.

Definition factor_resumed open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  exists U, NativeKernelLinearMembers.moved a M U /\ save_input a d key U w s /\
    factor_index open_case prefix_rows i init es z a own U n F w s poly j g rows term ty f key d tail c.

Lemma rejoin_factor : forall (open_case : Prop) prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall a own M n F w s poly j g rows term ty f key d tail c tau N b ix,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  save_input a d key M w s -> a < d -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.polynomial_fits w s poly ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  fits_index ix -> S (S c) <= b ->
  live_index_at ix i init es k K c N b ->
  tracked_term open_case i init es z a N tau own (k (as_index ix)) K N b (S d) rows ->
  factor_resumed open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier. intros * Input Low Apart OK Poly
    (pre & data & site & sigma & h & suffix & fs & cf & Cut & Start & Rem & At & Terms & Pos & Nonempty &
     Mono & Ty & ds & limits & G & St & ts & Model & Paid & Room & Gather)
    Index Time Live Past.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (q := NativeUnrTablePathState.factor_slot p).
  assert (Arg : fetch L q = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (Size & Good & Small & _).
  destruct (indexed_in_run ix _ _ _ Ready Ow Fit Earlier pre _ false site sigma own h k K L c a ty q
    ds limits G _ St w s fs N b ltac:(rewrite Cut,length_app;lia) Start eq_refl At Model Ty Apart OK
    Arg ltac:(change (d <> a);lia) Nonempty Size Good (indexed_factor_injective ix Index env (prepared_exit n)
      d w j (Some tail)) Live) as [(cl & Change) (B & State & r & Steps)].
  set (U := update a cl M).
  assert (Eq : N = expression_cells U d w s poly g rows 0).
  { rewrite Change. unfold L,expression_cells. rewrite !NativeCxxHeapLogic.update_cons_ne by lia. reflexivity. }
  rewrite Eq in State,Past.
  pose proof (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
    (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ State ltac:(lia)) Low) as After.
  pose proof (proj2 (proj1 (proj2 (translation_accounts _ _ _ _ r)) _ _ _ _ _ _
    (Steps r (le_n r)) (proj1 Paid))) as Growth.
  pose proof (cache_after 0 0 St B Room Growth) as Room'.
  destruct (NativeKernelLinearValueModel.gathered_next _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _ (proj1 accounted_empty)
    (proj2 (proj2 (proj2 Poly))) _ _ _ _ _ _ _ _ Gather Pos (ex_intro _ r Steps) Index
    (NativeKernelLinearSteps.centered_wide _ _ _ OK (NativeKernelLinearSteps.residue_wide _ _ _ OK Small)))
    as [Absent Next].
  exists U. split;[now exists cl|]. split.
  - destruct Input as (Old & Below & ds0 & limits0 & G0 & St0 & t & Builder & _ & Valid & Key).
    split;[exact Old|]. split;[exact (NativeCxxHeapLogic.below_update _ _ _ _ Below)|].
    exists ds,limits,G,B,t. split;[exact After|]. split;[exact Room'|]. split;[exact Valid|].
    assert (Other : key <> a).
    { intros ->. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Get].
      rewrite Key in Get. discriminate. }
    unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Key.
  - exists tau,b,ix,fs,cf. split;[exact Pos|]. split;[exact Time|]. split;[exact Index|].
    split;[exact Absent|]. split.
    2: { destruct Past as (prefix & D & post & out & live & Split & Beg & Rest & Here & [Saved Now]).
         exists prefix,D,post,out,live. exact (conj Split (conj Beg (conj Rest (conj Here (conj Saved
           (current_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State After eq_refl eq_refl eq_refl Now)))))). }
    exists ds,limits,G,B,(ts ++ [(ix,Linear.centered w cf)]). split;[exact State|].
    split;[exact (accounted_variable _ _ _ _ _ _ _ _ _ _ _ (Steps r (le_n r)) Paid)|].
    exact (conj Room' Next).
Qed.

Lemma return_indexed : forall (open_case : Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own k K a ty q n f idx b sf cv result yes no w s parts ix
    R r x y t cell d p gen ps dest,
  let arg := borrowed ty q in
  let cont := after_selected a arg n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  a < n -> n < f -> f < idx -> idx < b -> b < sf -> NativeKernelLinear.level_at R a r ->
  a < p -> p < n -> lookup p R = Some (Cell gen (enc_expression ps 0)) ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  branch w s parts = Direct ->
  calling (snd z) = Some dest -> tracked_term open_case i init es z a R tau own cmd F M d p ps ->
  exists V h, S (S n) <= h /\ live_index_at ix i init es k K n V h /\
    tracked_term open_case i init es z a V tau own (k (as_index ix)) K V h p ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Low Key Before Fresh Last Level Old Small Kept
    Path Term Facts Index FitIx TypeAt Nonempty Size Good DirectCase End
    (pre & data & post & out & held & Cut & Beg & Tail & At & [Terms Current]).
  set (done := fun v => Leave (Leave (ret (CReturn v)))).
  destruct (direct_path i tau own held a ty q n f idx b sf cv result yes no M d F w s parts ix
    Path Term Facts Index FitIx TypeAt Nonempty Size Good DirectCase At)
    as (h & events & saved & Seen & Course & Walk).
  destruct (client_prefix _ _ _ Walk data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  assert (Len : es = (pre ++ events) ++ suffix) by now rewrite Cut,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg Steps) as Start.
  assert (Time : S (S n) <= h).
  { pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Bound.
    unfold M in Bound. do 4 apply NativeKernelOrderedTableInsert.below_tail in Bound.
    exact (Bound (S n) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  assert (Have : lookup p M = Some (Cell gen (enc_expression ps 0))).
  { unfold M,frame_at. cbn [born memory next]. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Kept. }
  destruct (level_raise _ _ _ Level) as [V Put]. exists V,h. split;[exact Time|]. split.
  { refine (record_index_at ix i init es z a tau own k K n f idx b sf x y t cell R r V h Low Level Put _).
    eexists (pre ++ events),_,suffix,out,saved.
    exact (conj Len (conj Start (conj Rest (conj eq_refl Seen)))). }
  assert (After : stored_terms (fst final) p ps).
  { exact (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data out events _ tau own held cmd F M d
      tau saved (done (as_index ix)) F M h Beg Steps ltac:(rewrite Cut,Parts,!length_app;lia)
      eq_refl At Seen (Course _) Walk p gen _ ps 0 Have Have Terms). }
  pose proof (passage_stack (actual i) [] _ _ k K (NativeUnrTableVariableLayout.returned_locals
    (actual i) a R n r V f t idx y b x sf cell h (as_index ix) Low Level Put)) as Exit.
  assert (Get : lookup p V = Some (Cell gen (enc_expression ps 0))).
  { rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ p Put ltac:(change (p <> a);lia)).
    exact Kept. }
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior (pre ++ events) final out suffix tau own saved
    F M h p gen _ ps 0 (done (as_index ix)) (k (as_index ix)) K V h [] dest Len Start Rest End Seen Have Get After Exit)
    as (before & D & after & live & Flow & Cut2 & Beg2 & Rem2 & At2 & Saved).
  exists before,D,after,out,live. refine (conj Cut2 (conj Beg2 (conj Rem2 (conj At2 (conj Saved _))))).
  refine (current_reads _ _ _ _ _ _ _ _ _ _ Flow).
  refine (current_reads _ _ _ _ _ _ _ _ _ _ (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk)).
  refine (current_layout _ _ _ _ _ _ _ _ _ Current _ _ _).
  all: lazymatch goal with |- fetch _ ?slot = _ =>
    exact (NativeUnrTablePathStep.plain_sibling slot (NativeKernelLinearRanges.fuel_place a)
      _ _ _ _ eq_refl eq_refl eq_refl Put) end.
Qed.

Definition selection_required w s (poly : Normalize.poly) j :=
  w <> 0 \/ exists fs cf, nth_error (fst poly) j = Some (fs,cf) /\ branch w s fs <> Direct.

Lemma resume_unbounded : forall (open_case : Prop) prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest a own M n F w s poly j g rows term ty f key d tail c,
  calling (snd z) = Some dest -> save_input a d key M w s -> a < d -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.polynomial_fits w s poly ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  registered_bound open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  selection_required w s poly j \/ factor_resumed open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Input Low Away OK Poly Entry
    (fs & cf & b & ds & limits & G & St & ts & idx & cv & result & yes & no & clock & T & tau & tick & V & x & y & h &
     Pos & Nonempty & Before & Later & Old & Fresh & Active & Fits & Missing & Builder & Paid & Room & Gather &
     Layout & Move & Level & Model & Bound & Index & Term & origin & Known & pre & data & post & out & live &
     Flow & Cut & Beg & Rem & At & Terms & Single & Clear).
  destruct w as [|w];[|left;left;discriminate]. destruct s;[|discriminate].
  destruct (branch 0 true fs) eqn:DirectCase.
  2,3: left;right;exists fs,cf;split;[exact Pos|rewrite DirectCase;discriminate].
  right.
  set (env := prepared_env a term ty n f key) in *.
  set (K := expression_stack d F) in *.
  set (k := factor_callback env (prepared_exit n) d 0 j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (q := NativeUnrTablePathState.factor_slot p) in *.
  set (arg := borrowed ty q) in *.
  set (L := expression_cells M d 0 true poly g rows 0) in *.
  set (ix := List.length (Linear.svars St)) in *.
  set (J := Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K) in *.
  set (cont := after_selected a arg c b final_index idx) in *.
  set (ret := index_exit Return c) in *.
  set (body0 := SSeq (division_selection cv result yes no) SSkip) in *.
  set (boundOp := with_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    ty q variable_kind None body0 cont ret (at_cell clock) tick) in *.
  set (op := select_code a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive) ty q
    (at_cell clock) (at_cell tick) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v)))).
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)) in *.
  set (U := (tick,cell) :: T) in *.
  set (B := Automatic tick :: J) in *.
  set (d0 := S (S (S tick))) in *.
  pose proof Entry as (prefix & original & site & sigma & h0 & suffix & parts & coef & _ & _ & _ & Launch &
    _ & Found & _ & Mono & Ty & _).
  rewrite Pos in Found. injection Found as <- <-.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty (running_below _ _ _ _ _ _ _ _ Launch)) as Young.
  assert (Arg : fetch L q = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (Size & Good & _).
  destruct Move as [cl Put].
  assert (Retain : forall l val, root l <> a -> root l < c ->
    fetch L l = Some val -> fetch U l = Some val).
  { intros l val Apart Recent Get.
    unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite Put,NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Get. }
  assert (Kept : lookup (S d) V = Some (Cell g (enc_expression rows 0))).
  { rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Held : lookup (S d) U = Some (Cell g (enc_expression rows 0))).
  { unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Kept. }
  pose proof (Retain _ _ Away Young Ty) as Typed.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Build].
  assert (Has : fetch U (at_cell a) = Some (VObj C_Builder fields)).
  { unfold U. rewrite NativeCxxLogic.fetch_there by (change (a <> tick);lia). exact Build. }
  destruct (bound_start ClientOnly (actual i) U d0 a (at_cell idx) (at_cell b) (at_cell (S c))
    (RClass 9%positive) ty q variable_kind None body0 cont ret (at_cell clock) tick B fields Has)
    as (resume & Resume & Initial).
  pose proof (proj1 (resume_after_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    ty q cv result yes no SSkip cont ret clock tick resume Resume (actual i) B U d0)) as Selected.
  assert (Text : passage (actual i) [] (Running boundOp B (State U d0)) (Running op B (State U (S d0)))).
  { refine (passage_join _ [] _ _ [] _ (recording_cost _ _ _ _ Initial) _).
    exact (passage_join _ [] _ _ [] _ (zero_limit (actual i) U d0 a (at_cell tick) ty [(ix,1%Z)] 0
      resume B (NativeCxxLogic.fetch_here _ _ _ [] _) Typed) Selected). }
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data out post tau own live
    B U d0 (S d) g _ rows 0 boundOp op B U (S d0) [] dest Cut Beg Rem End At Held Held Terms Text)
    as (before & D & after & saved & ReadFlow & Now).
  assert (Have : forall l val, fetch T l = Some val -> fetch U l = Some val).
  { intros l val Read. unfold U. rewrite NativeCxxLogic.fetch_there;[exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Bound)). }
  subst T.
  destruct Now as (Split & Beg2 & Rest & Seen & Saved).
  destruct (return_indexed open_case i init es z Ready Ow Fit Earlier Prior tau own k K a ty q c b idx clock tick
    cv result yes no 0 true fs ix V _ x y h cell (S d0) (S d) g rows dest ltac:(lia) ltac:(lia)
    Old Fresh Active Level ltac:(lia) Before Kept ltac:(discriminate) (Have _ _ Term)
    (Retain q _ ltac:(change (d <> a);lia) ltac:(change (d < c);lia) Arg)
    (Have _ _ Index) Fits Typed Nonempty Size Good DirectCase End
    ltac:(exists before,D,after,out,saved; exact (conj Split (conj Beg2 (conj Rest (conj Seen (conj Saved
      (current_reads open_case _ _ _ _ _ _ _ _ (current_through open_case _ _ _ _ _ _ _ _ Known Flow) ReadFlow))))))))
    as (N & time & Elapsed & Live & Done).
  exact (rejoin_factor open_case prefix_rows i init es z Ready Ow Fit Earlier a own M n F 0 true poly j g rows term ty f key d
    tail c tau N time ix Input Low Away OK Poly Entry Fits Elapsed Live Done).
Qed.
