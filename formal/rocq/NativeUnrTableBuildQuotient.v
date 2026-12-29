From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize NativeUnrBufferStack.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathOutcome NativeUnrTableBuildPrefixExit
  NativeUnrTablePathSelector NativeUnrTablePathQuotient NativeUnrTablePathConvertReturn.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableBuildInduction NativeUnrTableBuildOperand NativeUnrTableBuildPrefix
  NativeUnrTableBuildResumeValue NativeUnrTableBuildConvertReturn NativeUnrTableBuildLinks
  NativeUnrTableVariableRejoin NativeUnrTableVariableInvocation NativeUnrTableVariableResult
  NativeUnrTableVariableUnwind NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTableBuildCacheRestore NativeUnrTablePathDuplicate NativeUnrTablePathRemainder
  NativeUnrTablePathDivisionReturn NativeUnrTablePathQuotientExit.
Local Abbreviation depth L := (S (max_term_depth L)).
From CppL Require Import NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
  NativeUnrTableVariableReturn NativeUnrTableVariableLayout NativeUnrTablePathConverted
  NativeUnrTablePathConvertText NativeUnrTablePathRemainderText NativeUnrTablePathWrapPush
  NativeUnrTablePathSingleton NativeUnrBufferReview.
From CppL Require NativeUnrBufferClosures NativeUnrBufferActive LinearConsistency.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

(* Match the exact suffix of define_division once control has passed
   its last table operation. The body determines both the caller's heap
   and the returned expected, including exceptions during cleanup. *)
Lemma division_suffix : forall i sigma own h k K M n a p ds limits G budget St w s op x y
    history base picks cfg entry,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let node := under_caller k K (picks,cfg) in
  let point := staged i picks own entry (snd node) in
  let policy := combine_turns node base (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  through_call i site (table_reply i base) history node ->
  client_at i point node -> scope_on n (snd node) -> live_client cfg -> route cfg ->
  exists suffix tau held u r,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    host_walk point suffix final /\
    through_call i site (table_reply i policy) (history ++ suffix) target /\
    client_at i final target /\
    source i (table_reply i policy) (picks,cfg) suffix (tau,Stopped (NativeUnrTableStack.returned u r)) /\
    NativeKernelLinearMembers.moved a M (memory u) /\
    unit_outcome i a ds limits G budget (division_post ds limits G St w s x y) (history ++ suffix) (memory u) r.
Proof.
  intros * Ow Well At Builder Prim Away Ops OK Fit Prefix Seen Scope Open Code.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Read & _ & Budget).
  assert (Small : (Z.of_nat budget < 4294967296)%Z) by (unfold fuel_bound in Budget;lia).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  set (pi := table_reply i policy). set (E := replying (environment i) pi).
  assert (Divide : Linear.is_division op = true) by (destruct Ops as [->| ->]; reflexivity).
  destruct (proj2 Fit) as (_ & _ & X & Y & _).
  pose proof (NativeKernelLinearLevels.division_at ds limits G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer budget
    M n a St (RLoc p) op w s x y Low (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) Builder Divide Prim Away OK X Y) as Method.
  destruct Method as ([[N d] v|[N d] e| |] & (limit & Stop) & Result); try contradiction.
  all: destruct Result as (cell & Put & Later & Good).
  all: first [set (r := @Normal rv v) | set (r := @Thrown rv e)].
  all: pose proof (evaluated_report E 449 [RLoc (at_cell a);RLoc p] limit (State M n)
    (State N d) r (Stop limit (le_n limit))) as Report.
  all: destruct (project_body i pi sigma own h 449 _ k K M n _ a _ _ N d _ At Obj
    (ex_intro _ cell Put) Later Report) as (full & tau & cl & Charge & Run & Back & body & BodyEq & Body).
  all: pose proof (division_clock i pi sigma a p k K M n op w s x y budget full tau (State N d) r
    Low Prim Read Small (proj1 Run)) as Time.
  all: destruct (invocation_suffix i sigma own h k K M n a 449 [RLoc (at_cell a);RLoc p]
    history base picks cfg entry full tau (State N d) r body n Ow Well At Prefix Seen Scope Open Code
    (Nat.le_succ_diag_r n) Time (ex_intro _ cell Put) Run BodyEq Body) as (suffix & held & -> & Walk & End & Tail).
  all: exists suffix,tau,held,(State N d),r; split; [exact Walk|]; split; [exact Run|];
    split; [exact End|]; split; [exact Tail|]; split; [now exists cell|].
  - destruct Good as [(v' & U & -> & Built & -> & Post)|Bad].
    + left. exists U. exact (conj eq_refl (conj Built Post)).
    + now right.
  - destruct Good as [Storage Level]. split; [exact Storage|]. split; [|exact Level].
    destruct (Charge e eq_refl Storage) as (stamp & j & ns & In & Fault).
    exists stamp,j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

Lemma finish_guard : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg start history base picks entry H d status,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := quotient_stack n k K in let L := division_heap a H n w s x y in
  let here := (picks,ends (finish_quotient n) F (State L d) status) in
  let point := response_point (actual i) picks own entry (finish_quotient n) F status 0 in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  following start history point -> through_call i site (table_reply i base) history here ->
  client_at i point here -> a < n -> NativeKernelLinear.level_at L a r ->
  (status = Normal (accepted VUnit) -> builder_links a L slot gen cq gq xc xg rc rg) ->
  returned_with i site start own k K a r (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Well At Builder Prim Away Ops OK Fit Before Prefix Seen Low Level Links.
  set (cfg := ends (finish_quotient n) (Automatic (quotient_address n) :: short_stack n []) (State L d) status).
  set (node := under_caller k K (picks,cfg)).
  assert (StateEq : here = node) by (destruct status;reflexivity).
  assert (PointEq : point = staged i picks own entry (snd node)) by (destruct status;reflexivity).
  rewrite PointEq in Before,Seen. rewrite StateEq in Prefix,Seen.
  destruct (dropping_locals [quotient_address n] n (Caller k :: K)) as (Slot & No & Stack).
  assert (Code : route cfg).
  { refine (scoped_remainder i k K picks cfg (staged i picks own entry (snd node)) Ow Seen _).
    unfold cfg. destruct status as [v|e]; [|exact Stack].
    refine (conj Stack _). split; [exact I|]. split; [exact I|].
    split; [intro Wrong;vm_compute in Wrong;discriminate|].
    split; [discriminate|]. apply calling_valid.
    - vm_compute. reflexivity.
    - intros. reflexivity.
    - intros _ Wrong. vm_compute in Wrong. discriminate.
    - split; [discriminate|intro;exact I]. }
  assert (Scope : scope_on n (snd node)) by (destruct status;exact Slot).
  assert (Open : live_client cfg) by (destruct status;exact I).
  destruct (division_suffix i sigma own h k K M n a p ds limits G (S r) St w s op x y
    history base picks cfg entry Ow Well At Builder Prim Away Ops OK Fit Prefix Seen Scope Open Code)
    as (suffix & tau & held & [N f] & out & Walk & Run & Back & Local & Move & Good).
  exists (combine_turns node base (turn (actual i))),(history ++ suffix),tau,held,N,f,out.
  split; [exact (extend_client _ _ _ _ _ Before Walk)|]. split; [exact Run|]. split; [exact Back|].
  destruct out as [v|e].
  2: { split; [exact (proj2 (proj2 Good))|discriminate]. }
  destruct Good as [(U & -> & Built & Post)|(err & -> & Core & Fuel)].
  2: { split; [exact Fuel|]. intros out Eq. injection Eq as <-. left. exists err. exact (conj eq_refl (conj Core Move)). }
  split; [exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Built)|].
  intros out Eq. injection Eq as <-. right. exists U.
  split; [reflexivity|]. split; [exact Post|]. split; [exact Built|].
  destruct status as [v|err].
  2: { discriminate (local_exception _ _ _ _ _ _ _ _ _ _ Local No). }
  assert (Base : NativeKernelLinear.level_at H a r).
  { unfold NativeKernelLinear.level_at,L,division_heap,quotient_in,frame_at in Level.
    cbn [born memory next] in Level.
    rewrite !NativeCxxLogic.fetch_there in Level by (cbn [root];unfold quotient_cell,arg_cell;lia).
    exact Level. }
  destruct (level_raise _ _ _ Base) as (Q & Put).
  assert (Finish : passage (actual i) [] cfg (Stopped (Returned (State Q d) v))).
  { unfold cfg,L,division_heap,quotient_in,short_stack. cbn [ends].
    expose_source. apply pass_leave. expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join _ [] _ _ [] _ (release_fuel (actual i) a H n Q r d _ _ Low Base Put) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting. }
  destruct (local_path_result i (combine_turns node base (turn (actual i))) picks cfg
    suffix tau (State N f) (Normal (accepted VUnit)) [] (State Q d) (Normal v) Local Finish)
    as (_ & Same & Value & _).
  injection Value as <-. injection Same as -> _.
  assert (Drop : NativeUnrTableBuildCacheRestore.retained a L H).
  { unfold L,division_heap,quotient_in,frame_at. cbn [born memory next]. apply retain_fields.
    all: rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;unfold quotient_cell,arg_cell;lia);reflexivity. }
  destruct (Links eq_refl) as (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Vars & Table & Small & Read & Cache & Range).
  destruct Drop as (CX & CR & CV & _ & CD).
  destruct (retain_fuel _ _ _ _ Put) as (DX & DR & DV & _ & DD).
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  split; [exact (DV _ _ _ _ _ (CV _ _ _ _ _ Vars))|].
  split; [exact Table|]. split; [exact Small|].
  split; [exact (eq_trans DD (eq_trans CD Read))|].
  exact (conj (DX _ _ _ _ _ (CX _ _ _ _ _ Cache)) (DR _ _ _ _ _ (CR _ _ _ _ _ Range))).
Qed.

Lemma guard_response : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg start history base picks entry H d status call stack N clock prior cost,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := quotient_stack n k K in let L := division_heap a H n w s x y in
  let here := (picks,ends call stack (State N clock) prior) in
  let point := response_point (actual i) picks own entry call stack prior 0 in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  following start history point -> through_call i site (table_reply i base) history here ->
  client_at i point here -> a < n -> NativeKernelLinear.level_at L a r ->
  passage (actual i) cost (snd here) (ends (finish_quotient n) F (State L d) status) ->
  (status = Normal (accepted VUnit) -> builder_links a L slot gen cq gq xc xg rc rg) ->
  returned_with i site start own k K a r (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Well At Builder Prim Away Ops OK Fit Before Prefix Seen Low Level Pass Links.
  destruct (response_progress i site history base picks own entry call stack N clock prior
    (finish_quotient n) F (State L d) status cost Prefix Seen Pass)
    as (es & evs & final & Charge & Paid & Walk & Run & End).
  exact (finish_guard i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg start (history ++ es) base picks final H d status
    Ow Well At Builder Prim Away Ops OK Fit
    (extend_part _ _ _ _ _ _ Before (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Charge)))
    Run End Low Level Links).
Qed.

(* The value and range tables do not change during the guard insertion. *)
Lemma guard_cache : forall a M H ds limits G r St w s x y X mx xc xg xt C mc rc rg ct,
  let U := Linear.with_div St w s (quotient w s x y) in
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  NativeKernelLinear.builder_at H a ds limits G r U ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_link a H X mx xc xg xt /\ range_link a H C mc rc rg ct.
Proof.
  intros * Old New Cache Ranges.
  split.
  - destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Old) as
      (g & pc & pl & lv & hints & vt & xs & dt & rt & Look & (_ & Var1 & Cache1 & _) & _).
    destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ New) as
      (g' & pc' & pl' & lv' & hints' & vt' & ys & dt' & rt' & Read & (_ & Var2 & Cache2 & Div2 & _) & _).
    destruct (same_builder_rows U U vt xs dt' vt' ys dt' eq_refl eq_refl eq_refl
      Var1 Cache1 Div2 Var2 Cache2 Div2) as (_ & -> & _).
    unfold cache_link,values_field,fetch in Cache |- *. cbn [root NativeCxxValue.member at_cell] in Cache |- *.
    rewrite Look in Cache. rewrite Read. exact Cache.
  - unfold range_link,ranges. now rewrite (builder_ranges _ _ _ _ _ _ _ _ _ _ Old New eq_refl).
Qed.

Lemma guard_recorded : forall St w s x y,
  let t := quotient w s x y in
  Linear.mem_div (Linear.sdivs (Linear.with_div St w s t)) w s t = true.
Proof.
  intros. cbn [Linear.sdivs Linear.with_div]. rewrite NativeKernelLinearValues.mem_div_app.
  cbn [Linear.mem_div]. now rewrite LinearConsistency.key_eqb_refl,orb_true_r.
Qed.

Lemma guarded_quotient : forall ds limits G St w s x y U ix extra,
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  accounted St -> cache_room extra St ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) ->
  accounted U /\ cache_room extra U /\ Linear.mem_div (Linear.sdivs U) w s t = true.
Proof.
  intros * [OK Before] Space (l & Result).
  specialize (Result (S (S l)) ltac:(lia)).
  destruct (quotient_prefix (signature_of ds) (body_of ds) G (depth limits) (S (S l)) St w s x y U ix
    (proj1 (proj2 (translation_accounts _ _ _ _ _))) OK Result) as (Valid & More & New & Count).
  split; [exact (conj Valid (account_next _ _ _ Before More New))|].
  split; [rewrite <- (Nat.add_0_r extra); exact (cache_after _ _ _ _ Space Count)|].
  assert (Recorded : Linear.mem_div (Linear.sdivs V) w s t = true).
  { exact (guard_recorded St w s x y). }
  destruct (Linear.find_var (Linear.svarmap V) w s t) as [j|] eqn:Find.
  - change (Linear.find_var (Linear.svarmap V) w s (Normalize.rfactors w s [t]) = Some j) in Find.
    cbn [Linear.variable] in Result. rewrite Find in Result. injection Result as <- _. exact Recorded.
  - rewrite (NativeKernelLinearVariable.variable_new_model (signature_of ds) (body_of ds) G (depth limits)
      (S l) V w s [t] t eq_refl Find) in Result.
    unfold t,quotient in Result. rewrite Nat.eqb_refl,Bool.eqb_reflx in Result.
    cbn [Linear.is_division andb Linear.define_division] in Result.
    assert (Same : Linear.sdivs (NativeKernelLinearVariable.variable_registered V w s t) = Linear.sdivs V)
      by (destruct w;reflexivity).
    unfold t,quotient in Same,Recorded. rewrite Same,Recorded in Result.
    injection Result as <- _. rewrite Same. exact Recorded.
Qed.


Lemma rejected_guard : forall E d err, rejected_type E d err <> Normal (accepted VUnit).
Proof.
  intros. unfold rejected_type. destruct (owns_storage err);[destruct (serve E (S d) 0 (copy_needs err))|];discriminate.
Qed.

Theorem guard_to_rest : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := quotient_stack n k K in
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  accounted St -> cache_room extra St ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  resumes i site n done ->
  first_recursive i site (first,[]) own prior k K a p n (S r) w s x y cq gq tree 0 D m slot gen vt
    (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
  returned_with i site (first,[]) own k K a r
    (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg) \/
  (Linear.mem_div (Linear.sdivs St) w s t = false /\
   exists policy es tau saved N d ix tail U,
    let call := checked_callback a p n tail (quotient_result true (V_index ix)) in let node := at_host i tau own saved call F in
    remainder_site tail /\ followed first es node /\
    kept_input a p n w s x y N /\ NativeKernelLinear.builder_at N a ds limits G r U /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) /\
    accounted U /\ cache_room extra U /\ Linear.mem_div (Linear.sdivs U) w s t = true /\
    builder_links a N slot gen cq gq xc xg rc rg /\
    rest_trace i site (node,es) policy tau own k K a p n r N d (V_index ix) tail w s x y
      ds limits G U false cq gq D m slot gen vt done).
Proof.
  intros * Ow Well At Builder Prim Ops Account Space Cache Ranges Resume
    (fuel & L & Eq & ((Missing & Model) & Kept) &
     plan & history & picks & entry & f & tr & dt & g & A & B & method & j & z & ret & fields &
     Rows & Copy & Paid & (before & Split & Walk) & (Run & Here & Link & Count & Vars) &
     _ & _ & _ & TypeAt & _ & _ & Away & _ & _ & Callback & _).
  injection Eq as <-. change (history = before) in Split. subst before.
  destruct (checked_site _ _ _ _ Callback) as (tail & Site & ->).
  pose proof Kept as (Low & _ & _ & _ & OK & Fit).
  destruct (guard_cache a M L ds limits G r St w s x y X mx xc xg xt C mc rc rg ct
    Builder Model Cache Ranges) as (Live & Present).
  set (call := checked_callback a p n tail).
  destruct (vector_invoked i picks own entry call F L (S (S f)) a p ds limits G r V w s Syntax.OQuot x y
    D m slot gen vt cq gq tr dt g A B method j X mx xc xg xt C mc rc rg ct
    Ow Well Here Model TypeAt Away OK Fit (or_introl eq_refl) (guard_recorded St w s x y)
    Link Count Vars Live Present)
    as (chosen & more & tau & saved & [N d] & result & Path & Local & Seen & Move & Later & Good & Links).
  set (policy := combine_turns (picks,Running (Invoke 443 (prepared_args a p w s x y) call) F
    (State L (S (S (S f))))) plan chosen).
  pose proof (join_same _ _ _ _ _ _ _ _ Run Local
    ltac:(destruct result;intros [Lost|Lost];discriminate)) as Full.
  pose proof (repeated_input _ _ _ _ _ _ _ _ _ Kept Move) as Input.
  pose proof Input as (_ & (H & Shape) & _). cbn [memory] in Shape.
  assert (Trail : following (first,[]) (history ++ more)
      (response_point (actual i) tau own saved call F result 0)).
  { destruct Path as (events & Acts & Price).
    exact (extend_part _ _ _ _ _ _ (ex_intro _ history (conj eq_refl Walk)) Acts Price). }
  destruct result as [out|e].
  - destruct Good as [(v & U & -> & Built & ix & -> & Event)|(err & -> & Core & Level)].
    + right. split; [exact Missing|].
      destruct (guarded_quotient ds limits G St w s x y U ix extra Account Space Event) as (Ready & Room & Recorded).
      exists policy,(history ++ more),tau,saved,N,d,ix,tail,U.
      split; [exact Site|]. split.
      { destruct Trail as (es & Eq & Before). change (history ++ more = es) in Eq. subst es. exact Before. }
      split; [exact Input|]. split; [exact Built|]. split; [exact Event|].
      split; [exact Ready|]. split; [exact Room|]. split; [exact Recorded|].
      assert (Consistent : LinearConsistency.consistent V).
      { eapply (LinearConsistency.consistent_same St); [reflexivity .. |exact (proj1 Account)]. }
      pose proof (NativeKernelLinearSteps.variable_fits _ _ _ _ _ _ _ _ _ _
        Consistent (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Built) Event) as Fits.
      split; [apply (Links ix);unfold as_index;now rewrite (NativeKernelLinearMembers.convert_index _ Fits)|].
      exact (ready_rest i site policy (history ++ more) tau own saved k K a p n d (V_index ix) tail w s x y
        ds limits G U false cq gq D m slot gen vt done r N Input Built I Full Seen Resume).
    + left. subst N.
      refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
        slot gen cq gq xc xg rc rg (first,[]) (history ++ more) policy tau saved H (rejection_clock d err)
        (rejected_type (actual i) d err) call F _ d (Normal (quotient_result false err)) (rejection_cost d err)
        Ow Well At Builder Prim Away Ops OK Fit Trail Full Seen Low Level
        (quotient_rejected _ _ _ _ _ _ _ _ _ Core) _).
      intro Eq. exact (False_rect _ (rejected_guard _ _ _ Eq)).
  - left. subst N. destruct Good as (_ & _ & Level).
    exact (finish_guard i sigma own h k K M n a p ds limits G r St w s op x y
      slot gen cq gq xc xg rc rg (first,[]) (history ++ more) policy tau saved H d (Thrown e)
      Ow Well At Builder Prim Away Ops OK Fit Trail Full Seen Low Level ltac:(discriminate)).
Qed.
