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
From CppL Require Import NativeUnrTableBuildRunFinish NativeUnrTableBuildRunValue NativeUnrTableBuildRemainder NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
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


(* Dividend and nonliteral divisor call the same value member after
   define_division has consumed one level. Keep the actual copy charges
   on the physical path while composing the two source policies. *)
Lemma division_operand : forall i origin first plan pre sigma own h k K M n a term ty ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg extra,
  let cmd := builder_value a term ty k in
  let site := (sigma,Running cmd K (State M n)) in let node := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> copy_walk (actual i) first pre node ->
  through_call i origin (table_reply i plan) pre site -> client_at i node site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg r ->
  exists base history tau held N d result,
    let target := (tau, ends k K (State N d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    copy_walk (actual i) first history final /\
    through_call i origin (table_reply i base) history target /\ client_at i final target /\
    value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
      M n a ds limits G r St slot gen cq gq xc xg rc rg N d result.
Proof.
  intros * Ow Fit Prefix Before At Start Account Input Apart Size TypeAt Away Width
    (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Vars & Table & Low & Div & Cache & Ranges)
    Room Max Smaller.
  assert (Call : complete_value i own site node k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg).
  { destruct (value_progress_width i sigma own h k K M n a term ty ds limits G r St x w s
      D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
      Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max)
      as [Done|Waiting]; [now apply copied_value|].
    exact (Smaller site node k K M n term ty St x w s extra (le_n n) Start Room Max Waiting). }
  destruct Call as (chosen & more & tau & held & N & d & result & Path & Run & Seen & _ & StateAt).
  exists (combine_turns site plan chosen),(pre ++ more),tau,held,N,d,result.
  split; [exact (copy_join _ _ _ _ _ _ Prefix Path)|]. split.
  - eapply join_same; [exact Before|exact Run|destruct result;intros [Lost|Lost];discriminate].
  - exact (conj Seen StateAt).
Qed.

Local Abbreviation dividend_heap N d f ix iy :=
  (quotient_store (quotient_store N d (V_index ix)) f (V_index iy)).
Local Abbreviation dividend_stack n d f k K :=
  (Automatic f :: Automatic d :: quotient_stack n k K).

Theorem guard_dividend : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done A method j,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  resumes i site n done ->
  first_recursive i site (first,[]) own prior k K a p n (S r) w s x y cq gq tree 0 D m slot gen vt
    (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
  waiting_closed i own a ds limits G slot gen cq gq A method j xc xg rc rg r ->
  returned_with i site (first,[]) own k K a r
    (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg) \/
  (Linear.mem_div (Linear.sdivs St) w s t = false /\
   exists policy es tau saved N d ix tail U R f iy ret Y tick result,
    let stack := dividend_stack n d f k K in let L := dividend_heap N d f ix iy in
    let dest := (tau, ends ret stack (State Y tick) result) in
    let final := response_point (actual i) tau own saved ret stack result 0 in
    remainder_site (dividend_prefix tail) /\ dividend_callback a p n d f tail ret /\
    copy_walk (actual i) first es final /\
    through_call i site (table_reply i policy) es dest /\ client_at i final dest /\
    a <> d /\ d < f /\ a < f /\ kept_input a p n w s x y N /\
    (exists tag, fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y])) /\
    NativeKernelLinear.builder_at L a ds limits G r R /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel U w s [remainder_term w s x y]) (R,iy) /\
    value_state (NativeKernelLinearMembers.value_good ds limits G R x w s)
      L (S (S f)) a ds limits G r R slot gen cq gq xc xg rc rg Y tick result).
Proof.
  intros * Ow Well At Builder Prim Ops Account Space Max Cache Ranges Resume Fresh Smaller.
  destruct (guard_variables i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done A method j
    Ow Well At Builder Prim Ops Account Space Cache Ranges Resume Fresh)
    as [Done|(Missing & plan & head & picks & entry & N & d & ix & tail & U & R & f & iy &
      Site & Before & Full & Here & Apart & Earlier & Kept & (tag & Get) & Model & Quot & Rem & Ready & Room &
      (D' & m' & vt' & B & tr & Y & my & yt & C' & mc' & ct' & Vars & Table & Below & Read & Saved & Range))].
  { now left. }
  set (H := quotient_store N d (V_index ix)). set (L := dividend_heap N d f ix iy).
  set (J := Automatic d :: quotient_stack n k K). set (F := Automatic f :: J).
  pose proof (running_below _ _ _ _ _ _ _ _ Here) as Bound.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  assert (Older : a < f) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Bound).
  assert (Live : NativeKernelLinear.builder_at L a ds limits G r R)
    by exact (builder_above _ _ _ _ _ _ _ _ _ Model Older).
  assert (HereP : fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
  { unfold L,quotient_store. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Bound)). }
  destruct (primitive_parts _ _ _ _ _ _ _ HereP) as (Ty & Args).
  pose proof HereP as Version. unfold fetch in Version.
  destruct (lookup (root p) L) as [cl|] eqn:Found; [|discriminate].
  destruct (current p cl) eqn:Current; [|discriminate].
  assert (Built : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L,quotient_store. rewrite NativeCxxLogic.fetch_there; [exact Obj|exact (Nat.lt_neq _ _ Older)]. }
  destruct (read_dividend (actual i) a p n d tail f H J (V_index iy) x y cl fields Args Found Current Built)
    as (ret & Callback & Text).
  set (arg := first_operand p cl). set (ty := NativeCxxValue.member p F_type).
  set (cmd := builder_value a arg ty ret).
  set (prev := remainder_callback a p n d (dividend_prefix tail) (quotient_result true (V_index iy))).
  destruct (client_progress i site head plan picks own entry prev J H f (fun _ => cmd) F
    (State L (S (S f))) (Normal (RVal VUnit)) [] Full Here Text)
    as (es & evs & held & Free & Paid & Walk & Run & Seen).
  pose proof (follow_part _ _ _ es _ _ Before (physical_client _ _ _ Walk)
    (eq_trans Paid (eq_sym Free))) as ToCall.
  assert (Input : fetch L arg = Some (enc_of_term x)).
  { unfold arg,first_operand. eapply NativeCxxLogic.fetch_extend; [exact Found|exact Args|reflexivity]. }
  assert (Drop : NativeUnrTableBuildCacheRestore.retained a H L).
  { unfold L,quotient_store,H. apply retain_fields.
    all: rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older);reflexivity. }
  destruct Drop as (CX & CR & CV & _ & CD).
  assert (Links : builder_links a L slot gen cq gq xc xg rc rg).
  { exists D',m',vt',B,tr,Y,my,yt,C',mc',ct'.
    split; [exact (CV _ _ _ _ _ Vars)|]. split; [exact Table|]. split; [exact Below|].
    split; [exact (eq_trans CD Read)|].
    exact (conj (CX _ _ _ _ _ Saved) (CR _ _ _ _ _ Range)). }
  pose proof Kept as (_ & _ & Away & _ & OK & Width & _ & _ & XFit & _).
  destruct (division_operand i site first plan (head ++ es) picks own held ret F L (S (S f))
    a arg ty ds limits G r R x w s slot gen cq gq A method j xc xg rc rg extra
    Ow Well (followed_copy _ _ _ _ ToCall) Run Seen Live Ready Input Away XFit Ty Away Width Links
    Room Max Smaller)
    as (policy & history & tau & last & Z & tick & result & Path & Through & End & Post).
  right. split; [exact Missing|].
  exists policy,history,tau,last,N,d,ix,tail,U,R,f,iy,ret,Z,tick,result.
  split; [exact Site|]. split; [exact Callback|]. split; [exact Path|].
  split; [exact Through|]. split; [exact End|]. split; [exact Apart|].
  split; [exact Earlier|]. split; [exact Older|].
  split; [exact Kept|]. split; [now exists tag|]. split; [exact Live|].
  exact (conj Quot (conj Rem Post)).
Qed.
