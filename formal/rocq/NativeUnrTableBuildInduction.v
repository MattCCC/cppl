From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildCached NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapEnd NativeUnrTableBuildPush NativeUnrTableBuildWrapInsert.
From CppL Require NativeUnrTableBuildMonomials NativeUnrTablePathMove Semantics.
From CppL Require Import NativeUnrTableBuildCacheTail.
From CppL Require Import NativeUnrTableBuildReturn NativeUnrTableBuildCacheFinite.
From CppL Require Import NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableBuildCacheScalar NativeUnrTableBuildCacheExact.
From CppL Require Import NativeUnrTableBuildCacheFinish.
From CppL Require Import NativeUnrTableValueLookup NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTableDepth NativeUnrTablePathRanges NativeUnrTableBuilder.
From CppL Require NativeKernelProjectionApart.
From CppL Require Import NativeUnrTableBuildCacheRestore NativeUnrTableBuildCacheMiss
  NativeUnrTableStaticProductLookup.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.

Local Abbreviation index St := (List.length (Linear.svars St)).

Local Abbreviation fuel_place a := (NativeKernelLinearRanges.fuel_place a).
Local Abbreviation local_heap a M n f w s v :=
  (prepared_memory (memory (frame_at a M n true)) f w s v).
Local Abbreviation local_stack n f v k K :=
  (prepared_stack f (key_cell v f) (division_stack n k K)).

From CppL Require Import NativeUnrTableBuildRunFinish NativeUnrTableBuildRunLoop
  NativeUnrTableBuildRunFactor NativeUnrTableBuildCacheOpen NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse
  NativeUnrTableVariableInvocation NativeUnrTableVariableResult NativeUnrTablePathBorrow
  NativeUnrTablePathCoverage NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearValueModel NativeUnrTablePathValue NativeKernelLinearVariable.
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require Import NativeUnrTableBuildOperand NativeUnrTableBuildRunValue NativeUnrTableBuildLinks
  NativeUnrTablePathRepeat.

From CppL Require Import NativeUnrTableBuildResumeValue NativeUnrTablePathBound.
From Stdlib Require Import Arith.Wf_nat.

(* A suspended value can resume at the same clock, including when called
   recursively from the operand of a conversion or a division. *)
Definition waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg r :=
  forall origin first k K M n term ty St x w s extra,
    n <= count origin -> NativeKernelLinear.builder_at M a ds limits G r St ->
    cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
    value_waiting i origin first own k K M n a term ty ds limits G r St x w s
      slot gen cq gq A method part xc xg rc rg ->
    complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.

(* Only the selected, fresh division branch needs another definition.
   It can use the enclosing induction for strictly smaller value calls. *)
Definition finish_division i own a ds limits G slot gen cq gq A method part xc xg rc rg :=
  forall budget,
    (forall fuel, fuel < S budget ->
      waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg fuel) ->
  forall sigma h k K N c ty p St prior w s poly j fs cf ts rs tree dt B extra op lhs rhs,
    let q := factor_slot p in
    let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State N c)) in
    let point := at_host i sigma own h cmd K in
    let close := variable_completed i site [] (turn (actual i)) site own h k K a N c ds limits G
      budget St prior w s (fst poly) j fs cf ts rs in
    client_at i point site -> NativeKernelLinear.builder_at N a ds limits G budget St ->
    accounted prior -> progress_at ds limits G prior w s (fst poly) j St ts rs ->
    NativeKernelLinear.polynomial_fits w s poly -> nth_error (fst poly) j = Some (fs,cf) ->
    fs <> [] -> fetch N ty = Some (type_value w s) -> root ty <> a ->
    fetch N p = Some (NativeKernelLinear.enc_monomial (fs,cf)) -> root p <> a ->
    Syntax.int_ty_ok w s = true -> cache_room extra prior -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
    selected_factor i site point own a N c k K ty q ds limits G budget St w s fs
      slot gen cq gq tree dt A B method part xc xg rc rg close ->
    branch w s fs = Divide op lhs rhs ->
    exists head middle, copy_walk (actual i) point head middle /\
      linked_end i site (middle,head) own k K a N c ds limits G budget St prior w s
        (fst poly) j fs cf ts rs slot gen cq gq xc xg rc rg.

Theorem waiting_induction : forall i own a ds limits G slot gen cq gq A method part xc xg rc rg,
  owed i -> fit (environment i) ->
  finish_division i own a ds limits G slot gen cq gq A method part xc xg rc rg ->
  forall r, waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg r.
Proof.
  intros * Ow Fit DivideCase r. induction r as [r IH] using lt_wf_ind.
  intros origin first k K M n term ty St x w s extra Time Start Room Max
    (budget & N & f & v & poly & d & Level & Took & Early & Later & KeyBound &
     VFit & Norm & Miss & OK & Read & Nonempty & Poly & Model & Key & Got & Pending).
  subst r. set (key := key_cell v f) in *.
  set (L := local_heap a N n f w s v) in *.
  set (stack := expression_stack d (local_stack n f v k K)) in *.
  assert (All : forall remaining origin first
      (position : nat -> list (nat * Z) -> option (list place) -> Linear.state -> Prop),
    n <= count origin ->
    (forall j rs route U, position j rs route U ->
       factor_position d poly St j rs route U /\ List.length (fst poly) <= j + remaining) ->
    recursive_factor i origin first own stack n a term ty f key d (prepared_exit n) w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg L position ->
    complete_value i own origin first k K M n a ds limits G (S budget) St x w s slot gen cq gq xc xg rc rg).
  { clear Pending Time origin first.
    induction remaining as [|remaining Go]; intros origin first position Time Range Pending.
    { destruct Pending as (u & pre & rho & entry & W & b & j & ver & out & turn' & Z &
        parts & coef & terms & C0 & t0 & dt & _ & Route & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
      pose proof (proj2 (Range _ _ _ _ Route)) as Bound.
      assert (j < List.length (fst poly)) by (apply nth_error_Some;rewrite Pos;discriminate).
      lia. }
    destruct (select_pending i origin first own stack L n a term ty f key d (prepared_exit n) w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg position extra
      Ow Fit Room Max OK Poly Pending)
      as (plan & prefix & sigma & h & H & c & j & g & rs & route & U & fs & cf & ts & B & tree & dt &
        Prev & Route & Before & Previous & Seen & Late & Below & Builder & Account & Past & Pos & Parts &
        Ty & Away & TableRS & Item & Different & Selected & Choice).
    destruct (Range _ _ _ _ Route) as [Position Bound].
    set (Y := expression_cells H d w s poly g rs 0) in *.
    set (p := P.item_at d 0 j) in *.
    set (cb := factor_callback (prepared_env a term ty n f key) (prepared_exit n) d w j route) in *.
    set (cmd := borrow_call a ty (factor_slot p) cb) in *.
    set (site := (sigma,Running cmd stack (State Y c))) in *.
    set (point := at_host i sigma own h cmd stack) in *.
    assert (Returned : exists head middle, copy_walk (actual i) point head middle /\
      after_definition i site (middle,head) own stack H c n a term ty f key d (prepared_exit n)
        w s poly j g route fs cf ts rs ds limits G budget U St slot gen cq gq xc xg rc rg).
    { destruct Choice as [(head & events & middle & Path & Cost & Causes & After)|
        [(val & inner & base & pre & local & F' & arg & T & X & time & W & fw & fs' & fuel &
           _ & Smaller & last & Walk & Call & At & Built & Accounted & [extra' [Room' Bound']] & Waiting & Resume)|
         (op & lhs & rhs & Pick)]].
      - exists head,middle. exact (conj (copied _ _ _ _ _ Path Cost Causes) After).
      - apply Resume. refine (IH fuel ltac:(lia) _ _ _ _ _ time _ _ _ _ _ _ extra'
          _ Built Room' Bound' Waiting). apply le_n.
      - destruct (expression_builder H a d ds limits G budget U ty w s poly g rs 0 Below Builder Ty)
          as [ModelY ReadY].
        destruct (DivideCase budget IH sigma h cb stack Y c ty p U St w s poly j fs cf ts rs tree dt B
          extra op lhs rhs Seen ModelY Account Past Poly Pos Parts ReadY Away Item Different OK Room Max
          Selected Pick) as (head & middle & Path & Linked).
        exists head,middle. split; [exact Path|]. split; [exact Linked|].
        destruct TableRS as (full & tc & donor & Natural & Rows).
        exists tc. eapply resume_factor; [exact Ow|exact Fit|exact Below|exact Builder|exact Ty|exact Away|
          exact OK|exact Late|exact Pos|exact Poly|exact Natural|exact Rows|exact Linked]. }
    destruct Returned as (head & middle & Path & _ & tc & Advance).
    destruct (finish_resumed i own origin first k K M n a ds limits G budget St x w s
      slot gen cq gq A method part xc xg rc rg f N v term ty d poly extra
      plan prefix site point head middle H j route fs cf ts rs U tc
      Ow Fit Early Later Time Start Took Model Prev Key Got Ty Away Account OK Room Max VFit Norm Miss
      Read Nonempty Poly Pos Position Before Previous Path Advance)
      as [Done|(policy & history & node & dest & Foot & Course & Time' & Many & Next)]; [exact Done|].
    eapply resume_value; [exact Foot|exact Course|].
    refine (Go node dest _ Time' _ Next).
    intros t us turn' W [Higher Tail]. split; [unfold factor_position;rewrite Many;split;[lia|exact Tail]|lia]. }
  exact (All (List.length (fst poly)) origin first (factor_position d poly St) Time (fun j rs route U At =>
    conj At (Nat.le_add_l _ _)) Pending).
Qed.

Theorem value_induction : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  finish_division i own a ds limits G slot gen cq gq A method part xc xg rc rg ->
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * DivideCase Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max.
  destruct (value_progress_width i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max)
    as [Done|Waiting]; [now apply copied_value|].
  exact (waiting_induction i own a ds limits G slot gen cq gq A method part xc xg rc rg
    Ow Fit DivideCase r origin first k K M n term ty St x w s extra (le_n n) Start Room Max Waiting).
Qed.
