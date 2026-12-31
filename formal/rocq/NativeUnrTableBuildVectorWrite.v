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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion NativeKernelLinearTranslation.
From CppL Require NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferActive.
From CppL Require Import NativeUnrTablePathReturn NativeUnrTablePathOutcome NativeUnrTablePathGuard.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

From CppL Require Import NativeUnrTableBuildVector NativeUnrTableVariableReturn NativeUnrBufferReview
  NativeUnrTableVariableUnwind NativeUnrTableVariableLayout NativeUnrTableVariableFailure
  NativeUnrTableBuildLinks NativeUnrTableBuildCacheRestore NativeUnrTableVariableBound
  NativeUnrTableVariableInsertion NativeUnrTableVariableEntry NativeUnrTableVariableSearch
  NativeUnrTablePathBound NativeUnrTablePathConversion NativeUnrTablePathContinuation
  NativeUnrTablePathDuplicate NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixExit NativeUnrTablePathSelector NativeUnrTableVariableResult.
Import BodySteps.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation temp_args a p t :=
  [RLoc (at_cell a);RLoc (NativeCxxValue.member p F_type);RVal (factor_vector [t])].
Local Abbreviation vector_heap M n t := ((S n,Cell 0 (factor_vector [t])) :: M).

Local Abbreviation frame_heap a M clock := (memory (frame_at a M clock true)).
Local Abbreviation drop_vector := (fun z => Leave (Return z)).
Local Abbreviation keeping i origin :=
  (fun plan es target => through_call i origin (table_reply i plan) es target).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

(* The outer guard is already installed. Inserting either temporary
   variable can therefore only select the duplicate division arm. *)
Lemma vector_written : forall i sigma own h k K M n a p ds limits G r St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
    plan history picks entry L f clock xs test ok bad result yes no,
  let t := Syntax.Prim op w s [lhs;rhs] in
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let ty := NativeCxxValue.member p F_type in let q := at_cell (S n) in
  let arg := temporary p (S n) in let start := S (S n) in
  let V := vector_heap M n t in let idx := S clock in
  let N := (f,Cell 0 (enc_typed w s t)) :: frame_heap a L start in
  let P := new_local N idx xs in let ix := List.length xs in
  let cv := conversion_branch test ok bad in
  let F := Automatic idx :: Automatic f :: short_stack start (singleton_stack n k K) in
  let act := registration_command a arg start f idx cv result yes no final_index in
  let here := (picks,Running act F (State P (S idx))) in let point := at_host i picks own entry act F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M ty = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s lhs rhs) = true ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  a < S n -> start < f -> f < idx -> took_level a V (S r) L -> fits_index ix ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code
    (SSeq (division_selection cv result yes no) final_index)))) ->
  followed first history point ->
  carrying i site plan history picks own entry act F P (S idx)
    a 0 D m slot gen vt cq gq tree dt g A B method j ->
  registered_here i site history here point a D m method j slot gen vt f idx w s [t] ix
    r cq A B method j gq tree dt ds limits G St (keeping i site) picks own F P xs
    (at_cell (S start)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
    (after_selected a arg start f final_index idx) (index_exit drop_vector start) ->
  vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Ops Recorded Cache Ranges Low High Next Take Size Code Prefix Active Reg.
  assert (Unwind : forall policy trace tau held locals e v,
    let stack := map Automatic locals ++ short_stack start (singleton_stack n k K) in
    let node := (tau,Unwound e stack v) in
    let dest := ((actual i,(tau,NativeUnrBufferHost.PUnwound e stack own held)) : NativeUnrBufferEndpoint.point) in
    followed first trace dest -> through_call i site (table_reply i policy) trace node ->
    client_at i dest node ->
    vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg).
  { intros * Walk Run End.
    assert (Stack : stack = (map Automatic locals ++ short_stack start [Automatic (S n)]) ++ Caller k :: K)
      by (unfold stack;rewrite <- app_assoc;reflexivity).
    unfold dest,node in Walk,Run,End. rewrite Stack in Walk,Run,End.
    exact (vector_throw i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg
      trace policy tau locals e v held Ow Well At Builder Ty Away OK Fit Walk Run End). }
  destruct Reg as [(Q & d & err & saved & _ & _ & es & Walk & Source & Ready)|(Q & b & Put & Written)].
  - refine (Unwind plan (history ++ es) picks saved [idx;f] err (State Q d) _ _ Ready).
    + exact (follow_client _ _ _ _ _ Prefix Walk).
    + apply keep_course; [|intros [Lost|Lost];discriminate].
      eapply course_app; [exact (proj1 (proj1 Active))|exact (Source plan)].
  - destruct (from_variable_write i site first own history point _ a V start r L f idx
      (Cell 0 (enc_typed w s t)) (Cell 0 (V_index ix)) Q _ b
      D m slot gen vt cq gq tree dt A B method j ty q ds limits G St w s [t] ix drop_vector
      (singleton_stack n k K) test ok bad result yes no (keeping i site) Prefix
      (Nat.lt_trans _ _ _ Low (Nat.lt_succ_diag_r _)) High Next Away Size Take Put Written)
      as [(policy & trace & tau & held & locals & e & state' & Walk & Run & Seen)|
        (policy & trace & tau & held & sf & H & d & R & single & x & y & z & D' & m' & vt' &
         Old & Early & Layout & Values & Limits & Moved & Vars & Kept & Idx & GotTy & Terms & Cases)].
    { exact (Unwind policy trace tau held locals e state' Walk Run Seen). }
    assert (XR : cache_link a R X mx xc xg xt).
    { unfold cache_link. rewrite Values. unfold V.
      now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). }
    assert (CR : range_link a R C mc rc rg ct).
    { unfold range_link,NativeUnrTablePathRanges.ranges. rewrite Limits. unfold V.
      now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). }
    set (stack := Automatic sf :: Automatic b :: F).
    set (cont := after_selected a arg start f final_index idx).
    set (ret := index_exit drop_vector start).
    assert (Clean : forall es base rho saved endc v,
      let cmd := Leave (Leave (ret (CReturn v))) in
      let dest := (rho,Running cmd stack (State H endc)) in
      let initial := at_host i rho own saved cmd stack in
      NativeKernelLinear.level_at H a r ->
      followed first es initial -> through_call i site (table_reply i base) es dest ->
      client_at i initial dest ->
      vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg).
    { intros * Lvl Walk Run Seen.
      exact (vector_clean i sigma own h k K M n a p ds limits G r St w s t slot gen cq gq xc xg rc rg
        es base rho saved H endc R f idx b sf x y z single v D' m' vt' B tree X mx xt C mc ct
        Ow Well At Builder Ty Away OK Fit Low High Next Old Early Layout Moved Lvl Vars
        (proj1 (proj1 (proj2 (proj2 Active)))) (proj1 (proj2 (proj1 (proj2 (proj2 Active)))))
        (proj2 (proj2 Kept)) XR CR Walk Run Seen). }
    destruct Cases as [(err & Error & Lvl & Walk & Run & Seen)|
      (Walk & Run & Seen & Current & Small & past & Cut & Choice)].
    + destruct (variable_bound_rejection i site first trace policy tau own held H d a (at_cell idx)
        (at_cell f) (at_cell (S start)) (RClass 9%positive) ty q (SSeq (division_selection cv result yes no) SSkip)
        cont ret b sf stack err Error Walk Run Seen) as (es & saved & Taken & Path & End).
      destruct (refused_index (actual i) d err) as [v|e].
      * exact (Clean es policy tau saved (after err (S d)) v Lvl Taken Path End).
      * exact (Unwind policy es tau saved [sf;b;idx;f] e (State H (after err (S d))) Taken Path End).
    + unfold cv in Code. destruct (variable_branches _ _ _ _ _ _ Code) as (-> & -> & -> & -> & -> & ->).
      set (U := NativeKernelLinearVariable.variable_registered St w s t).
      assert (Again : Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = true)
        by (destruct w;exact Recorded).
      destruct (variable_duplicate i site first trace policy tau own held H d stack a start f idx b sf ty q
        drop_vector ix op w s lhs rhs r cq A B method j gq tree dt 0 D' m' slot gen vt' ds limits G U point past
        (keeping i site) Walk Run Seen Vars Idx GotTy Terms Current Ops Again Choice)
        as (base & es & rho & saved & endc & [v|e] & Taken & Path & End & _).
      * exact (Clean es base rho saved endc v
          (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current) Taken Path End).
      * exact (Unwind base es rho saved [sf;b;idx;f] e (State H endc) Taken Path End).
Qed.
