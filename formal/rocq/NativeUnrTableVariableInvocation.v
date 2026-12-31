From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTablePathWrite.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTablePathMove.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require Import NativeUnrBufferReview.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.


Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange
  NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank
  NativeUnrTablePathConversion NativeUnrTablePathContinuation NativeUnrTablePathSingleton NativeUnrTableVariableLayout.
Local Abbreviation ranges_field a := (NativeCxxValue.member (at_cell a) F_ranges_) (only parsing).
Import BodySteps.
From CppL Require NativeKernelLinearVariable.

From CppL Require Import NativeUnrTableVariableResult NativeUnrTableVariableUnwind
  NativeUnrTableVariableReturn NativeUnrTableVariableFailure NativeUnrTableVariableSelect
  NativeUnrTableVariableBound NativeUnrTableVariableEntry NativeUnrTableVariableInsertion
  NativeUnrTableVariableMonomial NativeUnrTableVariableRender NativeUnrTableBuildPrefixExit.
From CppL Require NativeUnrTablePathDuplicate NativeUnrTableVariableLimit NativeUnrTableVariableConversion
  NativeUnrTableBuildCacheRestore NativeUnrTablePathRanges NativeUnrTableValueLookup.
Local Abbreviation cache_link := NativeUnrTableValueLookup.cache_link.
Local Abbreviation range_link := NativeUnrTablePathRanges.range_link.

(* The normal index and the copied diagnostic leave the same four locals.
   Match the remaining execution to the checked method WP, and recover the
   actual tables under the restored Builder generation on success. *)
Lemma variable_clean : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg
    history policy picks held H d R r nkey idx b sf x y z single v
    D m vt B tree X mx xt C mc ct,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic nkey :: short_stack n [] in
  let code := Leave (Leave (index_exit Return n (CReturn v))) in
  let cfg := Running code F (State H d) in
  let node := under_caller k K (picks,cfg) in
  let point := staged i picks own held (snd node) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  a < n -> n < nkey -> nkey < idx -> a <> b -> a <> sf ->
  H = (sf,single) :: (b,x) :: (idx,y) :: (nkey,z) :: frame_heap a R n ->
  NativeKernelLinear.level_at H a r ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a R X mx xc xg xt -> range_link a R C mc rc rg ct ->
  followed first history point -> through_call i site (table_reply i policy) history node ->
  client_at i point node ->
  physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg.
Proof.
  intros * Ow Fit At Builder Account Past Poly Position Nonempty Ty Away Mono Far OK
    Low Fresh Later Old Early Heap Level Vars Table Below Read Cache Ranges Walk Run End.
  destruct (dropping_locals [sf;b;idx;nkey] n (Caller k :: K)) as (Slot & _ & Stack).
  assert (Ready : route cfg).
  { refine (scoped_remainder i k K picks cfg point Ow End _).
    exact (conj Stack (returned_scope n nkey idx b sf v)). }
  destruct (variable_finish i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history policy picks cfg held Ow Fit At Builder Account
    Past Poly Position Nonempty Ty Away Mono Far OK Walk Run End Slot I Ready)
    as (suffix & tau & last & u & result & _ & Reached & Through & Here & Local & Post).
  destruct Vars as (Nodes & Small & Keys).
  rewrite Heap in Keys,Level,Read.
  unfold NativeKernelLinear.level_at,frame_at in Keys,Level,Read; cbn [born memory next] in Keys,Level,Read.
  rewrite !NativeCxxLogic.fetch_there in Keys,Level,Read by (change (root _) with a;lia).
  destruct (level_raise _ _ _ Level) as [N Undo].
  pose proof (returned_locals (actual i) a R n r N nkey z idx y b x sf single d v Low Level Undo) as Finish.
  rewrite <- Heap in Finish.
  destruct (local_path_result i (combine_turns node policy (turn (actual i))) picks cfg
    suffix tau u result [] (State N d) (Normal v) Local Finish) as (_ & -> & -> & _).
  exists (combine_turns node policy (turn (actual i))),(history ++ suffix),tau,last,N,d,(Normal v).
  split; [exact Reached|]. split; [exact Through|]. split; [exact Here|]. split; [exact Post|].
  intros ix Eq. injection Eq as E. subst v.
  destruct Post as (_ & _ & [(other & U & _ & New & Good & _)|(err & Bad & _)]);
    [|discriminate Bad].
  destruct (NativeUnrTableBuildCacheRestore.retain_fuel _ _ _ _ Undo)
    as (CacheN & RangeN & VarN & _ & DivN).
  destruct (active_tables i site (combine_turns node policy (turn (actual i))) (history ++ suffix)
    tau own last (k (as_index ix)) K N d a D m slot gen vt cq gq tree A B method j
    ds limits G budget U Through Here New Good
    (VarN _ _ _ _ _ (conj Nodes (conj Small Keys))) Table Below (eq_trans DivN Read))
    as (_ & _ & dt & g & Carry).
  exists D,m,vt,B,tree,dt,g,X,mx,xt,C,mc,ct.
  exact (conj Carry (conj (CacheN _ _ _ _ _ Cache) (RangeN _ _ _ _ _ Ranges))).
Qed.

(* Only the two recursive arms can now require another Builder invocation.
   Keep the selector, the original caller stack and the registered tables
   together at the smaller level. *)
Definition variable_nested i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq tree dt A B method j xc xg rc rg close :=
  exists r policy trace tau held H d R f idx b sf single x y z ix D m vt
    X mx xt C mc ct history past initial,
    let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
    let u := Normalize.rfactors w s fs in
    let U := NativeKernelLinearVariable.variable_registered St w s u in
    let cont := after_selected a (borrowed ty q) n f final_index idx in
    let ret := index_exit Return n in
    let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      ty q (at_cell b) (at_cell sf) variable_kind None
      (conversion_branch definition_test definition_error SSkip) definition_test definition_error SSkip
      (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
    let node := (tau,Running cmd F (State H (S d))) in let point := at_host i tau own held cmd F in
    budget = S r /\ 0 < r /\
    (match branch w s fs with
     | Direct => False
     | Convert val => NativeUnrTableVariableConversion.conversion_pending i site first own
        H d F a n f idx b sf ty q Return ix w s val r ds limits G U
        D m slot gen vt cq gq tree dt A B method j
     | Divide _ lhs rhs => Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = false
     end) /\ a < n /\ n < f /\ f < idx /\ a <> b /\ a <> sf /\
    H = (sf,single) :: (b,x) :: (idx,y) :: (f,z) :: frame_heap a R n /\
    NativeKernelLinearMembers.moved a M R /\
    NativeKernelLinear.builder_at H a ds limits G r U /\ fits_index ix /\ ix < List.length (Linear.svars U) /\
    ix = List.length (Linear.svars St) /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    cache_link a R X mx xc xg xt /\ range_link a R C mc rc rg ct /\
    variable_link a H D m slot gen vt /\ retained a tree 0 b (enc_of_term u) H /\
    fetch H (at_cell idx) = Some (V_index ix) /\ fetch H ty = Some (type_value w s) /\
    fetch H q = Some (factor_vector fs) /\
    followed first trace point /\ through_call i site (table_reply i policy) trace node /\ client_at i point node /\
    trace = history ++ past /\ followed first history initial /\
    selected_call i site trace policy tau own held H (S d) F a b cmd q ix w s fs r
      cq A B method j gq tree dt 0 D m slot gen vt ds limits G U initial past close.

Lemma variable_inserted : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms D m slot gen vt cq gq tree dt g A B method j
    X mx xc xg xt C mc rc rg ct close,
  let q := factor_slot p in let c := borrow_call a ty q k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  table_in (memory B) cq gq tree -> NativeCxxLogic.below (next B) (memory B) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  variable_insertion i site first own M n k K
    a D m slot gen vt cq gq tree dt g A B method j ty q ds limits G budget St w s fs close ->
  physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg \/
  variable_nested i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq tree dt A B method j xc xg rc rg close.
Proof.
  intros * Ow Fit At Builder Account Past Poly Position Nonempty Ty Away Mono Far OK
    Table Below Cache Ranges Insert.
  assert (Unwind : forall policy trace tau held locals e v,
    let F := map Automatic locals ++ division_stack n k K in
    let node := (tau,Unwound e F v) in
    let point := ((actual i,(tau,NativeUnrBufferHost.PUnwound e F own held)) : NativeUnrBufferEndpoint.point) in
    followed first trace point -> through_call i site (table_reply i policy) trace node ->
    client_at i point node ->
  physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg).
  { intros * Walk Run End.
    assert (Stack : F = (map Automatic locals ++ short_stack n []) ++ Caller k :: K)
      by (unfold F;rewrite <- app_assoc;reflexivity).
    unfold point,node in Walk,Run,End. rewrite Stack in Walk,Run,End.
    destruct (variable_throw i sigma own h k K M n a ty p ds limits G budget St prior w s
      poly index fs coefficient ts terms trace policy tau locals e v held Ow Fit At Builder Account
      Past Poly Position Nonempty Ty Away Mono Far OK Walk Run End) as
      (base & es & picks & last & [N b] & Path & Through & Seen & Post).
    exists base,es,picks,last,N,b,(Thrown e).
    split; [exact Path|]. split; [exact Through|]. split; [exact Seen|]. split; [exact Post|discriminate]. }
  destruct Insert as (plan & history & picks & entry & L & r & f & clock & xs & test & ok & bad &
    result & yes & no & Budget & Low & Fresh & Later & Take & Level & Size & Length & Missing & Code & Prefix & Active & Reg).
  set (arg := borrowed ty q).
  set (u := Normalize.rfactors w s fs).
  set (idx := S clock).
  set (ix := List.length xs).
  set (F := Automatic idx :: Automatic f :: division_stack n k K).
  set (start := registration_command a arg n f idx (conversion_branch test ok bad) result yes no final_index).
  set (initial := at_host i picks own entry start F).
  destruct Reg as [(N & d & err & saved & _ & _ & es & Walk & Source & Ready)|(P & b & Put & Written)].
  - left. refine (Unwind plan (history ++ es) picks saved [idx;f] err (State N d) _ _ Ready).
    + exact (follow_client _ _ _ _ _ Prefix Walk).
    + apply keep_course; [|intros [Lost|Lost];discriminate].
      eapply course_app; [exact (proj1 (proj1 Active))|exact (Source plan)].
  - assert (High : n < f) by lia.
    assert (Next : f < idx) by (unfold idx;lia).
    destruct (from_variable_write i site first own history initial _ a M n r L f idx
      (Cell 0 (enc_typed w s u)) (Cell 0 (V_index ix)) P _ b
      D m slot gen vt cq gq tree dt A B method j ty q ds limits G St w s fs ix Return
      (Caller k :: K) test ok bad result yes no close Prefix Low High Next Away Size
      Take Put Written)
      as [(policy & trace & tau & held & locals & e & v & Walk & Run & Seen)|
        (policy & trace & tau & held & sf & H & d & R & single & x & y & z & D' & m' & vt' &
         Old & Early & Layout & Values & Limits & Moved & Vars & Kept & Idx & GotTy & Terms & Cases)].
    + left. exact (Unwind policy trace tau held locals e v Walk Run Seen).
    + assert (XR : cache_link a R X mx xc xg xt)
        by (unfold cache_link;now rewrite Values).
      assert (CR : range_link a R C mc rc rg ct)
        by (unfold range_link,NativeUnrTablePathRanges.ranges;now rewrite Limits).
      set (stack := Automatic sf :: Automatic b :: F).
      set (cont := after_selected a arg n f final_index idx).
      set (ret := index_exit Return n).
      set (cv := conversion_branch test ok bad).
      assert (Clean : forall es base rho saved endc v,
        let cmd := Leave (Leave (ret (CReturn v))) in
        let dest := (rho,Running cmd stack (State H endc)) in
        let point := at_host i rho own saved cmd stack in
        NativeKernelLinear.level_at H a r ->
        followed first es point -> through_call i site (table_reply i base) es dest ->
        client_at i point dest ->
  physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg).
      { intros * Lvl Walk Run Seen.
        exact (variable_clean i sigma own h k K M n a ty p ds limits G budget St prior w s poly index
          fs coefficient ts terms slot gen cq gq A method j xc xg rc rg es base rho saved H endc
          R r f idx b sf x y z single v D' m' vt' B tree X mx xt C mc ct Ow Fit At Builder Account
          Past Poly Position Nonempty Ty Away Mono Far OK Low High Next Old Early Layout Lvl Vars
          Table Below (proj2 (proj2 Kept)) XR CR Walk Run Seen). }
      destruct Cases as [(err & Error & Lvl & Walk & Run & Seen)|
        (Walk & Run & Seen & Current & Small & past & Cut & Choice)].
      * left.
        destruct (variable_bound_rejection i site first trace policy tau own held H d a (at_cell idx)
          (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q (SSeq (division_selection cv result yes no) SSkip)
          cont ret b sf stack err Error Walk Run Seen) as (es & saved & Taken & Path & End).
        destruct (refused_index (actual i) d err) as [v|e].
        -- exact (Clean es policy tau saved (after err (S d)) v Lvl Taken Path End).
        -- exact (Unwind policy es tau saved [sf;b;idx;f] e (State H (after err (S d))) Taken Path End).
      * assert (Which : branch w s fs = Direct \/ branch w s fs <> Direct)
          by (destruct (branch w s fs); [now left|right;discriminate|right;discriminate]).
        assert (Proper : NativeUnrBufferHost.whole own q = false).
        { unfold NativeUnrBufferHost.whole,q,factor_slot,member.
          cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);now rewrite andb_false_r. }
        destruct Which as [Selected|Nested].
        -- left.
           destruct (variable_direct i site first trace policy tau own held a ty q n f idx b sf Return
             cv result yes no H (S d) stack w s fs ix Walk Run Seen Proper
             (proj1 (proj2 Kept)) Terms Idx GotTy Size Nonempty
             (proj1 (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Position))
             (proj1 (proj2 (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Position))) Selected)
             as (es & saved & endc & Quiet & Passed & Path & End).
           exact (Clean (trace ++ es) policy tau saved endc (as_index ix)
             (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current) Passed Path End).
        -- destruct (variable_branches _ _ _ _ _ _ Code) as (-> & -> & -> & -> & -> & ->).
           set (U := NativeKernelLinearVariable.variable_registered St w s u) in *.
           assert (Case :
             NativeUnrTablePathDuplicate.index_answer i site first own H Return n stack ix \/
             (0 < r /\ match branch w s fs with
              | Direct => False
              | Convert val => NativeUnrTableVariableConversion.conversion_pending i site first own
                  H d stack a n f idx b sf ty q Return ix w s val r ds limits G U
                  D' m' slot gen vt' cq gq tree dt A B method j
              | Divide _ lhs rhs => Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = false
              end)).
           { pose proof (selected_operands w s fs) as Shape.
             destruct (branch w s fs) as [|val|op lhs rhs] eqn:Which; [contradiction| |].
             - subst fs.
               pose proof (proj1 (proj2 (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Position))) as Fits.
               cbn [fst every NativeKernelTrees.term_fits] in Fits.
               destruct Fits as ((_ & _ & Good & _) & _).
               destruct (NativeUnrTableVariableConversion.variable_conversion i site first trace policy tau own held
                 H d stack a n f idx b sf ty q Return ix w s val r ds limits G U D' m' slot gen vt'
                 cq gq tree dt A B method j initial past close
                 Ow Fit Walk Run Seen Kept Idx Size GotTy Terms Proper Current Good Vars Choice)
                 as [Closed|Open].
               + now left.
               + right. split; [destruct Open as (r' & cl & -> & _);lia|exact Open].
             - destruct Shape as [Shape Ops]. subst fs.
               assert (Skip : (r = 0 \/ Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = true) \/
                 (0 < r /\ Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = false)).
               { destruct (Linear.mem_div _ _ _ _); [left;now right|].
                 destruct r; [left;now left|right;split;[lia|reflexivity]]. }
               destruct Skip as [Known|Live]; [left|now right].
               exact (NativeUnrTablePathDuplicate.variable_without_division i site first trace policy tau own held
                 H d stack a n f idx b sf ty q Return ix op w s lhs rhs r cq A B method j gq tree dt
                 0 D' m' slot gen vt' ds limits G U initial past close
                 Walk Run Seen Vars Idx GotTy Terms Current Ops Known Choice). }
           destruct Case as [Ready|[Live NextCall]].
           { left. destruct Ready as (base & es & rho & saved & endc & [v|e] & Taken & Path & End & _).
             - exact (Clean es base rho saved endc v
                 (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current) Taken Path End).
             - exact (Unwind base es rho saved [sf;b;idx;f] e (State H endc) Taken Path End). }
           right. exists r,policy,trace,tau,held,H,d,R,f,idx,b,sf,single,x,y,z,ix,D',m',vt',
             X,mx,xt,C,mc,ct,history,past,initial.
           split; [exact Budget|]. split; [exact Live|]. split; [exact NextCall|]. split; [exact Low|].
           split; [exact High|]. split; [exact Next|]. split; [exact Old|]. split; [exact Early|].
           split; [exact Layout|]. split; [exact Moved|]. split; [exact Current|].
           split; [exact Size|]. split; [exact Small|]. split; [exact Length|].
           split; [exact Missing|]. split; [exact XR|]. split; [exact CR|].
           split; [exact Vars|]. split; [exact Kept|]. split; [exact Idx|]. split; [exact GotTy|].
           split; [exact Terms|]. split; [exact Walk|]. split; [exact Run|]. split; [exact Seen|].
           exact (conj Cut (conj Prefix Choice)).
Qed.

(* Rebuild carrying from the reachable tables at the exact invocation.
   A failed insertion and a hit both return to this same continuation. *)
Theorem factor_invoked : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms D m slot gen vt cq gq tree A B method j
    X mx xc xg xt C mc rc rg ct,
  let q := factor_slot p in let c := borrow_call a ty q k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let plan := turn (actual i) in
  let close := variable_completed i site [] plan site own h k K a M n ds limits G
      budget St prior w s (fst poly) index fs coefficient ts terms in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt ->
  table_in (memory B) cq gq tree -> NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg \/
  (exists dt, variable_nested i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq tree dt A B method j xc xg rc rg close).
Proof.
  intros * Ow Fit At Builder Account Past Poly Position Nonempty Ty Away Mono Far OK
    Vars Table Below Read Cache Ranges.
  assert (Now : accounted St).
  { destruct (proj1 Past) as [l Steps].
    exact (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Account). }
  assert (Here : through_call i site (table_reply i plan) [] site)
    by (apply keep_course; [constructor|intros [Lost|Lost];discriminate]).
  destruct (active_tables i site plan [] sigma own h c K M n a D m slot gen vt cq gq tree A B
    method j ds limits G budget St Here At Builder Now Vars Table Below Read)
    as (_ & _ & dt & g & Input).
  destruct (monomial_variable i sigma own h k K M n a D m slot gen vt cq gq tree dt g A B
    method j ty p ds limits G budget St prior w s poly index fs coefficient ts terms
    Ow Fit Input Builder Account Past Poly Position Nonempty Ty Away Mono Far OK)
    as [(policy & es & tau & held & d & reply & b & Walk & Run & Seen & Post & Next)|(Miss & Resume)].
  - left. exists policy,es,tau,held,M,d,reply.
    split; [exact Walk|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Post|].
    intros ix Eq. exists D,b,vt,B,tree,dt,g,X,mx,xt,C,mc,ct.
    exact (conj (Next ix Eq) (conj Cache Ranges)).
  - assert (Proper : NativeUnrBufferHost.whole own q = false).
    { unfold NativeUnrBufferHost.whole,q,factor_slot,member.
      cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);now rewrite andb_false_r. }
    destruct (insert_variable i site first own M n k K a D m slot gen vt cq gq tree dt g A B
      method j ty q ds limits G budget St w s fs close Builder Away Far Proper OK Miss Resume)
      as [Fail|Insert].
    + left.
      destruct (variable_failed i site first own M n k K a ds limits G budget St prior w s
        (fst poly) index fs coefficient ts terms Builder Fail)
        as (policy & es & tau & held & d & reply & Walk & Run & Seen & Post).
      exists policy,es,tau,held,M,d,reply.
      split; [exact Walk|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Post|].
      intros ix ->.
      destruct (active_tables i site policy es tau own held (k (as_index ix)) K M d a D m slot gen vt
        cq gq tree A B method j ds limits G budget St Run Seen Builder Now Vars Table Below Read)
        as (_ & _ & ds' & g' & Carry).
      exists D,m,vt,B,tree,ds',g',X,mx,xt,C,mc,ct. exact (conj Carry (conj Cache Ranges)).
    + destruct (variable_inserted i sigma own h k K M n a ty p ds limits G budget St prior w s
        poly index fs coefficient ts terms D m slot gen vt cq gq tree dt g A B method j
        X mx xc xg xt C mc rc rg ct close Ow Fit At Builder Account Past Poly Position Nonempty Ty
        Away Mono Far OK Table Below Cache Ranges Insert) as [Done|Next].
      * now left.
      * right. now exists dt.
Qed.
