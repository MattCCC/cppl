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
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathContinuation NativeUnrTablePathSingleton NativeUnrTableVariableLayout.
Local Abbreviation ranges_field a := (NativeCxxValue.member (at_cell a) F_ranges_) (only parsing).
Import BodySteps.
From CppL Require NativeKernelLinearVariable.

(* Every physical request up to the selector already belongs to one of
   emplace, single.terms.emplace and bound. Keep the concrete caller in
   both normal continuations and the exception stack on all three edges. *)
Theorem from_variable_write : forall i origin first own history initial start a M n r L f c key idx P rows b
    D m slot gen vt cq gq tree dt A B method j ty q ds limits G St w s parts ix
    finish K test ok bad result yes no close,
  let arg := ArgumentsAt ty q finish in
  let frame := at_cell (S n) in let t := RClass 9%positive in
  let index := at_cell c in let term := at_cell f in
  let conversion := conversion_branch test ok bad in
  let tail := SSeq (division_selection conversion result yes no) SSkip in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let stack := Automatic c :: Automatic f :: short_stack n K in
  let u := Normalize.rfactors w s parts in
  let U := NativeKernelLinearVariable.variable_registered St w s u in
  followed first history initial ->
  a < n -> n < f -> f < c -> root ty <> a -> fits_index ix ->
  took_level a M (S r) L ->
  assign true ((c,idx) :: (f,key) :: frame_heap a L n) (variables_at a) rows = Some P ->
  written_with i origin history start initial a D m method j slot gen vt f c w s parts ix
    r cq A B method j gq tree dt ds limits G St close own stack P b
    frame t ty q variable_kind None test ok bad result yes no SSkip cont ret ->
  (exists policy trace tau held locals e v,
    let F := map Automatic locals ++ short_stack n K in
    let node := (tau,Unwound e F v) in
    let endpt := ((actual i,(tau,NativeUnrBufferHost.PUnwound e F own held)) : NativeUnrBufferEndpoint.point) in
    followed first trace endpt /\ through_call i origin (table_reply i policy) trace node /\ client_at i endpt node) \/
  (exists policy trace tau held sf H d R single x y z blocks0 next0 vt',
    let F := Automatic sf :: Automatic b :: stack in
    a <> b /\ a <> sf /\
    H = (sf,single) :: (b,x) :: (c,y) :: (f,z) :: frame_heap a R n /\
    fetch R (values_field a) = fetch M (values_field a) /\
    fetch R (ranges_field a) = fetch M (ranges_field a) /\
    NativeKernelLinearMembers.moved a M R /\
    variable_link a H blocks0 next0 slot gen vt' /\
    retained a tree 0 b (enc_of_term u) H /\
    fetch H index = Some (V_index ix) /\ fetch H ty = Some (type_value w s) /\
    fetch H q = Some (factor_vector parts) /\
    ((exists err,
      let cmd := handle_error a index term frame t ty q variable_kind None tail cont ret b sf d in
      let F' := Automatic d :: F in
      let v := born (VExp RUnit (RClass C_CoreError) false err) (State H d) in
      let node := (tau,Running cmd F' v) in let endpt := at_host i tau own held cmd F' in
      core_error err /\ NativeKernelLinear.level_at H a r /\
      followed first trace endpt /\ through_call i origin (table_reply i policy) trace node /\ client_at i endpt node) \/
    (let cmd := select_code a index term frame t ty q (at_cell b) (at_cell sf) variable_kind None
      conversion result yes no (fun env => run_statement variable_kind None env SSkip cont)
      (fun v => Leave (Leave (ret v))) in
     let node := (tau,Running cmd F (State H (S d))) in let endpt := at_host i tau own held cmd F in
     followed first trace endpt /\ through_call i origin (table_reply i policy) trace node /\ client_at i endpt node /\
     NativeKernelLinear.builder_at H a ds limits G r U /\ ix < List.length (Linear.svars U) /\
     exists past, trace = history ++ past /\
       selected_call i origin trace policy tau own held H (S d) F a b cmd q ix w s parts r
         cq A B method j gq tree dt 0 blocks0 next0 slot gen vt' ds limits G U initial past close))).
Proof.
  intros * Prior Low Fresh Last Away Fit Level Put
    (sigma & entry & trail & policy & es & tau & saved & N & sf & r1 & final & vt' &
      physical & events & Change & _ & _ & _ & _ & Run & Delivered & Steps & _ & _ & Return).
  destruct (Delivered A) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & At & _).
  destruct r1 as [v|err].
  2: { left. exists policy,((history ++ trail) ++ es),tau,(at_clock saved sf),[b;c;f],err,(State N sf).
       split; [|exact (conj Run At)]. rewrite <- app_assoc.
       destruct Steps as (path & Walk & Price). exact (follow_part _ _ _ _ _ _ Prior Walk Price). }
  destruct Return as (Length & Builder & h & ((g & cs & Lookup) & Ix & Ty & Other & Factors) &
    ps & invoked & ns & ready & more & previous & answer & _ & _ & _ & _ & Suffix).
  destruct (single_result i N sf ix) as [[J clock] [value|err]] eqn:One.
  2: { destruct Suffix as ((_ & _ & Seen & _) & _ & Path & Through & _).
       left. exists policy,((((history ++ trail) ++ es) ++ ps) ++ ns),tau,ready,[sf;b;c;f],err,(State J clock).
       split; [|exact (conj Through Seen)]. destruct Path as (events' & Walk & Price).
       rewrite <- !app_assoc in Price. rewrite <- !app_assoc. exact (follow_part _ _ _ _ _ _ Prior Walk Price). }
  destruct Suffix as (_ & _ & _ & _ & _ & _ &
    (k & start_events & seen & body & rho & H & d & r2 & cl & _ & _ & _ & _ & End &
      Keep & Vars & _ & Through & Back & _ & _ & _ & Paid & _ & Post & Next) & _).
  set (trace := ((((((history ++ trail) ++ es) ++ ps) ++ ns) ++ start_events) ++ body)).
  destruct r2 as [out|err].
  2: { left. exists policy,trace,rho,(replaced a cl d seen),[sf;b;c;f],err,(State H d).
       split; [|exact (conj Through Back)]. destruct Paid as (events' & Walk & Price).
       unfold trace. rewrite <- !app_assoc in Price. rewrite <- !app_assoc. exact (follow_part _ _ _ _ _ _ Prior Walk Price). }
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < sf) by exact (Below _ _ Lookup).
  assert (Old : a <> b).
  { intros ->. destruct Keep as (_ & Term & _).
    destruct End as (gen' & cs' & Changed & _).
    cbn [memory] in Changed. rewrite Changed in Term.
    assert (Found : lookup b ((sf,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: N) = Some (Cell g (around h cs)))
      by (rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Lookup|lia]).
    rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Found)) in Term.
    unfold enc_of_term in Term. discriminate Term. }
  destruct (recorded_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Low Fresh Last Old Level Put Change) as (Z & x & y & z & Shape & Values & Ranges & Moved).
  destruct (completed_layout a Z n f c b sf x y z (Cell 1 (enc_expression [(ix,1%Z)] 0)) H d h g cs _
    Low Fresh Last Old (Nat.lt_neq _ _ Earlier)
    ltac:(rewrite <- Shape; exact Lookup) ltac:(rewrite <- Shape; exact End))
    as (R & Layout & Saved & Limits & Later).
  assert (Before : lookup a ((sf,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: N) = Some (Cell g (around h cs)))
    by (rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Lookup|lia]).
  destruct (completed_view _ _ _ _ _ _ _ Before End) as (Same & _).
  cbn [memory] in Same.
  assert (Stay : forall p val, root p <> a -> fetch N p = Some val -> fetch H p = Some val).
  { intros p val Apart Read. rewrite Same by exact Apart.
    rewrite NativeCxxLogic.fetch_there; [exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Below)). }
  destruct Next as (end_events & held & _ & Branch).
  right. exists policy,(trace ++ end_events),rho,held,sf,H,d,R,(Cell 1 (enc_expression [(ix,1%Z)] 0)),
    x,y,z,(memory (blocks final)),(next (blocks final)),vt'.
  split; [exact Old|]. split; [exact (Nat.lt_neq _ _ Earlier)|]. split; [exact Layout|].
  split; [exact (eq_trans Saved Values)|]. split; [exact (eq_trans Limits Ranges)|].
  split; [exact (Later M Moved)|]. split; [exact Vars|]. split; [exact Keep|].
  split; [exact (Stay index _ ltac:(change (c <> a);lia) Ix)|]. split; [exact (Stay ty _ Away Ty)|].
  split; [exact (Stay q _ Other Factors)|].
  destruct Branch as [(Good & _ & Path & Steps' & Ready & Built & Size & Choice)|
    (err & Bad & Error & _ & _ & Path & Steps' & Ready)].
  - right. split.
    { destruct Path as (events' & Walk & Price).
      unfold trace. rewrite <- !app_assoc in Price. rewrite <- !app_assoc. exact (follow_part _ _ _ _ _ _ Prior Walk Price). }
    split; [exact Steps'|]. split; [exact Ready|]. split; [exact Built|]. split; [exact Size|].
    eexists. split; [|exact Choice]. unfold trace. now rewrite !app_assoc.
  - left. exists err. split; [exact Error|]. split.
    { destruct Post as [[Good _]|(other & _ & _ & Restored)]; [rewrite Good in Bad; discriminate|exact Restored]. }
    split; [|exact (conj Steps' Ready)].
    destruct Path as (events' & Walk & Price).
    unfold trace. rewrite <- !app_assoc in Price. rewrite <- !app_assoc. exact (follow_part _ _ _ _ _ _ Prior Walk Price).
Qed.
