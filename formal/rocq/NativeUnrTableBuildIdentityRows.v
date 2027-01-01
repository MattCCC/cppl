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
From CppL Require Import NativeUnrTableBuildRemainderInsert NativeUnrTableBuildDividend
  NativeUnrTableBuildRunFinish NativeUnrTableBuildRunValue NativeUnrTableBuildRemainder NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope
  NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
  NativeUnrTableVariableReturn NativeUnrTableVariableLayout NativeUnrTablePathConverted
  NativeUnrTablePathConvertText NativeUnrTablePathRemainderText NativeUnrTablePathWrapPush
  NativeUnrTablePathSingleton NativeUnrBufferReview.
From CppL Require NativeUnrBufferClosures NativeUnrBufferActive LinearConsistency NativeKernelLinearDivisionModel.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Local Abbreviation dividend_heap N d f ix iy :=
  (quotient_store (quotient_store N d (V_index ix)) f (V_index iy)).
Local Abbreviation dividend_stack n d f k K :=
  (Automatic f :: Automatic d :: quotient_stack n k K).
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildReturn NativeUnrTableBuildDivisor.
From CppL Require Import NativeUnrTableBuildLiteral.
From CppL Require Semantics.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildWrapTools.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.



Local Abbreviation work_heap N d f ix iy b rs z s l ptr :=
  (literal_store (rest_terms b (dividend_heap N d f ix iy) (enc_expression rs z) s iy) l ptr).
Local Abbreviation work_stack n d f b l k K :=
  (Automatic l :: remainder_stack b (dividend_stack n d f k K)).
From CppL Require Import NativeUnrTableBuildDivisionBounds NativeUnrTableBuildSameSign
  NativeUnrTableBuildBoundsCalls NativeUnrTableBuildUnknown NativeUnrTableBuildKnown
  NativeUnrTableBuildEither NativeUnrTablePathEqualityCall.
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTableNaturalInsert
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractBridge
  NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease NativeUnrTableCoefficients
  NativeUnrTablePathWrapTerm NativeUnrTablePathRangeInsert NativeUnrTablePathEquality.
From CppL Require NativeKernelCertificate.

Definition identity_put j q arg k := Invoke 137 (inserting (result_terms j) (payload q) [arg]) k.

Lemma identity_insert : forall i origin first plan sigma own h k K M c j g q ix arg z D cq t keys rs head,
  let L := working j M g rs 0 in let cmd := identity_put j q arg k in
  let node := at_host i sigma own h cmd K in let site := (sigma,Running cmd K (State L c)) in
  natural_table T_terms D cq 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  NativeKernelCertificate.row_found ix rs = false ->
  fetch L (payload q) = Some (V_index ix) -> fits_index ix -> fits_wide z ->
  insert_arguments T_terms L 137 [arg] (V_wide z) (V_wide z) ->
  copy_walk (actual i) first head node -> through_call i origin (table_reply i plan) head site ->
  client_at i node site ->
  exists history saved gen result full tree more,
    let each := placed_rows rs (NativeKernelCertificate.rows_before ix rs) ix z result in
    let N := working j M gen each 0 in
    let target := (sigma,ends k K (State N (S c)) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    copy_walk (actual i) first history final /\
    through_call i origin (table_reply i plan) history target /\ client_at i final target /\
    natural_table T_terms full cq 0 tree more /\ rows tree = enc_terms each /\ rows_fit each.
Proof.
  intros * Table Rows Fit Missing Key Index Wide Args Walk Run At.
  pose proof (working_map j M g rs 0 c) as Map. rewrite <- Rows in Map.
  set (stored := HStore (State [] c) (State L c) (State (memory (blocks D)) (next (blocks D)))
    (operation D) (asked D)).
  assert (Natural : natural_table T_terms stored cq 0 t keys) by exact Table.
  assert (Own : own_object (result_terms j))
    by (split; [reflexivity|constructor;[eexists;reflexivity|constructor]]).
  destruct (insert_segment i plan (autos D) T_terms sigma own h k K L c (memory (blocks D))
    (next (blocks D)) (operation D) (asked D) cq 0 t keys g (result_terms j) (payload q) ix
    137 [arg] (V_wide z) (V_wide z) Natural Map Own Key Index Args (wide_coerces _ Wide) At)
    as (full & physical & es & body & ns & saved & N & f & result & t' & keys' & gen &
      Step & Safe & Costs & Alike & _ & _ & _ & _ & Clock & Later & Charge &
      Through & Ready & New & Field & Written & Body & Put & _).
  assert (Rank : forall pos hit, stands keys ix pos hit ->
    hit = false /\ pos = NativeKernelCertificate.rows_before ix rs).
  { intros * Stands.
    destruct (held_table _ _ _ _ _ _ Table Rows Fit) as (_ & _ & _ & _ & _ & Sorted).
    pose proof Table as (_ & _ & _ & (Keys & _) & _).
    unfold indexed in Keys. rewrite Rows in Keys.
    destruct (coefficient_rank rs keys ix pos hit Keys Sorted Stands) as [Number Found].
    split; [now rewrite <- Found|symmetry;exact Number]. }
  destruct (place_missing _ stored _ _ rs keys _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Natural)))
    (proj1 (proj2 (proj2 New))) Rows Rank Alike Put) as (_ & Time & Result).
  assert (Cost : f = S c) by exact (eq_trans (eq_sym Clock) Time). clear Clock. subst f.
  pose proof (saved_working j M g rs 0 _ _ _ N gen t' _ _ Written Field Result) as Store. subst N.
  exists (head ++ es),(at_clock saved (S c)),gen,result,full,t',keys'.
  split.
  - eapply copy_join; [exact Walk|]. apply followed_copy.
    eexists. exact (conj (physical_member _ _ _ _ _ Step) (eq_sym Costs)).
  - split.
    + apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 Through)]|].
      destruct result;intros [Lost|Lost];discriminate.
    + split;[exact Ready|]. split;[exact New|]. split;[exact Result|].
      destruct result; [|exact Fit]. apply NativeKernelLinear.every_insert;[exact Fit|exact (conj Index Wide)].
Qed.

Definition identity_emplace name x :=
  SExpr (ECall (EMember (EMember (EId "identity" []) "terms") "emplace")
    [EUn UDeref (EId name []);x]).
Definition identity_equal :=
  SIf false (SDecl TyAuto "divided" (IEq (ECall (EMethod EThis true C_Builder 457)
    [EUn UDeref (EId "dividend" []);EId "identity" []])))
    (CExpr (EUn UNot (EId "divided" []))) (SBlock (SReturn (Some (EId "divided" [])))) SSkip.
Definition identity_compare := SSeq identity_equal
  (SReturn (Some (ECall (EMethod EThis true C_Builder 452)
    [EUn UDeref (EId "dividend" []);EId "remainder" [];EId "divisor" [];EId "is_signed" []]))).
Definition identity_second :=
  SSeq (identity_emplace "rest" (EBraced (TyName "Wide" []) [EInt 1 SufNone])) identity_compare.
Definition identity_code :=
  SSeq (SDecl (TyName "Expression" []) "identity" INone)
    (SSeq (identity_emplace "quotient" (EId "divisor" [])) identity_second).

Lemma identity_site : forall tail,
  division_code (known_code tail) unknown_code -> tail = identity_code.
Proof.
  intros * Site.
  assert (At : division_code (known_code identity_code) unknown_code).
  { unfold division_code,remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail
          (literal_prefix (known_code identity_code) unknown_code)))))))).
    reflexivity. }
  unfold division_code,remainder_site in Site,At. rewrite At in Site. now injection Site.
Qed.

Definition identity_after a p n d f b l q j tail :=
  run_statement division_kind None
    (("identity",LObj (RClass C_Expression) (at_cell j))::divisor_env a p n d f b l (at_cell q)) tail
    (fun _ => done CNext) (fun u => Leave (Leave (known_cont a p n d f b l unknown_code u))).
Definition identity_index q := S (S q).
From CppL Require Import NativeUnrTableSubtractReference.
Ltac term_arguments E digit args :=
  lazymatch goal with |- direct_recording _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    refine (seen_passage_join ask_event write_event E [] _ _ [] _
      (NativeUnrTablePathConvertScope.arguments_observed ask_event write_event E _ state us args digit _ A fn k) _)
  end.

Ltac term_payload Get :=
  do 2 (expose_source; eapply (seen_pass_load ask_event write_event);
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|reflexivity|]);
  expose_source; eapply (seen_pass_part ask_event write_event); [exact Get|reflexivity|apply (seen_resting ask_event write_event)].

Local Ltac emplace_key E Cell key arg :=
  let Mark := fresh "Mark" in let digit := fresh "digit" in let r := fresh "arg" in
  expose_source;apply (seen_pass_order ask_event write_event);intro digit;cbv beta;
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "identity" []) "terms") = true) by (vm_compute; reflexivity);
  rewrite Mark;
  term_arguments E digit [RLoc (payload key);arg];
  [constructor; [intro r;term_payload Cell|constructor;[intro r;apply (seen_resting ask_event write_event)|constructor]]
  |apply (seen_resting ask_event write_event)].

Lemma identity_begin_trace : forall E a p n d f b l q M K ix,
  let c := checked_wide a p n d f b l q unknown_code identity_code in
  let j := identity_index q in let L := working j M 0 [] 0 in
  let call := identity_after a p n d f b l q j identity_second in
  lookup d L = Some (Cell 0 (index_box true (V_index ix))) ->
  direct_recording E [] (Running c K (State M j))
    (Running (identity_put j d (RLoc (at_cell q)) (fun _ => call)) (Automatic j :: K)
      (State L (S (S j)))).
Proof.
  intros * Key. expose_source. apply (seen_pass_begin ask_event write_event). emplace_key E Key d (RLoc (at_cell q)).
Qed.

Lemma identity_begin : forall E a p n d f b l q M K ix,
  let c := checked_wide a p n d f b l q unknown_code identity_code in
  let j := identity_index q in let L := working j M 0 [] 0 in
  let call := identity_after a p n d f b l q j identity_second in
  lookup d L = Some (Cell 0 (index_box true (V_index ix))) ->
  passage E [] (Running c K (State M j))
    (Running (identity_put j d (RLoc (at_cell q)) (fun _ => call)) (Automatic j :: K)
      (State L (S (S j)))).
Proof.
  intros * Key. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (identity_begin_trace E a p n d f b l q M K ix Key))).
Qed.

Lemma identity_more_trace : forall E a p n d f b l q M K c iy,
  let j := identity_index q in let prior := identity_after a p n d f b l q j identity_second in
  let call := identity_after a p n d f b l q j identity_compare in
  lookup f M = Some (Cell 0 (index_box true (V_index iy))) ->
  direct_recording E [] (Running prior K (State M c))
    (Running (identity_put j f (RVal (V_wide 1)) (fun _ => call)) K (State M (S c))).
Proof.
  intros * Key. emplace_key E Key f (RVal (V_wide 1)).
Qed.

Lemma identity_more : forall E a p n d f b l q M K c iy,
  let j := identity_index q in let prior := identity_after a p n d f b l q j identity_second in
  let call := identity_after a p n d f b l q j identity_compare in
  lookup f M = Some (Cell 0 (index_box true (V_index iy))) ->
  passage E [] (Running prior K (State M c))
    (Running (identity_put j f (RVal (V_wide 1)) (fun _ => call)) K (State M (S c))).
Proof.
  intros * Key. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (identity_more_trace E a p n d f b l q M K c iy Key))).
Qed.

Local Abbreviation body_stack n d f b l q k K :=
  (Automatic (identity_index q) :: Automatic q :: work_stack n d f b l k K).
Local Abbreviation body_heap N d f ix iy b rs z s l ptr q v :=
  (divisor_store (work_heap N d f ix iy b rs z s l ptr) q v).

Lemma identity_exception : forall i origin first plan sigma own h k K a N n H g ds cs d f b l q
    ix iy rs z s ptr v gen rows history clock err,
  let F := body_stack n d f b l q k K in
  let L := working (identity_index q) (body_heap N d f ix iy b rs z s l ptr q v) gen rows 0 in
  let node := response_point (actual i) sigma own h (finish_quotient n) F (Thrown err) 0 in
  let site := (sigma,Unwound err F (State L clock)) in
  lookup a N = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  copy_walk (actual i) first history node -> through_call i origin (table_reply i plan) history site ->
  client_at i node site ->
  bound_end i origin first plan sigma own k K a N n H.
Proof.
  intros * Get Walk Run At.
  destruct (response_progress i origin history plan sigma own h (finish_quotient n) F L clock (Thrown err)
    (finish_quotient n) (quotient_stack n k K) (State N clock) (Thrown err) [] Run At
    ltac:(do 8 apply pass_drop;apply resting))
    as (es & out & saved & Cost & Paid & Step & End & Seen).
  exists (history ++ es),saved,clock,(Thrown err),g,ds,cs.
  rewrite (update_same _ _ _ Get). split; [|exact (conj End Seen)].
  eapply copy_join; [exact Walk|]. apply followed_copy.
  exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
Qed.

Definition compare_identity i own a :=
  forall origin first plan sigma h k K N n p d f b ix iy rs z s ptr q g H ds cs v head
    gen rows c,
    let j := identity_index q in let l := literal_clock b in
    let L := working j (body_heap N d f ix iy b rs z s l ptr q v) gen rows 0 in
    let F := body_stack n d f b l q k K in
    let cmd := identity_after a p n d f b l q j identity_compare in
    let site := (sigma,Running cmd F (State L c)) in let node := at_host i sigma own h cmd F in
    a <> d -> a < f -> f < b -> l < q ->
    lookup a N = Some (Cell g (around (with_disjunctions H ds) cs)) ->
    donor_rows rs z -> donor_rows [(iy,1%Z)] 0 -> donor_rows rows 0 -> fits_wide v ->
    copy_walk (actual i) first head node -> through_call i origin (table_reply i plan) head site ->
    client_at i node site ->
    bound_end i origin first plan sigma own k K a N n H.

Theorem identity_rows : forall i own a, compare_identity i own a -> identity_runs i own a.
Proof.
  intros * Finish origin first plan sigma h k K N n p d f b ix iy rs z s ptr q g H ds cs tail v head
    l W F cmd site node Code Apart Early Low Prior Later Ne X Y Get Terms1 Terms2 Wide Large Walk Run At.
  apply identity_site in Code. subst tail.
  set (j := identity_index q). set (P := divisor_store W q v).
  set (J := Automatic j :: F). set (L := working j P 0 [] 0).
  set (c := S (S j)). set (one := identity_after a p n d f b l q j identity_second).
  set (call := identity_put j d (RLoc (at_cell q)) (fun _ => one)).
  unfold l,literal_clock in Later.
  assert (Base : lookup a N = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold W,literal_store,rest_terms,sign_heap,operand_store,quotient_store,l,literal_clock in Get.
    do 6 rewrite NativeCxxHeapLogic.lookup_cons_ne in Get by lia. exact Get. }
  assert (Quot : lookup d L = Some (Cell 0 (index_box true (V_index ix)))).
  { unfold L,working,P,divisor_store,W,literal_store,rest_terms,sign_heap,operand_store,
      quotient_store,l,literal_clock,j,identity_index.
    do 7 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (client_progress i origin head plan sigma own h cmd F P j (fun _ => call) J
    (State L c) (Normal (RVal VUnit)) [] Run At
    (identity_begin (actual i) a p n d f b l q P F ix Quot))
    as (es & out & saved & Cost & Paid & Step & Through & Seen).
  assert (Key : fetch L (payload d) = Some (V_index ix)).
  { unfold fetch. change (root (payload d)) with d. rewrite Quot. reflexivity. }
  assert (Val : fetch L (at_cell q) = Some (V_wide v)).
  { unfold L,working,j,identity_index. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (empty_terms (header_storage c) (NativeCxxLogic.below_nil 0)) as Empty.
  destruct (identity_insert i origin first plan sigma own saved (fun _ => one) J P c j 0 d ix
    (RLoc (at_cell q)) v _ 0 Leaf [] [] (head ++ es) Empty eq_refl I eq_refl Key X Wide
    (EmplaceLocal T_terms L _ _ Val (simple_wide _ Wide))
    (copy_join _ _ _ _ _ _ Walk (followed_copy _ _ _ _ (ex_intro _ out
       (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost)))))) Through Seen)
    as (es1 & h1 & tag & [u|err] & D & t & keys & Walk1 & Run1 & At1 & Table & Rows & Fit).
  2: { exact (identity_exception i origin first plan sigma own h1 k K a N n H g ds cs d f b l q
         ix iy rs z s ptr v tag [] es1 (S c) err Base Walk1 Run1 At1). }
  set (L1 := working j P tag [(ix,v)] 0).
  assert (Rest : lookup f L1 = Some (Cell 0 (index_box true (V_index iy)))).
  { unfold L1,working,P,divisor_store,W,literal_store,rest_terms,sign_heap,operand_store,
      quotient_store,l,literal_clock,j,identity_index.
    do 6 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  set (next := identity_after a p n d f b l q j identity_compare).
  set (second := identity_put j f (RVal (V_wide 1)) (fun _ => next)).
  destruct (client_progress i origin es1 plan sigma own h1 one J L1 (S c) (fun _ => second) J
    (State L1 (S (S c))) (Normal (RVal VUnit)) [] Run1 At1
    (identity_more (actual i) a p n d f b l q L1 J (S c) iy Rest))
    as (es2 & out2 & h2 & Cost2 & Paid2 & Step2 & Through2 & Seen2).
  assert (Read : fetch L1 (payload f) = Some (V_index iy)).
  { unfold fetch. change (root (payload f)) with f. rewrite Rest. reflexivity. }
  assert (Missing : NativeKernelCertificate.row_found iy [(ix,v)] = false).
  { rewrite NativeKernelCertificate.row_found_cons,(proj2 (Nat.eqb_neq _ _) Ne). reflexivity. }
  assert (Unit : fits_wide 1) by (unfold fits_wide;lia).
  destruct (identity_insert i origin first plan sigma own h2 (fun _ => next) J P (S (S c)) j tag f iy
    (RVal (V_wide 1)) 1 D 0 t keys [(ix,v)] (es1 ++ es2) Table Rows Fit Missing Read Y Unit
    (EmplaceValue T_terms L1 _ (simple_wide _ Unit))
    (copy_join _ _ _ _ _ _ Walk1 (followed_copy _ _ _ _ (ex_intro _ out2
       (conj (physical_client _ _ _ Step2) (eq_trans Paid2 (eq_sym Cost2)))))) Through2 Seen2)
    as (es3 & h3 & new & [reply|err] & B & tree & more & Walk3 & Run3 & At3 & Live & Final & Valid).
  2: { exact (identity_exception i origin first plan sigma own h3 k K a N n H g ds cs d f b l q
         ix iy rs z s ptr v new [(ix,v)] es3 (S (S (S c))) err Base Walk3 Run3 At3). }
  refine (Finish origin first plan sigma h3 k K N n p d f b ix iy rs z s ptr q g H ds cs v es3 new
    (insert_at (NativeKernelCertificate.rows_before iy [(ix,v)]) (iy,1%Z) [(ix,v)]) (S (S (S c)))
    Apart Low Prior Later Base Terms1 Terms2 _ Wide Walk3 Run3 At3).
  split; [unfold fits_wide;lia|]. exists B,tree. split.
  - exact (held_table _ _ _ _ _ _ Live Final Valid).
  - exact (proj2 (proj2 (proj2 (proj2 Live)))).
Qed.
