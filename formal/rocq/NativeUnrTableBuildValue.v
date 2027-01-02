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
From CppL Require Import NativeUnrTableBuildIdentityRows NativeUnrTablePathEqualityText.
Local Abbreviation body_stack n d f b l q k K :=
  (Automatic (identity_index q) :: Automatic q :: work_stack n d f b l k K).
Local Abbreviation body_heap N d f ix iy b rs z s l ptr q v :=
  (divisor_store (work_heap N d f ix iy b rs z s l ptr) q v).

Definition identity_exit n v :=
  Leave (Leave (Leave (Leave (Leave (Leave (Leave (Leave (finish_quotient n v)))))))).
From CppL Require Import NativeUnrTableSubtractReference.
Definition compared_with (keep : bool) n a b q k :=
  forall E M c K value v s fields rs z,
    fits_wide v -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
    lookup b M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
    fetch M (at_cell q) = Some (V_wide v) -> fetch M (at_cell (S b)) = Some (VBool s) ->
    passage E [] (Running (k (rejected value)) K (State M c))
      (Running (identity_exit n (rejected value)) K (State M (S c))) /\
    exists ret, (forall ok out, ret (RVal (VExp RUnit (RClass C_CoreError) ok out)) =
      identity_exit n (RVal (VExp RUnit (RClass C_CoreError) ok out))) /\
      (if keep then direct_recording E [] else passage E []) (Running (k (accepted value)) K (State M c))
        (Running (Invoke 452 (known_args a (payload b) (at_cell (S (S b))) v s) ret) K (State M (S (S c)))).

Definition compared := compared_with false.

Lemma identity_equality_traced : forall E a p n d f b l q j M K c fields rs z,
  let cmd := identity_after a p n d f b l q j identity_compare in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  exists k, compared_with true n a b q k /\
    direct_recording E [] (Running cmd K (State M c))
      (Running (equality a (payload b) (at_cell j) k) K (State M (S c))).
Proof.
  intros * Get Read. eexists. split.
  2: { expose_source. apply (seen_pass_order ask_event write_event);intro digit. cbv beta.
       term_arguments E digit [RLoc (payload b);RLoc (at_cell j)].
       - constructor;[intro k;term_payload Read|]. constructor;[intro k;apply (seen_resting ask_event write_event)|constructor].
       - expose_source. eapply (seen_pass_peek ask_event write_event); [exact Get|reflexivity|apply (seen_resting ask_event write_event)]. }
  intros R L t F value v s fs vs y Wide Builder Dividend Divisor Sign.
  split.
  - bounds_declare.
    assert (Mark : NativeUnrMarks.given_here NativeUnrRun.kernel_marks division_scope "divided" = false)
      by (vm_compute;reflexivity).
    rewrite Mark. expose_source. eapply pass_load;
      [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. apply pass_leave. expose_source. apply resting.
  - eexists. split.
    2: { expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
      eapply (seen_pass_load ask_event write_event);[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]. apply (seen_pass_leave ask_event write_event). expose_source. apply (seen_pass_order ask_event write_event);intro digit. cbv beta.
      term_arguments R digit [RLoc (payload b);RLoc (at_cell (S (S b)));RVal (V_wide v);RVal (VBool s)].
      - constructor;[intro k;term_payload Dividend|]. constructor;[intro k;apply (seen_resting ask_event write_event)|].
        constructor;[intro k|constructor;[intro k|constructor]].
        + expose_source. eapply (seen_pass_load ask_event write_event); [exact Divisor|reflexivity|reflexivity|expose_source].
          rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind v) Wide)).
          apply (seen_resting ask_event write_event).
        + expose_source. eapply (seen_pass_load ask_event write_event); [exact Sign|destruct s;reflexivity|reflexivity|expose_source].
          rewrite (NativeCxxInteger.convert_in_kind KBool (Z.b2z s) ltac:(destruct s;reflexivity)).
          apply (seen_resting ask_event write_event).
      - expose_source. eapply (seen_pass_peek ask_event write_event);[exact Builder|reflexivity|apply (seen_resting ask_event write_event)]. }
    intros [] out;reflexivity.
Qed.

Lemma identity_equality_trace : forall E a p n d f b l q j M K c fields rs z,
  let cmd := identity_after a p n d f b l q j identity_compare in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  exists k, compared n a b q k /\
    direct_recording E [] (Running cmd K (State M c))
      (Running (equality a (payload b) (at_cell j) k) K (State M (S c))).
Proof.
  intros * Get Read. destruct (identity_equality_traced E a p n d f b l q j M K c fields rs z Get Read)
    as (k & Back & Start).
  exists k. split;[|exact Start].
  intros R L t F value v s fs vs y Wide Builder Dividend Divisor Sign.
  destruct (Back R L t F value v s fs vs y Wide Builder Dividend Divisor Sign)
    as (Failure & ret & Exit & Next).
  split;[exact Failure|]. exists ret. split;[exact Exit|]. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Next)).
Qed.

Lemma identity_equality : forall E a p n d f b l q j M K c fields rs z,
  let cmd := identity_after a p n d f b l q j identity_compare in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  exists k, compared n a b q k /\
    passage E [] (Running cmd K (State M c))
      (Running (equality a (payload b) (at_cell j) k) K (State M (S c))).
Proof.
  intros * Get Read. destruct (identity_equality_trace E a p n d f b l q j M K c fields rs z Get Read)
    as (k & Back & Start).
  exists k. split;[exact Back|]. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Start)).
Qed.

Lemma identity_leave : forall i origin first plan sigma own h k K a N n H tag ds cs
    head call F M clock prior f result,
  let node := response_point (actual i) sigma own h call F prior 0 in
  let site := (sigma,ends call F (State M clock) prior) in
  let P := update a (Cell tag (around (with_disjunctions H ds) cs)) N in
  copy_walk (actual i) first head node ->
  through_call i origin (table_reply i plan) head site ->
  client_at i node site ->
  passage (actual i) [] (ends call F (State M clock) prior)
    (ends (finish_quotient n) (quotient_stack n k K) (State P f) result) ->
  bound_end i origin first plan sigma own k K a N n H.
Proof.
  intros * Walk Run At Finish.
  destruct (response_progress i origin head plan sigma own h call F M clock prior
    (finish_quotient n) (quotient_stack n k K) (State P f) result [] Run At Finish)
    as (es & out & saved & Cost & Paid & Step & End & Seen).
  exists (head ++ es),saved,f,result,tag,ds,cs. split; [|exact (conj End Seen)].
  eapply copy_join; [exact Walk|]. apply followed_copy.
  exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
Qed.

Theorem identity_complete : forall i own a, compare_identity i own a.
Proof.
  intros i own a origin first plan sigma h k K N n p d f b ix iy rs z s ptr q g H ds cs v head
    gen rows c j l L F cmd site node Apart Low Prior Later Get Terms1 Terms2 Terms3 Wide Walk Run At.
  unfold l,literal_clock in Later.
  assert (Link : lookup a L = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold L,working,divisor_store,literal_store,rest_terms,sign_heap,operand_store,quotient_store,
      l,literal_clock,j,identity_index.
    do 8 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  assert (Dividend : lookup b L = Some (Cell 0 (operand_box true (enc_expression rs z)))).
  { unfold L,working,divisor_store,literal_store,rest_terms,sign_heap,l,literal_clock,j,identity_index.
    do 5 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Read : fetch L (payload b) = Some (enc_expression rs z)).
  { unfold fetch. change (root (payload b)) with b. rewrite Dividend. reflexivity. }
  assert (Identity : lookup j L = Some (Cell gen (enc_expression rows 0)))
    by apply NativeCxxHeapLogic.lookup_cons_eq.
  destruct (bounds_builder _ _ _ _ _ Link) as (fields & Builder).
  destruct (identity_equality (actual i) a p n d f b l q j L F c fields rs z Builder Dividend)
    as (call & Result & Text).
  set (test := equality a (payload b) (at_cell j) call).
  destruct (client_progress i origin head plan sigma own h cmd F L c (fun _ => test) F (State L (S c))
    (Normal (RVal VUnit)) [] Run At Text)
    as (es & out & saved & Cost & Paid & Step & Through & Seen).
  pose proof Terms1 as (Zfit & A & left & Held & Small).
  destruct Terms3 as (Zero & B & right & Terms & Room).
  set (bits := operand_box true (expression_at left z)).
  set (D := HStore (State [] c) (State (update b (Cell 0 bits) L) c) (blocks A) (operation A) (asked A)).
  assert (Physical : spot_fetch D (Auto (payload b)) = Some (expression_at left z)).
  { change (fetch (update b (Cell 0 bits) L) (payload b) = Some (expression_at left z)).
    unfold fetch. change (root (payload b)) with b.
    rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Dividend). reflexivity. }
  set (Y := expression_view L j c B right gen 0).
  destruct (equality_invoked i plan sigma own saved F L (S c) a (payload b) (at_cell j) rs rows z 0 call
    D (Auto (payload b)) left Y (Auto (at_cell j)) right g (with_disjunctions H ds) cs Link Read
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Identity) ltac:(change (b <> a);lia)
    ltac:(change (j <> a);unfold j,identity_index;lia) Zfit Zero Physical Held Small
    (view_at _ _ _ _ _ _ _ _ Identity) Terms Room Seen)
    as (Q & clock & result & Effect & qs & events & top & Path & Same & After & End & Charge).
  assert (All : through_call i origin (table_reply i plan) ((head ++ es) ++ qs)
    (sigma,ends call F (State Q clock) result)).
  { apply keep_course;[eapply course_app;[exact (proj1 Through)|exact (proj1 After)]|].
    destruct result;intros [Bad|Bad];discriminate Bad. }
  assert (Prefix : copy_walk (actual i) first ((head ++ es) ++ qs)
    (response_point (actual i) sigma own top call F result 0)).
  { eapply copy_join.
    - eapply copy_join; [exact Walk|]. apply followed_copy.
      exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
    - apply followed_copy. exists events. now split. }
  destruct (equality_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Effect)
    as ([new [xs Written]] & Unit). subst Q.
  set (cl := Cell new (around (with_disjunctions H ds) xs)).
  set (P := update a cl N).
  set (R := working j (body_heap P d f ix iy b rs z s l ptr q v) gen rows 0).
  assert (Shape : update a cl L = R).
  { unfold L,R,working,divisor_store,literal_store,rest_terms,sign_heap,operand_store,quotient_store,
      l,literal_clock,j,identity_index.
    do 8 rewrite NativeUnrTableTree.update_cons_ne by lia. reflexivity. }
  unfold cl in Shape. rewrite Shape in All,End.
  destruct result as [answer|err].
  2: { refine (identity_leave i origin first plan sigma own top k K a N n H new ds xs
         ((head ++ es) ++ qs) call F R clock (Thrown err) clock (Thrown err) Prefix All End _).
       do 8 apply pass_drop. apply resting. }
  destruct Unit as (ok & value & ->).
  assert (Next : lookup a R = Some (Cell new (around (with_disjunctions H ds) xs))).
  { rewrite <- Shape. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Link). }
  assert (Dvd : lookup b R = Some (Cell 0 (operand_box true (enc_expression rs z)))).
  { rewrite <- Shape. rewrite NativeCxxHeapLogic.lookup_update_other by lia. exact Dividend. }
  assert (Divisor : fetch R (at_cell q) = Some (V_wide v)).
  { unfold R,working. rewrite NativeCxxLogic.fetch_there by (change (q <> j);unfold j,identity_index;lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Sign : fetch R (at_cell (S b)) = Some (VBool s)).
  { unfold R,working,divisor_store,literal_store,rest_terms,sign_heap,j,identity_index,l,literal_clock.
    do 4 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    rewrite use_stored_sign. exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (bounds_builder _ _ _ _ _ Next) as (fs & Obj).
  destruct (Result (actual i) R clock F value v s fs rs z Wide Obj Dvd Divisor Sign)
    as (Bad & ret & Callback & Text').
  destruct ok.
  2: { refine (identity_leave i origin first plan sigma own top k K a N n H new ds xs
         ((head ++ es) ++ qs) call F R clock (Normal (rejected value)) (S clock)
         (Normal (rejected value)) Prefix All End _).
       cbn [ends]. eapply (passage_join (actual i) [] _ _ [] _ Bad). do 8 apply pass_leave. apply resting. }
  set (next_call := Invoke 452 (known_args a (payload b) (at_cell (S (S b))) v s) ret).
  destruct (response_progress i origin ((head ++ es) ++ qs) plan sigma own top call F R clock
    (Normal (accepted value)) (fun _ => next_call) F (State R (S (S clock)))
    (Normal (RVal VUnit)) [] All End Text')
    as (more & out' & saved' & Cost' & Paid' & Step' & Through' & Ready).
  assert (Fetch1 : fetch R (payload b) = Some (enc_expression rs z)).
  { unfold fetch. change (root (payload b)) with b. rewrite Dvd. reflexivity. }
  assert (Fetch2 : fetch R (at_cell (S (S b))) = Some (enc_expression [(iy,1%Z)] 0)).
  { unfold R,working,divisor_store,literal_store,rest_terms,l,literal_clock,j,identity_index.
    do 3 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (known_invoked i plan sigma own saved' ret F R (S (S clock))
    a (payload b) (at_cell (S (S b))) v s rs z [(iy,1%Z)] 0 new H xs ds Next
    ltac:(change (b <> a);lia) ltac:(change (S (S b) <> a);lia)
    Fetch1 Fetch2 Terms1 Terms2 Wide Ready) as Done.
  refine (gather_bounds i origin first plan sigma own k K a N n H (((head ++ es) ++ qs) ++ more)
    saved' next_call F R (S (S clock)) ret _ Through' Done _).
  - eapply copy_join;[exact Prefix|]. apply followed_copy.
    exists out'. exact (conj (physical_client _ _ _ Step') (eq_trans Paid' (eq_sym Cost'))).
  - intros tag ns ys tick [ans|err] Ok cell.
    all: unfold R,working,divisor_store,literal_store,rest_terms,sign_heap,operand_store,
      quotient_store,l,literal_clock,j,identity_index,P;
      do 8 rewrite NativeUnrTableTree.update_cons_ne by lia;rewrite NativeCxxHeapLogic.update_update.
    + destruct Ok as (ok & value' & ->). cbn [ends]. rewrite Callback. do 8 apply pass_leave. apply resting.
    + do 8 apply pass_drop. apply resting.
Qed.

Theorem value_invoked : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree (A : NativeCxxValue.state) (method part : nat) X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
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
  intros i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra cmd origin first.
  exact (value_to_identity i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    (identity_rows i own a (identity_complete i own a))).
Qed.
