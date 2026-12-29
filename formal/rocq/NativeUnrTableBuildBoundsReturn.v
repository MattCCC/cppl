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

Definition unknown_code := SSeq divisor_checked
  (SReturn (Some (ECall (EMethod EThis true C_Builder 453)
    [EUn UDeref (EId "dividend" []);EId "remainder" [];EUn UDeref (EId "divisor" []);
     EId "is_signed" []]))).

Lemma remainder_codes : forall known rest,
  division_code known rest -> rest = unknown_code.
Proof.
  intros * Site.
  assert (At : exists tail, division_code tail unknown_code).
  { unfold division_code,remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists tail, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail (literal_prefix tail unknown_code)))))))).
    eexists. reflexivity. }
  destruct At as [tail At]. unfold division_code,remainder_site in Site,At.
  rewrite At in Site. injection Site as _ ->. reflexivity.
Qed.

Lemma ready_bounds : forall M a ds limits G r U,
  NativeKernelLinear.builder_at M a ds limits G r U ->
  exists tag H ns cs, lookup a M = Some (Cell tag (around (with_disjunctions H ns) cs)).
Proof.
  intros * Builder.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
  exists g,(Surroundings (VRef pc) lv (VRef pl) (enc_fuel r)
    (VVec (RClass C_ArithmeticVariable) (NativeKernelLinearValues.enc_vars (Linear.svars U) hints))
    [] [(F_variables_,map_value T_variables (map var_row vt));
        (F_values_,map_value T_values (map value_row xt));
        (F_divisions_,map_value T_divisions (map division_row dt));
        (F_ranges_,map_value T_ranges (map range_row rt))]),
    (map enc_disjunction (map LinearCanonical.canonical_pair (Linear.sdisj U))),
    (map enc_constraint (map LinearCanonical.canonical (Linear.scons U))). exact Look.
Qed.

Lemma remainder_fields : forall a M g H ds cs tag ns xs r,
  let N := update a (Cell tag (around (with_disjunctions H ns) xs)) M in
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  NativeKernelLinear.level_at M a r ->
  NativeKernelLinear.level_at N a r /\ NativeUnrTableBuildCacheRestore.retained a M N.
Proof.
  intros * Get Level.
  pose proof (NativeCxxHeapLogic.lookup_update_same a
    (Cell tag (around (with_disjunctions H ns) xs)) M _ Get) as New.
  unfold NativeKernelLinear.level_at,fetch in Level.
  change (root _) with a in Level. rewrite Get in Level.
  split.
  - unfold N,NativeKernelLinear.level_at,fetch. change (root _) with a. now rewrite New.
  - unfold N. apply NativeUnrTableBuildCacheRestore.retain_fields;
      unfold fetch;change (root _) with a;rewrite New,Get;reflexivity.
Qed.

Definition bound_return n (ret : rv -> command) :=
  forall ok payload, ret (RVal (VExp RUnit (RClass C_CoreError) ok payload)) =
    Leave (Leave (Leave (Leave (Leave (Leave (Leave (finish_quotient n
      (RVal (VExp RUnit (RClass C_CoreError) ok payload))))))))).

Ltac bounds_arguments E digit args :=
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state us args digit _ A fn k) _)
  end.

Ltac bounds_deref Get :=
  do 2 (expose_source; eapply pass_load;
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|reflexivity|]);
  expose_source; eapply pass_part; [exact Get|reflexivity|apply resting].

Lemma use_stored_sign : forall s, stored_sign s = VBool s.
Proof.
  intros. unfold stored_sign. rewrite (NativeCxxInteger.convert_in_kind KBool (Z.b2z (Z.of_nat (sign_number s) =? 0)%Z)
    ltac:(destruct s;reflexivity)). destruct s;reflexivity.
Qed.

Lemma unknown_enter : forall E a p n d f b l M K rs z s iy ptr q vs u fields,
  let W := literal_store (rest_terms b M (enc_expression rs z) s iy) l ptr in
  let L := operand_store W q (enc_expression vs u) in
  let c := Begin (operand_box true (enc_expression vs u)) (divisor_tail a p n d f b l unknown_code) in
  S (S b) < l -> l < q -> fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, bound_return n ret /\
    passage E [] (Running c K (State W q))
      (Running (Invoke 453 (unknown_args a (payload b) (S (S b)) (payload q) s) ret)
        (Automatic q :: K) (State L (S (S q)))).
Proof.
  intros * Early Later Builder.
  assert (Dividend : lookup b L = Some (Cell 0 (operand_box true (enc_expression rs z)))).
  { unfold L,W,literal_store,rest_terms,sign_heap,operand_store.
    do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Divisor : lookup q L = Some (Cell 0 (operand_box true (enc_expression vs u))))
    by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Sign : fetch L (at_cell (S b)) = Some (VBool s)).
  { unfold L,W,literal_store,rest_terms,sign_heap,operand_store.
    do 3 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    rewrite use_stored_sign. exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  eexists. split.
  2: { bounds_declare. apply pass_order;intro digit. cbv beta.
    bounds_arguments E digit [RLoc (payload b);RLoc (at_cell (S (S b)));RLoc (payload q);RVal (VBool s)].
    - constructor;[intro k;bounds_deref Dividend|]. constructor;[intro k;apply resting|].
      constructor;[intro k;bounds_deref Divisor|]. constructor;[intro k|constructor].
      expose_source. eapply pass_load; [exact Sign|destruct s;reflexivity|reflexivity|expose_source].
      rewrite (NativeCxxInteger.convert_in_kind KBool (Z.b2z s) ltac:(destruct s;reflexivity)).
      apply resting.
    - expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting]. }
  intros [] v;reflexivity.
Qed.

(* Both remainder functions return through the original quotient frame.
   The builder's two constraint vectors may change, even on an early exit. *)
Definition bound_end i origin first plan sigma own k K a N n H :=
  exists history saved clock result tag ns xs,
    let target := (sigma,ends (finish_quotient n) (quotient_stack n k K)
      (State (update a (Cell tag (around (with_disjunctions H ns) xs)) N) clock) result) in
    let final := response_point (actual i) sigma own saved (finish_quotient n) (quotient_stack n k K) result 0 in
    copy_walk (actual i) first history final /\
    through_call i origin (table_reply i plan) history target /\ client_at i final target.

Lemma gather_bounds : forall i origin first plan sigma own k K a N n H
    head h cmd F M c ret,
  let node := at_host i sigma own h cmd F in let site := (sigma,Running cmd F (State M c)) in
  copy_walk (actual i) first head node ->
  through_call i origin (table_reply i plan) head site ->
  bounds_exit i site node plan sigma own ret F a M H ->
  (forall tag ns xs clock result, unit_answer result ->
     let cl := Cell tag (around (with_disjunctions H ns) xs) in
     passage (actual i) [] (ends ret F (State (update a cl M) clock) result)
       (ends (finish_quotient n) (quotient_stack n k K) (State (update a cl N) clock) result)) ->
  bound_end i origin first plan sigma own k K a N n H.
Proof.
  intros * Walk Run (es & saved & L & f & result & Path & Through & At & Ok & tag & ns & xs & ->) Finish.
  set (cl := Cell tag (around (with_disjunctions H ns) xs)).
  destruct (response_progress i site es plan sigma own saved ret F (update a cl M) f result
    (finish_quotient n) (quotient_stack n k K) (State (update a cl N) f) result []
    Through At (Finish tag ns xs f result Ok))
    as (more & out & final & Cost & Paid & Step & End & Here).
  exists (head ++ (es ++ more)),final,f,result,tag,ns,xs.
  split.
  - eapply copy_join; [exact Walk|]. apply followed_copy.
    exact (follow_part _ _ _ _ _ _ Path (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - split;[|exact Here].
    apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 End)]|].
    destruct result;intros [Lost|Lost];discriminate.
Qed.

Lemma unknown_return : forall i origin first plan sigma own h k K a N n H
    head p d f b ix iy rs z s ptr q vs u g ds cs,
  let l := literal_clock b in let W := work_heap N d f ix iy b rs z s l ptr in
  let F := work_stack n d f b l k K in
  let c := Begin (operand_box true (enc_expression vs u)) (divisor_tail a p n d f b l unknown_code) in
  let site := (sigma,Running c F (State W q)) in let node := at_host i sigma own h c F in
  a <> d -> a < f -> f < b -> l < q ->
  lookup a W = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  donor_rows rs z -> donor_rows [(iy,1%Z)] 0 -> donor_rows vs u ->
  copy_walk (actual i) first head node -> through_call i origin (table_reply i plan) head site ->
  client_at i node site ->
  bound_end i origin first plan sigma own k K a N n H.
Proof.
  intros * Apart Low Earlier Later Get Terms1 Terms2 Terms3 Walk Run At.
  set (L := operand_store W q (enc_expression vs u)).
  set (J := Automatic q :: F).
  unfold l,literal_clock in Later.
  assert (Link : lookup a L = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold L,operand_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (bounds_builder _ _ _ _ _ Link) as (fields & Builder).
  destruct (unknown_enter (actual i) a p n d f b l (dividend_heap N d f ix iy) F rs z s iy ptr q vs u
    fields ltac:(unfold l,literal_clock;lia) Later Builder) as (ret & Callback & Text).
  set (cmd := Invoke 453 (unknown_args a (payload b) (S (S b)) (payload q) s) ret).
  destruct (client_progress i origin head plan sigma own h c F W q (fun _ => cmd) J (State L (S (S q)))
    (Normal (RVal VUnit)) [] Run At Text)
    as (es & out & saved & Cost & Paid & Step & Through & Seen).
  assert (Dividend : fetch L (payload b) = Some (enc_expression rs z)).
  { unfold L,W,literal_store,rest_terms,sign_heap,operand_store,l,literal_clock.
    do 4 rewrite NativeCxxLogic.fetch_there by (change (root (payload b)) with b;lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Row : lookup (S (S b)) L = Some (Cell 1 (enc_expression [(iy,1%Z)] 0))).
  { unfold L,W,operand_store,literal_store,rest_terms,l,literal_clock.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Divisor : fetch L (payload q) = Some (enc_expression vs u)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  pose proof (unknown_invoked i plan sigma own saved ret J L (S (S q)) a (payload b) (S (S b))
    (payload q) s rs z [(iy,1%Z)] 0 vs u g H cs ds 1 Link ltac:(change (b <> a);lia)
    ltac:(lia) ltac:(change (q <> a);lia) Dividend Row Divisor Terms1 Terms2 Terms3 Seen) as Done.
  refine (gather_bounds i origin first plan sigma own k K a N n H (head ++ es)
    saved cmd J L (S (S q)) ret _ Through Done _).
  - eapply copy_join;[exact Walk|]. apply followed_copy.
    exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - intros tag ns xs clock [ans|err] Ok cl.
    all: unfold L,W,literal_store,rest_terms,sign_heap,operand_store,quotient_store,l,literal_clock;
      do 7 rewrite NativeUnrTableTree.update_cons_ne by lia.
    + destruct Ok as (ok & value & ->). cbn [ends]. rewrite Callback. do 7 apply pass_leave. apply resting.
    + do 7 apply pass_drop. apply resting.
Qed.

Definition identity_runs i own a :=
  forall origin first plan sigma h k K N n p d f b ix iy rs z s ptr q g H ds cs tail v head,
    let l := literal_clock b in let W := work_heap N d f ix iy b rs z s l ptr in
    let F := Automatic q :: work_stack n d f b l k K in
    let cmd := checked_wide a p n d f b l q unknown_code tail in
    let site := (sigma,Running cmd F (State (divisor_store W q v) (S (S q)))) in
    let node := at_host i sigma own h cmd F in
    division_code (known_code tail) unknown_code ->
    a <> d -> d < f -> a < f -> f < b -> l < q -> ix <> iy -> fits_index ix -> fits_index iy ->
    lookup a W = Some (Cell g (around (with_disjunctions H ds) cs)) ->
    donor_rows rs z -> donor_rows [(iy,1%Z)] 0 -> fits_wide v -> small_value v = false ->
    copy_walk (actual i) first head node -> through_call i origin (table_reply i plan) head site ->
    client_at i node site ->
    bound_end i origin first plan sigma own k K a N n H.

Theorem bounds_from_identity : forall i own a ds limits G slot gen cq gq xc xg rc rg,
  owed i -> fit (environment i) -> identity_runs i own a ->
  finish_bounds i own a ds limits G slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Identity r sigma h k K M n p op w s x y St done N d f b ix iy rs z known rest ptr q
    T plan history picks entry c site first l W F reached At Builder Prim Ops Resume Code Input
    Apart Early Low Prior Later Ne X Y Dividend (full & tr & Table & Rows & Cells) Model Links Branch.
  assert (Sign : rest = unknown_code) by exact (remainder_codes _ _ Code). subst rest.
  pose proof (received_rows _ _ Dividend) as Terms1.
  assert (Terms2 : donor_rows [(iy,1%Z)] 0).
  { apply received_rows. split.
    - cbn [rows_fit every fst snd]. split;[split;[exact Y|unfold fits_wide;lia]|exact I].
    - split;[unfold fits_wide;lia|]. exists full,0,tr. exact (conj Table Rows). }
  destruct (ready_bounds _ _ _ _ _ _ _ Model) as (g & H & ns & cs & Get).
  assert (Both : bound_end i site first plan picks own k K a N n H).
  { destruct Branch as [(tail & v & -> & Wide & Large & Walk & Run & Seen)|
      (vs & u & Value & Walk & Run & Seen)].
    - exact (Identity site first plan picks entry k K N n p d f b ix iy rs z s ptr q g H ns cs tail v
        history Code Apart Early Low Prior Later Ne X Y Get Terms1 Terms2 Wide Large Walk Run Seen).
    - exact (unknown_return i site first plan picks own entry k K a N n H history p d f b ix iy
        rs z s ptr q vs u g ns cs Apart Low Prior Later Get Terms1 Terms2 (received_rows _ _ Value)
        Walk Run Seen). }
  destruct Both as (es & saved & clock & result & tag & nd & xs & Path & Through & End).
  set (cl := Cell tag (around (with_disjunctions H nd) xs)).
  pose proof (repeated_input _ _ _ _ _ _ _ _ _ Input (ex_intro _ cl eq_refl))
    as (Small & (Base & Shape) & Away & _ & OK & Key).
  pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Model) as Level.
  assert (Keep : NativeUnrTableBuildCacheRestore.retained a W N).
  { apply retain_fields.
    all: unfold W,literal_store,rest_terms,sign_heap,operand_store,quotient_store,l,literal_clock;
      do 6 rewrite NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity. }
  unfold W,literal_store,rest_terms,sign_heap,operand_store,quotient_store,l,literal_clock in Get,Level.
  do 6 rewrite NativeCxxHeapLogic.lookup_cons_ne in Get by lia.
  unfold NativeKernelLinear.level_at in Level.
  do 6 rewrite NativeCxxLogic.fetch_there in Level by (change (root _) with a;lia).
  destruct (remainder_fields a N g H ns cs tag nd xs r Get Level) as [Fuel Preserved].
  change (NativeKernelLinear.level_at (update a cl N) a r) in Fuel. rewrite Shape in Fuel.
  exists es,(response_point (actual i) picks own saved (finish_quotient n) (quotient_stack n k K) result 0).
  split;[exact Path|].
  refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg _ es plan picks saved Base clock result (finish_quotient n)
    (quotient_stack n k K) (update a cl N) clock result [] Ow Fit At Builder Prim Away Ops OK Key
    (follow_here _ _) Through End Small Fuel _ _).
  - cbn [snd]. rewrite Shape. apply resting.
  - intro. rewrite <- Shape. eapply retained_links; [|exact Links].
    exact (retain_next _ _ _ _ Keep Preserved).
Qed.

Theorem value_to_identity : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree (A : NativeCxxValue.state) (method part : nat) X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  identity_runs i own a ->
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
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra cmd origin first Finish Ow Fit.
  exact (value_to_bounds i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    (bounds_from_identity i own a ds limits G slot gen cq gq xc xg rc rg Ow Fit Finish)
    Ow Fit).
Qed.
