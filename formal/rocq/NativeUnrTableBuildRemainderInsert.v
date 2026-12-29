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
From CppL Require Import NativeUnrTableBuildDividend NativeUnrTableBuildRunFinish NativeUnrTableBuildRunValue
  NativeUnrTableBuildRemainder NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope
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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition dividend_checked :=
  SIf false SSkip (CExpr (EUn UNot (EId "dividend" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "dividend" []) "error") []])))) SSkip.
Definition sign_decl :=
  SDecl (TyConst (TyName "bool" [])) "is_signed"
    (IEq (EBin BEq (EMember (EId "type" []) "signedness") (EId "Signedness::Signed" []))).
Definition rest_expr := SDecl (TyName "Expression" []) "remainder" INone.
Definition rest_emplace :=
  SExpr (ECall (EMember (EMember (EId "remainder" []) "terms") "emplace")
    [EUn UDeref (EId "rest" []);EBraced (TyName "Wide" []) [EInt 1 SufNone]]).
Definition division_expression_tail tail :=
  SSeq dividend_checked (SSeq sign_decl (SSeq rest_expr (SSeq rest_emplace tail))).

Lemma rest_site : forall rest, remainder_site (dividend_prefix rest) ->
  exists tail, rest = division_expression_tail tail.
Proof.
  intros * Site.
  assert (At : exists tail, remainder_site (dividend_prefix (division_expression_tail tail))).
  { unfold remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists tail, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail tail))))))).
    eexists. reflexivity. }
  destruct At as [tail At]. unfold remainder_site in Site,At.
  rewrite At in Site. injection Site as <-. now exists tail.
Qed.

Lemma dividend_rejected : forall E a p n d f cl r tail b M K err,
  core_error err ->
  passage E (rejection_cost b err)
    (Running (Begin (operand_box false err) (dividend_tail a p n d f (division_expression_tail tail)))
      (Automatic f :: Automatic d :: K) (State ((f,r) :: (d,cl) :: M) b))
    (ends (finish_quotient n) K (State M (rejection_clock b err)) (rejected_type E b err)).
Proof.
  intros * (kind & msg & _ & ->).
  expose_source. apply pass_begin. cbn [born memory next].
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "dividend" = None)
    by (subst; vm_compute; reflexivity).
  assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "dividend" []) = false)
    by (subst; vm_compute; reflexivity).
  expose_source.
  lazymatch goal with |- context [NativeUnrSource.object_class ?m ?sc ?env ?e] =>
    change (NativeUnrSource.object_class m sc env e)
      with (NativeUnrMarks.declared_class m sc "dividend")
  end.
  rewrite Plain. expose_source. rewrite Outside. subst marks.
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|].
  expose_source. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|].
  destruct msg.
  { expose_source. do 3 apply pass_leave. apply resting. }
  unfold rejection_cost, rejected_type, rejection_clock. cbn [owns_storage orb].
  expose_source. apply pass_acquire. cbn [tick next memory].
  destruct (serve E _ _ _).
  - do 3 apply pass_drop. apply resting.
  - expose_source. do 3 apply pass_leave. apply resting.
Qed.

Definition remainder_env a p n d f b :=
  ("remainder",LObj (RClass C_Expression) (at_cell (S (S b)))) ::
  ("is_signed",LObj (RInt KBool) (at_cell (S b))) ::
  ("dividend",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) (at_cell b)) ::
  rest_env a p n d f.
Definition after_emplace a p n d f b tail :=
  run_statement division_kind None (remainder_env a p n d f b) tail (fun _ => done CNext)
    (fun c => Leave (Leave (Leave (Leave (Leave (Leave (exit_scope n c))))))).
Definition remainder_stack b K := Automatic (S (S b)) :: Automatic (S b) :: Automatic b :: K.
Definition stored_sign s := VInt KBool (NativeCxxInteger.convert KBool (Z.b2z (Z.of_nat (sign_number s) =? 0)%Z)).
Definition sign_heap M b v s := (S b,Cell 0 (stored_sign s)) :: operand_store M b v.

Lemma emplace_rest : forall E a p n d f b v w s y M K tail,
  let c := Begin (operand_box true v) (dividend_tail a p n d f (division_expression_tail tail)) in
  let L := sign_heap M b v s in let F := remainder_stack b K in
  let N := (S (S b),Cell 0 (enc_expression [] 0)) :: L in
  let call := single_call (S (S b)) (payload f) (after_emplace a p n d f b tail) in
  fetch (operand_store M b v) (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  fetch N (at_cell f) = Some (index_box true (V_index y)) ->
  lookup f N = Some (Cell 0 (index_box true (V_index y))) ->
  passage E [] (Running c K (State M b)) (Running call F (State N (S (S (S (S b)))))).
Proof.
  intros * Ty Index Read.
  expose_source. apply pass_begin. cbn [born memory next].
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply pass_inside_load.
  - exact (NativeCxxLogic.fetch_member _ _ F_signedness _ (VEnum E_Signedness (Z.of_nat (sign_number s))) Ty eq_refl).
  - reflexivity.
  - unfold NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);discriminate.
  - expose_source; apply pass_begin; cbn [born memory next]; expose_source; apply pass_begin;
      expose_source; apply pass_order; intro digit.
  all: cbv beta.
  all: assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "remainder" []) "terms") = true) by (vm_compute; reflexivity).
  all: rewrite Mark.
  all: lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list [RLoc (payload f);RVal (V_wide 1)] digit _ A fn k) _)
  end.
  all: try solve [apply resting].
  all: constructor; [intro k|constructor;[intro k;apply resting|constructor]].
  all: expose_source; eapply pass_load;[exact Index|reflexivity|reflexivity|].
  all: expose_source; eapply pass_load;[exact Index|reflexivity|reflexivity|].
  all: expose_source; eapply pass_part;[exact Read|reflexivity|apply resting].
Qed.
Local Abbreviation dividend_heap N d f ix iy :=
  (quotient_store (quotient_store N d (V_index ix)) f (V_index iy)).
Local Abbreviation dividend_stack n d f k K :=
  (Automatic f :: Automatic d :: quotient_stack n k K).
Definition rest_terms b M v s iy :=
  (S (S b),Cell 1 (enc_expression [(iy,1%Z)] 0)) :: sign_heap M b v s.

Lemma write_remainder : forall i entry first plan head sigma own h a p n d f ix iy b M v w s tag x y tail K,
  let c := Begin (operand_box true v) (dividend_tail a p n d f (division_expression_tail tail)) in
  let L := dividend_heap M d f ix iy in let P := sign_heap L b v s in
  let g := S (S b) in let F := remainder_stack b K in
  let cont := after_emplace a p n d f b tail in
  let site := (sigma, Running c K (State L b)) in let here := at_host i sigma own h c K in
  f < b -> fits_index iy ->
  fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y]) ->
  copy_walk (actual i) first head here ->
  through_call i entry (table_reply i plan) head site -> client_at i here site ->
  let '(u,result) := single_result i P g iy in
  exists history saved,
    let target := (sigma,ends (fun _ => cont) F u result) in
    let final := response_point (actual i) sigma own saved (fun _ => cont) F result 0 in
    copy_walk (actual i) first history final /\
    through_call i entry (table_reply i plan) history target /\ client_at i final target /\
    match result with
    | Normal _ => exists full tree, natural_table T_terms full 0 0 tree [iy] /\
        rows tree = [(V_index iy,V_wide 1)] /\ cells tree = [1]
    | Thrown _ => True end.
Proof.
  intros * Old Fit Prim Prefix Before At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  set (N := (g,Cell 0 (enc_expression [] 0)) :: P).
  set (cmd := single_call g (payload f) cont).
  assert (Ty : fetch (operand_store L b v) (NativeCxxValue.member p F_type) = Some (type_value w s)).
  { unfold operand_store. rewrite NativeCxxLogic.fetch_there.
    - exact (proj1 (primitive_parts _ _ _ _ _ _ _ Prim)).
    - exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Prim Below)). }
  assert (Index : fetch N (at_cell f) = Some (index_box true (V_index iy))).
  { unfold N,P,g,sign_heap,operand_store.
    do 3 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Read : lookup f N = Some (Cell 0 (index_box true (V_index iy)))).
  { unfold N,P,g,sign_heap,operand_store.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (client_progress i entry head plan sigma own h c K L b (fun _ => cmd) F
    (State N (S (S g))) (Normal (RVal VUnit)) [] Before At
    (emplace_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ty Index Read))
    as (es & events & saved & Quiet & Free & Walk & Call & Site).
  assert (Earlier : NativeCxxLogic.below g P).
  { unfold g. apply NativeCxxLogic.below_cons; [|lia]. apply NativeCxxLogic.below_cons; [|lia].
    eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  assert (Payload : fetch P (payload f) = Some (V_index iy)).
  { unfold P,g,sign_heap,operand_store.
    do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root payload extend at_cell];lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  pose proof (singleton_member i plan sigma own saved P g F (payload f) iy cont Earlier Payload Fit Site) as Answer.
  unfold single_result in Answer |- *.
  destruct (serve (actual i) (S (S g)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [e|] eqn:Serve.
  all: destruct Answer as (ns & held & path & full & answer & Cost & Step & End & Part & Safe & Same &
      Trace & Done & Fields & Outcome);
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Call) (proj1 Step)) as Run;
    pose proof (keep_course _ _ _ _ _ Run ltac:(intros [Lost|Lost]; discriminate)) as Whole;
    exists ((head ++ es) ++ ns),held; split;
    [rewrite app_assoc_reverse; eapply copy_join; [exact Prefix|]; apply followed_copy;
     exists (events ++ path); split;
       [eapply physical_join; [exact (physical_client _ _ _ Walk)|exact (physical_member _ _ _ _ _ Part)]|];
     unfold requests in *; rewrite !flat_map_app,Quiet,Free; exact Same|];
    split; [exact Whole|]; split; [exact End|].
  - exact I.
  - change (serve (actual i) (S (S g)) 0 [Row (RInt (KU 32)) (RInt (KI 128))] = None) in Serve.
    rewrite Serve in Outcome. exists full. exact (proj2 (proj2 Outcome)).
Qed.

Definition remainder_written i site first own a p n k K ds limits G r St w s x y
    slot gen cq gq xc xg rc rg :=
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  Linear.mem_div (Linear.sdivs St) w s t = false /\
   exists policy es tau saved N d ix tail U R f iy b rs z,
    let stack := remainder_stack b (dividend_stack n d f k K) in let L := dividend_heap N d f ix iy in
    let cmd := after_emplace a p n d f b tail in let e := enc_expression rs z in
    let Y := rest_terms b L e s iy in
    let dest := (tau,Running cmd stack (State Y (S (S (S (S (S b))))))) in
    let final := at_host i tau own saved cmd stack in
    remainder_site (dividend_prefix (division_expression_tail tail)) /\
    copy_walk (actual i) first es final /\
    through_call i site (table_reply i policy) es dest /\ client_at i final dest /\
    a <> d /\ d < f /\ a < f /\ f < b /\ NativeCxxLogic.below b L /\ kept_input a p n w s x y N /\
    (exists tag, fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y])) /\
    ix <> iy /\ fits_index ix /\ fits_index iy /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel U w s [remainder_term w s x y]) (R,iy) /\
    (exists orig, value_state (NativeKernelLinearMembers.value_good ds limits G R x w s)
      orig (S (S f)) a ds limits G r R slot gen cq gq xc xg rc rg L b (Normal (RVal (operand_box true e)))) /\
    exists full tr, natural_table T_terms full 0 0 tr [iy] /\
        rows tr = [(V_index iy,V_wide 1)] /\ cells tr = [1].

Theorem after_dividend : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done A method j,
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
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
  (exists head middle, copy_walk (actual i) first head middle /\
    returned_with i site (middle,head) own k K a r
      (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg)) \/
  remainder_written i site first own a p n k K ds limits G r St w s x y
      slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Prim Ops Account Space Max Cache Ranges Resume Fresh Smaller.
  destruct (guard_dividend i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done A method j
    Ow Well At Builder Prim Ops Account Space Max Cache Ranges Resume Fresh Smaller)
    as [Done|(Missing & plan & head & picks & entry & N & d & ix & rest & U & R & f & iy & ret &
      Y & b & result & Site & Callback & Prefix & Run & Seen & Apart & Earlier & Older & Kept & (tag & Get) &
      Built & Quot & Rem & Post)].
  { left. exists [],first. split; [|exact Done].
    apply followed_copy. exists []. split; [apply physical_client;constructor|reflexivity]. }
  destruct (rest_site _ Site) as (tail & ->).
  pose proof Post as (Before & (cl & Update) & Level & Outcome).
  subst Y.
  set (J := dividend_stack n d f k K).
  set (Base := update a cl N).
  set (L := dividend_heap Base d f ix iy).
  assert (Eq : update a cl (dividend_heap N d f ix iy) = L).
  { unfold L,Base,quotient_store. rewrite !NativeUnrTableTree.update_cons_ne by lia. reflexivity. }
  rewrite Eq in Run,Seen,Post,Level.
  pose proof (repeated_input _ _ _ _ _ _ _ _ _ Kept (ex_intro _ cl eq_refl)) as Input.
  pose proof Input as (Low & (H & Shape) & Away & _ & OK & Fit).
  unfold NativeKernelLinear.level_at,L,quotient_store in Level.
  do 2 rewrite NativeCxxLogic.fetch_there in Level by (cbn [root];lia).
  change (Base = division_heap a H n w s x y) in Shape.
  rewrite Shape in Level.
  destruct result as [out|err].
  2: { left. exists head,(response_point (actual i) picks own entry ret J (Thrown err) 0).
       split; [exact Prefix|].
       refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
        slot gen cq gq xc xg rc rg _ head plan picks entry H b (Thrown err) ret J L b (Thrown err) []
        Ow Well At Builder Prim Away Ops OK Fit (follow_here _ _) Run Seen Low Level _ ltac:(discriminate)).
       unfold L. rewrite Shape. do 2 apply pass_drop. apply resting. }
  destruct Outcome as [(err & -> & Core)|[(err & Bad)|Good]]; [|discriminate|].
  { left. set (bad := RVal (operand_box false err)).
    exists head,(response_point (actual i) picks own entry ret J (Normal bad) 0).
    split; [exact Prefix|].
    refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
      slot gen cq gq xc xg rc rg _ head plan picks entry H (rejection_clock b err)
      (rejected_type (actual i) b err) ret J L b (Normal bad) (rejection_cost b err)
      Ow Well At Builder Prim Away Ops OK Fit (follow_here _ _) Run Seen Low Level _
      (fun V => False_rect _ (rejected_guard _ _ _ V))).
    cbn [snd ends]. unfold bad,operand_box,L. rewrite (Callback false err),Shape.
    exact (dividend_rejected _ _ _ _ _ _ _ _ _ _ _ _ _ Core). }
  destruct Good as (rs & z & full & dc & fresh & S3 & vars & m' & vt' & B & tr & W & mx' & xt' &
    C' & mc' & ct' & Good & _).
  injection Good as ->.
  set (e := enc_expression rs z).
  change (copy_walk (actual i) first head (at_host i picks own entry (ret (RVal (operand_box true e))) J)) in Prefix.
  change (through_call i site (table_reply i plan) head
    (picks,Running (ret (RVal (operand_box true e))) J (State L b))) in Run.
  change (client_at i (at_host i picks own entry (ret (RVal (operand_box true e))) J)
    (picks,Running (ret (RVal (operand_box true e))) J (State L b))) in Seen.
  unfold operand_box in Prefix,Run,Seen. rewrite (Callback true e) in Prefix,Run,Seen.
  assert (Prim' : fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
  { rewrite <- Eq. unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. }
  destruct (NativeKernelLinearDivisionModel.division_variables (signature_of ds) (body_of ds) G
    (depth limits) St w s x y U ix R iy (proj1 Account) Quot Rem) as (_ & Ne & I & Jx).
  pose proof (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Built) as SF.
  pose proof (NativeKernelLinearMembers.state_index_fits _ _ SF I) as FitX.
  pose proof (NativeKernelLinearMembers.state_index_fits _ _ SF Jx) as FitY.
  pose proof (write_remainder i site first plan head picks own entry a p n d f ix iy b Base e w s tag x y tail J
    ltac:(lia) FitY Prim' Prefix Run Seen) as Answer.
  unfold single_result in Answer.
  set (g := S (S b)). set (P := sign_heap L b e s). set (cmd := after_emplace a p n d f b tail).
  set (F := remainder_stack b J).
  destruct (serve (actual i) (S (S (S (S b)))) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
  all: destruct Answer as (hist & held & Walk & Call & End & Terms).
  - left. exists hist,(response_point (actual i) picks own held (fun _ => cmd) F (Thrown err) 0).
    split; [exact Walk|].
    refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
      slot gen cq gq xc xg rc rg _ hist plan picks held H (S (S (S g))) (Thrown err)
      (fun _ => cmd) F ((g,Cell 0 (enc_expression [] 0)) :: P) (S (S (S g))) (Thrown err) []
      Ow Well At Builder Prim Away Ops OK Fit (follow_here _ _) Call End Low Level _ ltac:(discriminate)).
    unfold P,L. rewrite Shape. do 5 apply pass_drop. apply resting.
  - right. split; [exact Missing|].
    exists plan,hist,picks,held,Base,d,ix,tail,U,R,f,iy,b,rs,z.
    split; [exact Site|]. split; [exact Walk|]. split; [exact Call|]. split; [exact End|].
    split; [exact Apart|]. split; [exact Earlier|]. split; [exact Older|]. split; [lia|].
    split; [exact (running_below _ _ _ _ _ _ _ _ Seen)|]. split; [exact Input|].
    split; [now exists tag|]. split; [exact Ne|]. split; [exact FitX|]. split; [exact FitY|].
    split; [exact Quot|]. split; [exact Rem|]. split; [eexists;exact Post|exact Terms].
Qed.

Definition finish_remainder i own a ds limits G slot gen cq gq A method part xc xg rc rg :=
  forall r sigma h k K M n p op w s x y St extra done,
    let c := division_entry a p k in let site := (sigma,Running c K (State M n)) in
    let first := at_host i sigma own h c K in
    client_at i first site -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
    fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) -> accounted St ->
    S (List.length (Linear.svalues St)) <= 2 * List.length (Linear.svars St) + extra ->
    (Z.of_nat extra <= 3 * 2 ^ 63)%Z -> resumes i site n done ->
    waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg r ->
    remainder_written i site first own a p n k K ds limits G r St w s x y
      slot gen cq gq xc xg rc rg ->
    exists head middle, copy_walk (actual i) first head middle /\
      returned_with i site (middle,head) own k K a r
        (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg).

Theorem value_after_dividend : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  finish_remainder i own a ds limits G slot gen cq gq A method part xc xg rc rg ->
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
  intros * Continue Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max.
  refine (value_induction i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    (finish_selected_at i own a ds limits G slot gen cq gq A method part xc xg rc rg Ow Fit _)
    Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max).
  intros fuel IH picks entry ret F N d p op width sign lhs rhs U tr B' j vars Y my yt
    Z mz zt margin caller opening base callback call site node done Here Built Prim Ops Spare
    Ready Space Bound Saved Range Resume Fresh.
  pose proof (IH fuel ltac:(lia)) as Smaller.
  destruct (after_dividend i picks own entry ret F N d a p ds limits G fuel U width sign op lhs rhs
    slot gen cq gq xc xg rc rg tr B' j vars Y my yt Z mz zt margin
    (prefix_return i caller opening base site) done A method part
    Ow Fit Here Built Prim Ops Ready Space Bound Saved Range Resume Fresh Smaller) as [Done|Next].
  - exact Done.
  - exact (Continue fuel picks entry ret F N d p op width sign lhs rhs U margin done
      Here Built Prim Ops Ready Spare Bound Resume Smaller Next).
Qed.
