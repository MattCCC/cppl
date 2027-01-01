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
From CppL Require NativeKernelLogic Semantics NativeUnrTableClientCalls NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildWrapTools.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.


Definition wide_divisor :=
  SDecl (TyConst (TyName "Wide" [])) "divisor"
    (IEq (ECall (EFunction 309) [EUn UDeref (EId "literal" [])])).
Definition small_divisor :=
  SIf false SSkip (CExpr (EBin BLogAnd
    (EBin BGe (EId "divisor" []) (EUn UNeg (EInt 1 SufNone)))
    (EBin BLe (EId "divisor" []) (EInt 1 SufNone))))
    (SBlock (SReturnList [])) SSkip.
Definition known_code tail := SSeq wide_divisor (SSeq small_divisor tail).
Definition division_code known rest :=
  remainder_site (dividend_prefix (division_expression_tail (literal_prefix known rest))).

Lemma known_site : forall known rest,
  division_code known rest -> exists tail, known = known_code tail.
Proof.
  intros * Site.
  assert (At : exists tail other, division_code (known_code tail) other).
  { unfold division_code,remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists tail other, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail (literal_prefix (known_code tail) other)))))))).
    do 2 eexists. reflexivity. }
  destruct At as (tail & other & At). unfold division_code,remainder_site in Site,At.
  rewrite At in Site. injection Site as <- _. now exists tail.
Qed.

Definition divisor_env a p n d f b l j :=
  ("divisor",LObj (RInt (KI 128)) j) :: literal_env a p n d f b l.
Definition known_exit a p n d f b l rest :=
  fun c => (match c with | CNext => run_statement division_kind None (literal_env a p n d f b l)
    (SSeq divisor_decl rest) (fun _ => done CNext) | _ => done c end) (literal_exit n).
Definition known_cont a p n d f b l rest :=
  fun c => (match c with | CNext => done CNext | _ => done c end) (known_exit a p n d f b l rest).
Definition divisor_body a p n d f b l rest tail j :=
  run_statement division_kind None (divisor_env a p n d f b l j) tail
    (fun _ => done CNext) (fun c => Leave (known_cont a p n d f b l rest c)).
Definition divisor_return a p n d f b l rest tail (k : rv -> command) :=
  forall z, fits_wide z ->
    k (RVal (V_wide z)) = Begin (V_wide z) (divisor_body a p n d f b l rest (SSeq small_divisor tail)).

Lemma enter_literal : forall E a p n d f b l M K addr c tail rest,
  let N := literal_store M l (Some addr) in
  exists k, divisor_return a p n d f b l rest tail k /\
    passage E [] (Running (known_start a p n d f b l (known_code tail) rest) K (State N c))
      (Running (Invoke 309 [RLoc addr] k) K (State N c)).
Proof.
  intros. eexists. split.
  2: { expose_source.
    do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    apply resting. }
  intros z Fit. lazymatch goal with |- ?cmd = _ => let hd := eval hnf in cmd in change cmd with hd end.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Fit)).
  reflexivity.
Qed.

Local Abbreviation choices i := (table_reply i (turn (actual i))).
Lemma literal_report : forall E addr w s z N c,
  NativeCxxLogic.below c N -> fetch N addr = Some (encoded_literal w s z) ->
  Syntax.int_ty_ok w s = true -> fits_wide z ->
  exists u result, c <= u /\ scalar_reply false w s z result /\
    reports E (Invoke 309 [RLoc addr]) (State N c) (NativeUnrTableStack.charged E result) (State N u) result.
Proof.
  intros * Below Get OK Wide.
  pose proof (NativeKernelLinearLevels.literal_integer_refines_holds (NativeUnrRun.choosing_as E)
     (RLoc addr) w s z N c Below Get OK Wide) as Run.
  destruct Run as ([[L u] out|[L u] err| |] & (fuel & Stop) & Post); try contradiction.
  all: destruct Post as (Eq & Later & Good); change (L = N) in Eq; subst L.
  1: exists u,(Normal out). 2: exists u,(Thrown err).
  all: split; [exact Later|]. all: split; [exact Good|].
  all: eapply evaluated_report; exact (Stop fuel (le_n fuel)).
Qed.

Lemma literal_invocation : forall i origin first plan head sigma own h k K a p n d f b l M addr c tail rest
    ds limits G r T w s z,
  let N := literal_store M l (Some addr) in
  let cmd := known_start a p n d f b l (known_code tail) rest in
  let site := (sigma,Running cmd K (State N c)) in let node := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> copy_walk (actual i) first head node ->
  through_call i origin (table_reply i plan) head site -> client_at i node site ->
  NativeKernelLinear.builder_at N a ds limits G r T -> fetch N addr = Some (encoded_literal w s z) ->
  Syntax.int_ty_ok w s = true -> fits_wide z ->
  passage (actual i) [] (Running cmd K (State N c)) (Running (Invoke 309 [RLoc addr] k) K (State N c)) ->
  exists policy history tau held tick result,
    let target := (tau, ends k K (State N tick) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    c <= tick /\ scalar_reply false w s z result /\ copy_walk (actual i) first history final /\
    through_call i origin (table_reply i policy) history target /\ client_at i final target.
Proof.
  intros * Ow Fit Prefix Before At Builder Get OK Wide Start.
  set (E := replying (environment i) (choices i)).
  pose proof (literal_report E addr w s z N c (running_below _ _ _ _ _ _ _ _ At) Get OK Wide) as Call.
  destruct Call as (u & result & Time & Good & Report).
  destruct (reads_client i (turn (actual i)) sigma own _ _ _ _ _ _ Start h At)
    as (pre & out & entry & Walk & No & Free & Trace & Link).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Same.
  destruct (NativeUnrTableClientCalls.project_client i (choices i) sigma own entry 309 [RLoc addr] k K
     N c _ a _ _ N u result Link Obj Same Time ltac:(vm_compute;reflexivity) Report)
    as (es & tau & cl & Paid & Run & Back & Path).
  exists (combine_turns site plan (turn (actual i))),(head ++ (pre ++ es)),tau,(replaced a cl u entry),u,result.
  split; [exact Time|]. split; [exact Good|]. split.
  - eapply copy_join; [exact Prefix|]. apply followed_copy. exists (out ++ es).
    split; [exact (physical_join _ _ _ _ _ Walk (physical_client _ _ _ (Path Ow Fit eq_refl)))|].
    unfold requests in *. now rewrite !flat_map_app,No,Free.
  - split; [|exact Back]. eapply join_same; [exact Before| |destruct result;intros [Lost|Lost];discriminate].
    apply keep_course; [eapply course_app; [exact (proj1 Trace)|exact (proj1 Run)]|].
    destruct result;intros [Lost|Lost];discriminate.
Qed.

Definition divisor_store N (c : nat) z := (c,Cell 0 (V_wide z)) :: N.
Definition checked_wide a p n d f b l c rest tail := divisor_body a p n d f b l rest tail (at_cell c).
Definition small_value z := ((-1 <=? z) && (z <=? 1))%Z.

Lemma check_literal : forall E a p n d f b l c rest tail K N ix iy v s addr z,
  let L := dividend_heap N d f ix iy in
  let M := literal_store (rest_terms b L v s iy) l (Some addr) in
  let J := Automatic l :: remainder_stack b (Automatic f :: Automatic d :: K) in
  let target := checked_wide a p n d f b l c rest tail in
  let before := Begin (V_wide z) (divisor_body a p n d f b l rest (SSeq small_divisor tail)) in
  fits_wide z ->
  passage E [] (Running before J (State M c))
    (if small_value z then ends (finish_quotient n) K (State N (S (S c))) (Normal (accepted VUnit))
     else Running target (Automatic c :: J) (State (divisor_store M c z) (S (S c)))).
Proof.
  intros * Wide.
  expose_source. apply pass_begin. cbn [born memory next].
  expose_source. eapply two_inputs with (v:=RLoc (at_cell c)) (w:=RVal (VInt (KI 32) (-1))).
  { intros h F. apply resting. }
  { intros h F. expose_source. apply NativeUnrTableIndexGuard.pass_remember. expose_source.
    change (NativeCxxInteger.negate (KI 32) 1) with (Some (KI 32,(-1)%Z)).
    expose_source. apply NativeUnrTableIndexGuard.pass_unchanged;[reflexivity|apply resting]. }
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  pose proof (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)) as Id.
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite Id,(NativeCxxInteger.convert_in_kind (KI 128) (-1) eq_refl).
  unfold small_value.
  destruct (Z.leb_spec (-1) z).
  2: { expose_source. apply resting. }
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite Id,(NativeCxxInteger.convert_in_kind (KI 128) 1 eq_refl).
  destruct (Z.leb_spec z 1).
  - expose_source. do 7 apply pass_leave. apply resting.
  - expose_source. apply resting.
Qed.

Definition divisor_checked :=
  SIf false SSkip (CExpr (EUn UNot (EId "divisor" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "divisor" []) "error") []])))) SSkip.
Lemma divisor_checked_site : forall known rest,
  division_code known rest -> exists tail, rest = SSeq divisor_checked tail.
Proof.
  intros * Site.
  assert (At : exists other tail, division_code other (SSeq divisor_checked tail)).
  { unfold division_code,remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists other tail, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail (literal_prefix other (SSeq divisor_checked tail))))))))).
    do 2 eexists. reflexivity. }
  destruct At as (other & tail & At). unfold division_code,remainder_site in Site,At.
  rewrite At in Site. injection Site as _ <-. now exists tail.
Qed.

Lemma divisor_rejected : forall E a p n d f b l M K ix iy ptr v s tail q err,
  let N := literal_store (rest_terms b (dividend_heap M d f ix iy) v s iy) l ptr in
  let F := Automatic l :: remainder_stack b (Automatic f :: Automatic d :: K) in
  core_error err ->
  passage E (rejection_cost q err)
    (Running (Begin (operand_box false err) (divisor_tail a p n d f b l (SSeq divisor_checked tail)))
      F (State N q))
    (ends (finish_quotient n) K (State M (rejection_clock q err)) (rejected_type E q err)).
Proof. reject_operand "divisor" 7. Qed.

From CppL Require NativeUnrTableSubtractResult.
Definition received_terms rs z :=
  rows_fit rs /\ fits_wide z /\
  exists full dc fresh, natural_table T_terms full dc 0 fresh (map fst rs) /\ rows fresh = enc_terms rs.

Lemma received_expression : forall post M n a ds limits G r prior slot gen cq gq xc xg rc rg N c rs z,
  value_state post M n a ds limits G r prior slot gen cq gq xc xg rc rg N c
    (Normal (RVal (operand_box true (enc_expression rs z)))) ->
  received_terms rs z /\ exists T, NativeKernelLinear.builder_at N a ds limits G r T /\
    accounted T /\ value_growth 1 prior T /\ builder_links a N slot gen cq gq xc xg rc rg.
Proof.
  intros * (_ & _ & _ & [(err & Bad & _)|[(err & Bad)|Good]]); try discriminate.
  destruct Good as (vs & u & full & dc & fresh & T & D & m & vt & B & tree & X & mx & xt & C & mc & ct &
     Eq & Natural & Rows & Fit & Wide & _ & Model & Ready & Growth & Links).
  injection Eq as Same ->. apply NativeUnrTableSubtractResult.terms_inj in Same. subst vs.
  split.
  - split; [exact Fit|]. split; [exact Wide|]. exists full,dc,fresh. now split.
  - exists T. split; [exact Model|]. split; [exact Ready|]. split; [exact Growth|].
    exists D,m,vt,B,tree,X,mx,xt,C,mc,ct. exact Links.
Qed.
