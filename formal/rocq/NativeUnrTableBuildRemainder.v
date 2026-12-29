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
From CppL Require Import NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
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

Definition check_rest :=
  SIf false SSkip (CExpr (EUn UNot (EId "rest" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "rest" []) "error") []])))) SSkip.
Definition dividend_decl :=
  SDecl TyAuto "dividend" (IEq (ECall (EMethod EThis true C_Builder call_value)
    [EIndex (EMember (EId "primitive" []) "arguments") (EInt 0 SufNone); EId "type" []])).
Definition dividend_prefix tail := SSeq check_rest (SSeq dividend_decl tail).

Lemma dividend_site : forall rest, remainder_site rest -> exists tail, rest = dividend_prefix tail.
Proof.
  intros * Site.
  assert (At : exists tail, remainder_site (dividend_prefix tail)).
  { unfold remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists tail, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix tail)))))).
    eexists. reflexivity. }
  destruct At as [tail At]. unfold remainder_site in Site,At.
  rewrite At in Site. injection Site as <-. now exists tail.
Qed.

Tactic Notation "reject_operand" constr(name) integer(count) :=
  let msg := fresh "text" in let marks := fresh "marks" in
  let Plain := fresh "Plain" in let Outside := fresh "Outside" in
  intros * (? & msg & _ & ->);
  expose_source; apply pass_begin; cbn [born memory next];
  expose_source; eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|];
  remember NativeUnrRun.kernel_marks as marks eqn:Marks;
  assert (Plain : NativeUnrMarks.declared_class marks division_scope name = None)
    by (subst; vm_compute; reflexivity);
  assert (Outside : NativeUnrMarks.table_here marks division_scope (EId name []) = false)
    by (subst; vm_compute; reflexivity);
  expose_source;
  lazymatch goal with |- context [NativeUnrSource.object_class ?m ?sc ?env ?e] =>
    change (NativeUnrSource.object_class m sc env e)
      with (NativeUnrMarks.declared_class m sc name)
  end;
  rewrite Plain; expose_source; rewrite Outside; subst marks;
  expose_source; eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|];
  expose_source; eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|];
  expose_source; eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|];
  destruct msg;
  [expose_source; do count apply pass_leave; apply resting
  |unfold rejection_cost, rejected_type, rejection_clock; cbn [owns_storage orb];
   expose_source; apply pass_acquire; cbn [tick next memory];
   lazymatch goal with |- context [serve ?env _ _ _] => destruct (serve env _ _ _) end;
   [do count apply pass_drop; apply resting
   |expose_source; do count apply pass_leave; apply resting]].

Lemma rest_rejected : forall E a p n d cl tail f M K err,
  core_error err ->
  passage E (rejection_cost f err)
    (Running (remainder_callback a p n d (dividend_prefix tail) (quotient_result false err))
      (Automatic d :: K) (State ((d,cl) :: M) f))
    (ends (finish_quotient n) K (State M (rejection_clock f err)) (rejected_type E f err)).
Proof. reject_operand "rest" 2. Qed.

Definition rest_env a p n d f :=
  ("rest",LObj (RExp (RInt (KU 32)) (RClass C_CoreError)) (at_cell f)) :: quotient_env a p n d.
Definition dividend_tail a p n d f tail q :=
  run_statement division_kind None
    (("dividend",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) q) :: rest_env a p n d f)
    tail (fun _ => done CNext) (fun u => Leave (Leave (Leave (Leave (exit_scope n u))))).
Definition dividend_callback a p n d f tail (k : rv -> command) :=
  forall ok v, let result := VExp (RClass C_Expression) (RClass C_CoreError) ok v in
    k (RVal result) = Begin result (dividend_tail a p n d f tail).

Lemma read_dividend : forall E a p n d tail f M K v x y cl fields,
  let F := Automatic f :: K in let L := quotient_store M f v in
  let args := NativeCxxValue.member p F_arguments in
  fetch L args = Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]) ->
  lookup (root p) L = Some cl -> current p cl = true ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists k, dividend_callback a p n d f tail k /\
    passage E [] (Running (remainder_callback a p n d (dividend_prefix tail) (quotient_result true v))
      K (State M f))
      (Running (builder_value a (first_operand p cl) (NativeCxxValue.member p F_type) k)
        F (State L (S (S f)))).
Proof.
  intros * Args AtCell Current Builder.
  assert (Field : NativeCxxValue.path args <> []).
  { unfold args, NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);discriminate. }
  eexists. split.
  2: {
    expose_source. apply pass_begin. cbn [born memory next].
    expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. apply pass_order; intro digit.
    cbv beta.
    lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
      let head := eval hnf in us in
      let list := lazymatch head with ?x :: ?t1 =>
        let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
      change us with list;
      refine (passage_join E [] _ _ [] _
        (arguments_in_order E F state list [RLoc (first_operand p cl);RLoc (NativeCxxValue.member p F_type)] digit _ A fn k) _)
    end.
    - constructor.
      + intro k. remember NativeUnrRun.kernel_marks as marks eqn:Marks.
        assert (Vector : NativeUnrMarks.table_here marks division_scope
          (EMember (EId "primitive" []) "arguments") = false) by (subst; vm_compute; reflexivity).
        expose_source. rewrite Vector.
        eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
        eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
        eapply pass_part; [exact AtCell|exact Current|apply resting].
      + constructor; [intro k; apply resting|constructor].
    - expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting].
  }
  intros ok ans. reflexivity.
Qed.

(* Run the second variable through the same invocation theorem. Restore
   the quotient slot on both exits before resuming the division. *)
Theorem guard_variables : forall i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done (A : NativeCxxValue.state) (method j : nat),
  let c := division_entry a p k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := quotient_stack n k K in
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  accounted St -> cache_room extra St ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  resumes i site n done ->
  first_recursive i site (first,[]) own prior k K a p n (S r) w s x y cq gq tree 0 D m slot gen vt
    (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
  returned_with i site (first,[]) own k K a r
    (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg) \/
  (Linear.mem_div (Linear.sdivs St) w s t = false /\
   exists policy es tau saved N d ix tail U R f iy,
    let call := remainder_callback a p n d (dividend_prefix tail) (quotient_result true (V_index iy)) in
    let stack := Automatic d :: F in let H := quotient_store N d (V_index ix) in
    let node := at_host i tau own saved call stack in
    remainder_site (dividend_prefix tail) /\ followed first es node /\
    through_call i site (table_reply i policy) es (tau,Running call stack (State H f)) /\
    client_at i node (tau,Running call stack (State H f)) /\
    a <> d /\ d < f /\ kept_input a p n w s x y N /\
    (exists tag, fetch H p = Some (NativeKernelLinear.enc_prim tag w s [x;y])) /\
    NativeKernelLinear.builder_at H a ds limits G r R /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) /\
    NativeKernelLinear.eventually (fun fuel =>
      Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel U w s [remainder_term w s x y]) (R,iy) /\
    accounted R /\ cache_room extra R /\ builder_links a H slot gen cq gq xc xg rc rg).
Proof.
  intros i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done A method j
    c site first F t V Ow Well At Builder Prim Ops Account Space Cache Ranges Resume Fresh.
  destruct (guard_to_rest i sigma own h k K M n a p ds limits G r St w s op x y
    slot gen cq gq xc xg rc rg tree D m vt X mx xt C mc ct extra prior done
    Ow Well At Builder Prim Ops Account Space Cache Ranges Resume Fresh)
    as [Done|(Missing & plan & head & picks & entry & L & d & ix & rest & U & Site & Before &
      Kept & Model & Quot & Ready & Room & Recorded & Links & Trace)].
  { now left. }
  destruct (dividend_site rest Site) as (tail & ->).
  set (v := V_index ix). set (H := quotient_store L d v). set (J := Automatic d :: F).
  set (cost := remainder_order d). set (b := Factory.return_slot (S cost)).
  set (ret := remainder_callback a p n d (dividend_prefix tail)).
  set (cmd := Invoke 443 (remainder_arguments a p w s x y) ret).
  unfold rest_trace in Trace. cbv zeta in Trace.
  destruct (serve (actual i) (remainder_order d) 0 (vector_copy x y)) as [err|].
  2: destruct (serve (actual i) (Factory.return_slot (S (remainder_order d))) 0 (copy_needs (remainder_vector w s x y))) as [err|].
  1,2: left; destruct Trace as (hist & held & (Path & _ ) & Stop);
    destruct (join_prefix _ _ _ _ _ _ Before Path) as (more & -> & Walk);
    eapply return_thrown; [exists (head ++ more);exact (conj eq_refl Walk)|exact Stop].
  destruct Trace as (hist & held & (Path & Run & Seen & _) & Built & (tag & Get) & _).
  destruct (join_prefix _ _ _ _ _ _ Before Path) as (more & -> & Walk).
  destruct Links as (D' & m' & vt' & B & tr & Y & my & yt & C' & mc' & ct' & Vars & Table & Below & Read & Saved & Range).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Built) as (fields & Obj).
  assert (Apart : a <> d).
  { intro Wrong. subst a. unfold quotient_store,at_cell in Obj.
    rewrite (NativeCxxLogic.fetch_here _ _ _ [] _) in Obj. discriminate. }
  assert (Keep : NativeUnrTableBuildCacheRestore.retained a L H).
  { unfold H,quotient_store. apply retain_fields.
    all: rewrite NativeCxxLogic.fetch_there by exact Apart;reflexivity. }
  destruct Keep as (CX & CR & CV & _ & CD).
  destruct (active_tables i site plan (head ++ more) picks own held cmd J H (S b)
    a D' m' slot gen vt' cq gq tr A B method j ds limits G r U Run Seen Built Ready
    (CV _ _ _ _ _ Vars) Table Below (eq_trans CD Read)) as (_ & _ & dt & g & _ & _ & Link & Count & Live).
  pose proof Kept as (Low & _ & Away & _ & OK & Fit).
  destruct (vector_invoked i picks own held ret J H b a p ds limits G r U w s Syntax.ORem x y
    D' m' slot gen vt' cq gq tr dt g A B method j Y my xc xg yt C' mc' rc rg ct'
    Ow Well Seen Built (proj1 (primitive_parts _ _ _ _ _ _ _ Get)) Away OK Fit (or_intror eq_refl)
    Recorded Link Count Live (CX _ _ _ _ _ Saved) (CR _ _ _ _ _ Range))
    as (chosen & steps & tau & saved & [N f] & result & Later & Local & Here & (cl & Update) & Time & Good & End).
  cbn [memory] in Update. subst N.
  unfold H,quotient_store in Local,Here,Good,End.
  rewrite NativeUnrTableTree.update_cons_ne in Local,Here,Good,End by exact Apart.
  pose proof (repeated_input _ _ _ _ _ _ _ _ _ Kept (ex_intro _ cl eq_refl)) as Input.
  set (policy := combine_turns (picks,Running cmd J (State H (S b))) plan chosen).
  pose proof (join_same _ _ _ _ _ _ _ _ Run Local
    ltac:(destruct result;intros [Lost|Lost];discriminate)) as Full.
  set (history := (head ++ more) ++ steps).
  assert (Trail : followed first history (response_point (actual i) tau own saved ret J result 0)).
  { destruct Later as (events & Acts & Price). exact (follow_part _ _ _ _ _ _ Walk Acts Price). }
  pose proof Input as (_ & (Base & Shape) & _).
  destruct result as [out|e].
  - destruct Good as [(v' & R & -> & Active & iy & -> & Event)|(err & -> & Core & Level)].
    + right. split; [exact Missing|].
      exists policy,history,tau,saved,(update a cl L),d,ix,tail,U,R,f,iy.
      split; [exact Site|]. split; [exact Trail|]. split; [exact Full|]. split; [exact Here|].
      split; [exact Apart|]. split.
      { cbn [next] in Time. unfold b,Factory.return_slot,Factory.param_slot,cost,remainder_order in Time. lia. }
      split; [exact Input|]. split.
      { exists tag. change (fetch H p = Some (NativeKernelLinear.enc_prim tag w s [x;y])) in Get.
        change (fetch (quotient_store (update a cl L) d v) p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
        unfold H,quotient_store in Get. unfold quotient_store. rewrite <- NativeUnrTableTree.update_cons_ne by exact Apart.
        unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. }
      split; [exact Active|].
      split; [exact Quot|]. split; [exact Event|].
      destruct Event as [l Result].
      pose proof (Result l (le_n l)) as Step.
      split; [exact (accounted_variable _ _ _ _ _ _ _ _ _ _ _ Step Ready)|].
      pose proof (proj2 (proj1 (proj2 (translation_accounts _ _ _ _ l)) _ _ _ _ _ _ Step (proj1 Ready))) as Growth.
      split; [rewrite <- (Nat.add_0_r extra); exact (cache_after _ _ _ _ Room Growth)|].
      pose proof (NativeKernelLinearSteps.variable_fits _ _ _ _ _ _ _ _ _ _
        (proj1 Ready) (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Active)
        (ex_intro _ l Result)) as Fits.
      apply (End iy). unfold as_index. now rewrite (NativeKernelLinearMembers.convert_index _ Fits).
    + left. cbn [memory] in Level.
      unfold NativeKernelLinear.level_at in Level. rewrite NativeCxxLogic.fetch_there in Level by exact Apart.
      rewrite Shape in Level,Full,Here.
      refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
        slot gen cq gq xc xg rc rg (first,[]) history policy tau saved Base (rejection_clock f err)
        (rejected_type (actual i) f err) ret J _ f (Normal (quotient_result false err)) (rejection_cost f err)
        Ow Well At Builder Prim Away Ops OK Fit (ex_intro _ history (conj eq_refl Trail)) Full Here Low Level
        (rest_rejected _ _ _ _ _ _ _ _ _ _ _ Core) _).
      intro Eq. exact (False_rect _ (rejected_guard _ _ _ Eq)).
  - left. destruct Good as (_ & _ & Level). cbn [memory] in Level.
    unfold NativeKernelLinear.level_at in Level. rewrite NativeCxxLogic.fetch_there in Level by exact Apart.
    rewrite Shape in Level,Full,Here.
    refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
      slot gen cq gq xc xg rc rg (first,[]) history policy tau saved Base f
      (Thrown e) ret J _ f (Thrown e) [] Ow Well At Builder Prim Away Ops OK Fit
      (ex_intro _ history (conj eq_refl Trail)) Full Here Low Level _ ltac:(discriminate)).
    apply pass_drop. apply resting.
Qed.
