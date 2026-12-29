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

(* Nested calls can copy disjoint expressions. Keep the actual order and
   the boundaries of each copy, including a refused request. *)
Definition copy_walk E p es q :=
  exists events, physical_path p events q /\
    (exists xs ys, es = List.concat xs /\ events = List.concat ys /\ Forall2 (copy_cost E) xs ys) /\
    forall e, caused E es e -> caused E events e.

Lemma copied : forall E p es events q,
  physical_path p events q -> copy_cost E es events ->
  (forall e, caused E es e -> caused E events e) ->
  copy_walk E p es q.
Proof.
  intros * Walk Cost Cause. exists events. split; [exact Walk|]. split; [|exact Cause].
  exists [es],[events]. cbn [List.concat]. rewrite !app_nil_r.
  split; [reflexivity|]. split; [reflexivity|]. constructor; [exact Cost|constructor].
Qed.

Lemma followed_copy : forall E p es q, followed p es q -> copy_walk E p es q.
Proof.
  intros * (events & Walk & Same).
  refine (copied _ _ _ _ _ Walk _ (causes_transfer _ _ Same E)).
  exists (requests es),[]. cbn [flat_map]. now rewrite !app_nil_r.
Qed.

Lemma copy_join : forall E p es q fs r,
  copy_walk E p es q -> copy_walk E q fs r -> copy_walk E p (es ++ fs) r.
Proof.
  intros * (left & Walk & (xs & ys & A & B & Before) & C) (right & Run & (us & vs & D & F & After) & G).
  exists (left ++ right). split; [eapply physical_join; eassumption|]. split.
  - exists (xs ++ us),(ys ++ vs). rewrite !concat_app,A,B,D,F.
    split; [reflexivity|]. split; [reflexivity|]. now apply Forall2_app.
  - intros e (c & j & ds & Used & Serve).
    apply in_app_or in Used. destruct Used as [Earlier|Later].
    + destruct (C e (ex_intro _ c (ex_intro _ j (ex_intro _ ds (conj Earlier Serve)))))
        as (l & a & ns & Present & Error).
      exists l,a,ns. split; [apply in_or_app;now left|exact Error].
    + destruct (G e (ex_intro _ c (ex_intro _ j (ex_intro _ ds (conj Later Serve)))))
        as (l & a & ns & Present & Error).
      exists l,a,ns. split; [apply in_or_app;now right|exact Error].
Qed.

Definition complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg :=
  exists plan history tau held R c result,
    let target := (tau, ends k K (State R c) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    copy_walk (actual i) first history final /\
    through_call i origin (table_reply i plan) history target /\ client_at i final target /\
    charged (actual i) result (requests history) /\
    value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
      M n a ds limits G r St slot gen cq gq xc xg rc rg R c result.

Lemma copied_value : forall i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg,
  value_result_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
    i own origin first k K M n a ds limits G r St slot gen cq gq xc xg rc rg ->
  complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * (base & tau & R & c & result & (es & events & last & Walk & Copy & Cause & Bill & _ & Run & Back) & Post).
  exists base,es,tau,last,R,c,result.
  exact (conj (copied _ _ _ _ _ Walk Copy Cause) (conj Run (conj Back (conj Bill Post)))).
Qed.

Lemma resume_value : forall i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg
    base prefix node point,
  copy_walk (actual i) first prefix point ->
  through_call i origin (table_reply i base) prefix node ->
  complete_value i own node point k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg ->
  complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Prior Before (plan & history & tau & held & R & c & result & Walk & Run & Here & Paid & Post).
  exists (combine_turns node base plan),(prefix ++ history),tau,held,R,c,result.
  split; [exact (copy_join _ _ _ _ _ _ Prior Walk)|].
  split; [eapply join_same; [exact Before|exact Run|destruct result;intros [Lost|Lost];discriminate]|].
  exact (conj Here (conj (paid_tail _ _ _ _ _ Paid) Post)).
Qed.

(* A failed factor has already charged its exception in the prefix.
   Dropping the expression and releasing the level ask for nothing. *)
Lemma failed_resume : forall i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg
    f N v Q term ty d poly tag ys route plan es tau held c answer,
  let env := prepared_env a term ty n f (key_cell v f) in
  let ret := factor_exit env (prepared_exit n) d w route in
  let F := expression_stack d (local_stack n f v k K) in
  let L := expression_cells Q d w s poly tag ys 0 in
  let site := (tau,step_finish ret F (State L c) (cache_answer answer)) in
  let point := step_client i tau own held ret F (cache_answer answer) in
  a < n -> S (S n) <= f -> n <= c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a (local_heap a N n f w s v) Q ->
  NativeKernelLinear.level_at Q a r ->
  (early_value answer \/ exists e, answer = Thrown e) ->
  copy_walk (actual i) first es point -> through_call i origin (table_reply i plan) es site ->
  client_at i point site -> charged (actual i) (cache_answer answer) (requests es) ->
  complete_value i own origin first k K M n a ds limits G (S r) St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Later Time Start Took Changed Level Bad Path Run Here Paid.
  destruct (caller_cell _ _ _ _ _ _ _ _ Low Later Changed) as (P' & Heap & Moved).
  rewrite Heap in Level.
  pose proof (returned_level _ _ _ _ _ _ _ _ Low Later Level) as Lvl.
  destruct (level_raise _ _ _ Lvl) as (R & Restore).
  set (leave := fun y => ret (CReturn y)).
  assert (To : site = (tau,ends leave F (State L c) answer)) by (destruct answer;reflexivity).
  assert (At : point = response_point (actual i) tau own held leave F answer 0) by (destruct answer;reflexivity).
  assert (Drop : passage (actual i) [] (ends leave F (State L c) answer) (ends k K (State R c) answer)).
  { pose proof (release_prepared (actual i) a P' n R r f c w s v k K answer Low Lvl Restore) as Exit.
    unfold L. rewrite Heap. destruct answer.
    - destruct route; apply pass_leave; apply pass_leave; exact Exit.
    - apply pass_drop. apply pass_drop. exact Exit. }
  rewrite To in Run,Here. rewrite At in Path,Here.
  destruct (response_progress i origin es plan tau own held leave F L c answer k K (State R c) answer []
    Run Here Drop) as (ns & events & last & Free & Empty & Walk & Through & End).
  exists plan,(es ++ ns),tau,last,R,c,answer.
  split.
  { refine (copy_join _ _ _ _ _ _ Path (followed_copy _ _ _ _ _)).
    exists events. exact (conj (physical_client _ _ _ Walk) (eq_trans Empty (eq_sym Free))). }
  split; [exact Through|]. split; [exact End|].
  split.
  { unfold requests in *. rewrite flat_map_app,Free,app_nil_r.
    intros e ->. exact (Paid e eq_refl). }
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Start))) as Fuel.
  rewrite (fuel_restored r) in Restore by (unfold fuel_bound in Fuel;lia).
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Restore) as [[saved Put] Full].
  split; [exact Time|]. split.
  { rewrite Put. apply NativeKernelLinearMembers.moved_step.
    destruct Moved as [old ->]. apply NativeKernelLinearMembers.moved_step.
    exact (proj1 (NativeKernelLinearMembers.level_assigned M a r N Took)). }
  split; [exact Full|]. destruct Bad; [now left|now right;left].
Qed.

(* After a successful factor, the single-variable branch stores its
   result directly. The general branch runs all remaining monomials up to
   the next genuinely recursive invocation, if any. *)
Theorem finish_resumed : forall i own origin first k K M n a ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg f N v term ty d poly extra
    plan prefix site point head events middle H j route fs cf ts rs U tc,
  let key := key_cell v f in let L := local_heap a N n f w s v in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let F := local_stack n f v k K in let stack := expression_stack d F in
  owed i -> fit (environment i) -> a < n -> S (S n) <= f -> n <= count origin ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  NativeKernelLinearMembers.moved a L H ->
  fetch L (at_cell key) = Some (enc_typed w s v) -> fetch L (at_cell f) = Some (norm_value v) ->
  fetch H ty = Some (type_value w s) -> root ty <> a ->
  accounted St -> Syntax.int_ty_ok w s = true ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelTrees.term_fits v ->
  v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x ->
  Linear.find_value (Linear.svalues St) w s v = None ->
  poly = Normalize.read w s v -> fst poly <> [] -> NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) j = Some (fs,cf) -> factor_position d poly St j rs route U ->
  followed first prefix point -> through_call i origin (table_reply i plan) prefix site ->
  physical_path point events middle -> copy_cost (actual i) head events ->
  (forall e, caused (actual i) head e -> caused (actual i) events e) ->
  resumed i site (middle,head) own stack H n a term ty f key d ret w s poly j route fs cf ts rs
    ds limits G r U St slot gen cq gq xc xg rc rg tc ->
  complete_value i own origin first k K M n a ds limits G (S r) St x w s slot gen cq gq xc xg rc rg \/
  (exists policy history node dest,
     copy_walk (actual i) first history dest /\ through_call i origin (table_reply i policy) history node /\
     Linear.single (fst poly) (snd poly) = None /\
     recursive_factor i node dest own stack n a term ty f key d ret w s poly
        ds limits G r St slot gen cq gq A method part xc xg rc rg L
        (fun pos _ turn _ => S j <= pos /\ exists rest,
           List.length (fst poly) = S pos + rest /\ turn = Some (term_locations d (S pos) rest))).
Proof.
  intros i own origin first k K M n a ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg f N v term ty d poly extra
    plan prefix site point head events middle H j route fs cf ts rs U tc key L env ret F stack
    Ow Fit Early Later Time Start Took Current Prev Key Saved Ty Away Account OK Room Max VFit Norm
    Missing Read Nonempty Poly Pos Position Before Previous Path Copy Cause
    (Q & Step & Bound & Level & base & tau & tag & ys & status & (clock & es & held &
      (suffix & Split & Walk) & Through & At & Paid) & Failure & Done).
  pose proof (copy_join _ _ _ _ _ _ (followed_copy (actual i) _ _ _ Before)
    (copied _ _ _ _ _ Path Copy Cause)) as StartPath.
  pose proof (copy_join _ _ _ _ _ _ StartPath (followed_copy _ _ _ _ Walk)) as Whole.
  change (es = head ++ suffix) in Split. rewrite <- app_assoc, <- Split in Whole.
  pose proof (join_same _ _ _ _ _ _ _ _ Previous Through
    ltac:(destruct status;intros [Lost|Lost];discriminate)) as Course.
  assert (Time' : n <= clock).
  { refine (Nat.le_trans _ _ _ Time _).
    destruct status; exact (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Course)
      ltac:(intros [Lost|Lost];discriminate)))). }
  assert (Moved : NativeKernelLinearMembers.moved a L Q).
  { destruct Step as [cell ->]. now apply NativeKernelLinearMembers.moved_step. }
  destruct (NativeKernelLinearMembers.builder_cell ds limits G L a r St Current) as [old Look].
  assert (Last : f < key) by (unfold key,key_cell,after;destruct (owns_storage _);lia).
  assert (Preserve : forall R, NativeKernelLinearMembers.moved a L R ->
      fetch R (at_cell key) = Some (enc_typed w s v) /\ fetch R (at_cell f) = Some (norm_value v)).
  { intros R [cl ->]. pose proof (NativeKernelLinearMembers.away_update a cl old L Look) as Keep.
    split; [exact (Keep (at_cell key) _ ltac:(change (key <> a);lia) Key)|
      exact (Keep (at_cell f) _ ltac:(change (f <> a);lia) Saved)]. }
  assert (Case : status = Normal CNext \/ status <> Normal CNext)
    by (destruct status as [u|e]; [destruct u|];first [now left|right;discriminate]).
  destruct Case as [->|Fail].
  2: { left. destruct (Failure Fail) as (answer & -> & Why).
       destruct answer; exact (failed_resume i own origin first k K M n a ds limits G r St x w s
         slot gen cq gq xc xg rc rg f N v Q term ty d poly tag ys route _ _ tau held clock _
         Early Later Time' Start Took Moved Level Why Whole Course At (paid_tail _ _ _ _ _ Paid)). }
  destruct (Done eq_refl) as (ix & V & full & t & Built & Good & Growth & Small & Event & Rows &
    Natural & Held & Progress & D & m & vt & B & tree & X & mx & xt & C & mc & ct &
    Var & Table & Low & Div & Cache & Range).
  set (Y := expression_cells Q d w s poly tag ys 0).
  set (cmd := after_operand env ret d w route).
  set (node := (tau,Running (cmd CNext) stack (State Y clock))).
  set (dest := at_host i tau own held (cmd CNext) stack).
  assert (Fresh : through_call i node (table_reply i (turn (actual i))) [] node)
    by (apply keep_course;[constructor|intros [Lost|Lost];discriminate]).
  assert (Zero : bound_path i (turn (actual i)) tau own cmd stack node dest Y (Normal CNext)).
  { exists clock,[],[],held. split; [apply physical_client;constructor|].
    split; [reflexivity|]. split; [exact Fresh|]. split; [exact At|discriminate]. }
  destruct (Preserve _ Moved) as [Key' Saved'].
  unfold factor_position in Position.
  destruct (Linear.single (fst poly) (snd poly)) as [parts|] eqn:One.
  - left. eapply resume_value; [exact Whole|exact Course|]. apply copied_value.
    destruct Position as (-> & -> & -> & ->).
    change (ys = [(ix,1%Z)]) in Rows. subst ys.
    destruct (NativeKernelLinearValueModel.single_shape _ _ _ One) as [Shape Constant].
    rewrite Shape in Pos. injection Pos as <- <-.
    exact (finish_single i own node dest k K M n a ds limits G r St x slot gen cq gq xc xg rc rg
      f N w s v term ty d poly tag extra _ tau Q V D m vt B tree X mx xt C mc ct full tc t parts ix
      Early Later Time' Start Took Moved Bound Built Account Good Growth OK Room Max VFit Key' Norm
      Missing Read ltac:(etransitivity; [exact (surjective_pairing poly)|now rewrite Shape,Constant]) Event Natural Held
      Var Table Low Div Cache Range Zero).
  - destruct Position as (_ & remaining & Count & ->).
    change (ys = insert_at (NativeKernelLinear.below_count ix rs) (ix,Linear.centered w cf) rs) in Rows.
    rewrite <- Rows in Progress.
    set (ts' := ts ++ [(ix,Linear.centered w cf)]) in *.
    assert (Ty' : fetch Q ty = Some (type_value w s)).
    { destruct Prev as [cl ->]. destruct Step as [c' ->].
      rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _
        (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Look) Away).
      exact Ty. }
    destruct remaining as [|rest].
    + left. eapply resume_value; [exact Whole|exact Course|]. apply copied_value.
      exact (finish_terms_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
        i own node dest k K M n a ds limits G r St slot gen cq gq xc xg rc rg
        f N w s v term ty d poly tag ys extra _ tau Q V D m vt B tree X mx xt C mc ct full tc t ts'
        Ow Fit Early Later Time' Start Took Moved Bound Built Account Good Growth Ty' Away OK Room Max
        VFit Key' Saved' Read Nonempty Poly One Natural Held ltac:(rewrite Count,Nat.add_0_r;exact Progress)
        Var Table Low Div Cache Range Zero (fun _ _ Use => Use x Norm Missing)).
    + destruct (nth_error (fst poly) (S j)) as [[fs' cf']|] eqn:Pos'.
      2: { apply nth_error_None in Pos'. lia. }
      destruct (expression_builder Q a d ds limits G r V ty w s poly tag ys 0 Bound Built Ty') as [Obj _].
      destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Obj) as [fields Get].
      assert (Item : lookup d Y = Some (Cell 0 (P.read_object w s poly))).
      { unfold Y,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        apply NativeCxxHeapLogic.lookup_cons_eq. }
      pose proof (P.loop_variable_call (actual i) a ty term (at_cell (S n)) (at_cell f) (at_cell key)
        (at_cell d) (at_cell (S d)) (RClass 9%positive) (normalized_type (frame_env a term ty n))
        (polynomial_type env) subtract_kind None (term_step (Nat.eqb w 0)) (P.item_at d 0 (S j))
        (term_locations d (S (S j)) rest) (after_terms env ret d (Nat.eqb w 0)) stack Y clock fs' cf' fields
        Get (P.read_item _ _ _ _ _ _ _ _ Item Pos')) as Next.
      assert (Empty : followed dest [] dest)
        by (exists []; split; [apply physical_client;constructor|reflexivity]).
      destruct (run_loop i node dest own stack n a term ty f key d ret w s poly ds limits G r St
        slot gen cq gq A method part xc xg rc rg rest (turn (actual i)) [] tau held Q clock (cmd CNext)
        (S j) tag ys V fs' cf' ts' v D m vt B tree X mx xt C mc ct full tc t
        Ow Fit Bound Built Account Progress Read Poly ltac:(lia) Pos' Ty' Away OK Var Table Low Div
        Cache Range Natural Held Empty Fresh At Next)
        as [Pending|(R & [cl Change] & Bound' & Level' & policy & rho & tag' & zs & status' & Exit & Bad & End)].
      { right. eexists. exists (prefix ++ es),node,dest.
        split; [exact Whole|]. split; [exact Course|]. split; [reflexivity|].
        destruct Pending as (u & pre & rho & entry & W & b & pos & ver & out & turn' & Z &
          parts & coef & terms & C0 & t0 & dt & [cl ->] & Rest).
        exists u,pre,rho,entry,(update a cl Q),b,pos,ver,out,turn',Z,parts,coef,terms,C0,t0,dt.
        split; [now apply NativeKernelLinearMembers.moved_step|exact Rest]. }
      left. eapply resume_value; [exact Whole|exact Course|]. apply copied_value.
      assert (Changed : NativeKernelLinearMembers.moved a L R)
        by (rewrite Change;now apply NativeKernelLinearMembers.moved_step).
      assert (LastStep : status' = Normal CNext \/ status' <> Normal CNext)
        by (destruct status' as [z|e]; [destruct z|];first [now left|right;discriminate]).
      destruct LastStep as [->|Fail].
      2: { destruct (Bad Fail) as (answer & Eq & Why).
           destruct (failed_terms i policy rho own ret F node dest R d w s poly tag' zs 0
             env (Nat.eqb w 0) status' Exit Fail) as [b Returned].
           rewrite Eq in Returned.
           exact (failed_value_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
             i own node dest k K M n a ds limits G r St slot gen cq gq xc xg rc rg
             f N w s v policy rho R b answer Early Later
             (Nat.le_trans _ _ _ Time' (cache_time _ _ _ _ _ _ _ _ _ _ _ Returned))
             Start Took Changed Level' Returned Why). }
      destruct (End eq_refl) as (Z & donor & t' & us & D' & m' & vt' & B' & tree' & X' & mx' & xt' &
        C' & mc' & ct' & New & Valid & Grow & Header & Terms & Gather & Vars & Table' & Low' & Div' & Cache' & Range').
      destruct (Preserve _ Changed) as [K' S'].
      assert (Ty'' : fetch R ty = Some (type_value w s)).
      { destruct (NativeKernelLinearMembers.builder_cell ds limits G Q a r V Built) as [b Value].
        rewrite Change. exact (NativeKernelLinearMembers.away_update a cl b Q Value ty _ Away Ty'). }
      exact (finish_terms_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
        i own node dest k K M n a ds limits G r St slot gen cq gq xc xg rc rg
        f N w s v term ty d poly tag' zs extra policy rho R Z D' m' vt' B' tree' X' mx' xt' C' mc' ct'
        donor tc t' us Ow Fit Early Later Time' Start Took Changed Bound' New Account Valid Grow
        Ty'' Away OK Room Max VFit K' S' Read Nonempty Poly One Header Terms Gather Vars Table'
        Low' Div' Cache' Range' Exit (fun _ _ Use => Use x Norm Missing)).
Qed.
