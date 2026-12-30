From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTablePathReturn
  NativeUnrTablePickedDivisions NativeUnrTableRegistrationHost NativeUnrTableVariableReturn NativeUnrTablePathOutcome NativeUnrTableRegistrationBound.
From CppL Require NativeUnrBufferClosures NativeUnrBufferStack NativeUnrBufferActive
  NativeKernelLinearSystem NativeKernelLinearSystemRefuted NativeKernelCheckRefinement.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

(* Run the body once with a terminal caller. No later caller step can then
   be mistaken for the initialization of one of this method's locals. *)
Lemma scope_clock_at : forall i plan id args M n P u r cmd frame0 F L f,
  reports (replying (environment i) plan) (Invoke id args) (State M n) P u r ->
  goes (replying (environment i) plan) NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [] (Running (Invoke id args Return) [] (State M n))
    (Running cmd (frame0 :: F) (State L f)) ->
  f <= next u.
Proof.
  intros i plan id args M n P u r cmd frame0 F L f Run Text. set (sigma := fun _ : nat => 0).
  destruct (invocation_course i _ id args (State M n) _ u r Run sigma Return [])
    as (fs & tau & _ & _ & Full & _).
  destruct (leads_course i plan _ _ _ Text sigma) as (es & picks & Steps & _).
  destruct (common_prefix _ _ _ _ _ Steps _ _ (proj1 Full))
    as [(rest & _ & Tail)|(rest & _ & Tail)].
  - pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Tail
      ltac:(destruct r;intros [Lost|Lost];discriminate Lost)))) as Later.
    destruct r;exact Later.
  - destruct r; inversion Tail as [|? evt y ? ? Step More];subst.
    all: unfold stepping in Step; rewrite pace_on in Step; injection Step as <- <-.
    all: inversion More as [|? ? ? ? ? Stop _]; discriminate Stop.
Qed.

Lemma scope_clock : forall i plan id args M n P u r cmd frame0 F L f,
  reports (replying (environment i) (table_reply i plan)) (Invoke id args) (State M n) P u r ->
  passage (actual i) [] (Running (Invoke id args Return) [] (State M n))
    (Running cmd (frame0 :: F) (State L f)) ->
  f <= next u.
Proof.
  intros * Run Text. eapply scope_clock_at;[exact Run|].
  destruct (Text plan) as (es & Steps & <-).
  exact (ordinary_trace _ _ _ _ Steps).
Qed.

Local Abbreviation stop u r := (Stopped (NativeUnrTableStack.returned u r)).

Lemma stop_client : forall E u r, passage E [] (ends Return [] u r) (stop u r).
Proof.
  intros E u [v|e].
  - step_control. apply resting.
  - refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Qed.

Lemma finished_passage : forall i plan sigma x fs tau u r price t result,
  source i (table_reply i plan) (sigma,x) fs (tau,stop u r) ->
  passage (actual i) price x (stop t result) ->
  tau = sigma /\ u = t /\ r = result /\ requests fs = price.
Proof.
  intros * Run Text. destruct (Text plan) as (es & Steps & Price).
  assert (End : fs = es /\ (tau,stop u r) = (sigma,stop t result)).
  { destruct (common_prefix _ _ _ _ _ Run _ _ (trace_course _ _ _ _ _ Steps sigma))
      as [(qs & Eq & Tail)|(qs & Eq & Tail)].
    all: destruct qs;[rewrite app_nil_r in Eq;inversion Tail;split;congruence|inversion Tail as [|? ? ? ? ? First _];discriminate First]. }
  destruct End as [-> Same]. injection Same as -> Eq. destruct r,result;cbn [NativeUnrTableStack.returned] in Eq;repeat split;congruence.
Qed.

From CppL Require NativeUnrTableStable NativeUnrBufferAgreement.

(* The active local locates the physical prefix inside the full invocation.
   Compare the two remaining executions at Stopped, before resuming the caller. *)
Lemma scoped_result_at : forall mark i sigma own h k K M n a id args plan pre picks entry ret F L f prior
    price t result u r,
  let c := Invoke id args k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  let pi := table_reply i plan in
  owed i -> client_at i first site ->
  copy_walk (actual i) first pre point -> through_call i site pi pre node ->
  client_at i point node -> n <= S mark -> scope_on mark (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  NativeKernelLinearMembers.moved a M (memory u) -> S mark < next u ->
  reports (replying (environment i) pi) (Invoke id args) (State M n)
    (charged (replying (environment i) pi) r) u r ->
  u = t /\ r = result /\ exists full held,
    let target := (picks,ends k K u r) in
    let final := response_point (actual i) picks own held k K r 0 in
    copy_walk (actual i) first full final /\ through_call i site pi full target /\
    client_at i final target /\ charged (actual i) r (requests full).
Proof.
  intros * Ow At Copy Path Seen Fresh Scope Text (cell & Put) Time Report.
  destruct (invocation_body i pi id args (State M n) _ u r Report sigma k K)
    as (body & tau & _ & Paid & Run & Body & _).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & G0 & Led & _).
  assert (Gone : NativeUnrTableStable.retired (S mark) (snd (tau,ends k K u r))).
  { assert (Old : NativeUnrTableStable.past (S mark) u).
    { split;[exact Time|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      rewrite Put,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S mark) InUse). change (S mark < n) in Below. lia. }
    destruct r;exact Old. }
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Path Scope Run Gone
    ltac:(destruct r;intros [Lost|Lost];discriminate Lost)) as (qs & Eq & Tail).
  assert (Stack : under_caller k K (picks,cfg) = node) by (destruct prior;reflexivity).
  pose proof (invocation_remainder i pi id args k K sigma (State M n) pre picks cfg qs tau u r body
    ltac:(destruct prior;exact I) ltac:(rewrite Stack;exact (proj1 Path)) Eq Body) as Remaining.
  pose proof (passage_join _ _ _ _ _ _ Text (stop_client (actual i) t result)) as Stop.
  destruct (finished_passage _ _ _ _ _ _ _ _ _ _ _ Remaining Stop) as (-> & -> & -> & Cost).
  rewrite app_nil_r in Cost.
  pose proof (passage_stack _ _ _ _ k K Stop) as Finish.
  rewrite NativeUnrTableStack.suspended_end,app_nil_r in Finish.
  change (passage (actual i) price (snd (under_caller k K (picks,cfg))) (ends k K t result)) in Finish.
  rewrite Stack in Finish.
  destruct (response_progress i site pre plan picks own entry ret J L f prior k K t result price Path Seen Finish)
    as (es & out & held & Free & Charge & Steps & End & Back).
  split;[reflexivity|]. split;[reflexivity|].
  exists (pre ++ qs),held. split.
  - eapply copy_join;[exact Copy|]. apply followed_copy. exists out.
    exact (conj (physical_client _ _ _ Steps) (eq_trans Charge (eq_sym Cost))).
  - rewrite Eq in Run,Paid. exact (conj Run (conj Back Paid)).
Qed.

Lemma scoped_result : forall i sigma own h k K M n a id args plan pre picks entry ret F L f prior
    price t result u r,
  let c := Invoke id args k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  let pi := table_reply i plan in
  owed i -> client_at i first site ->
  copy_walk (actual i) first pre point -> through_call i site pi pre node ->
  client_at i point node -> scope_on n (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  NativeKernelLinearMembers.moved a M (memory u) -> S n < next u ->
  reports (replying (environment i) pi) (Invoke id args) (State M n)
    (charged (replying (environment i) pi) r) u r ->
  u = t /\ r = result /\ exists full held,
    let target := (picks,ends k K u r) in
    let final := response_point (actual i) picks own held k K r 0 in
    copy_walk (actual i) first full final /\ through_call i site pi full target /\
    client_at i final target /\ charged (actual i) r (requests full).
Proof.
  intros * Ow At Copy Path Seen Scope Text Moved Time Report.
  exact (scoped_result_at n i sigma own h k K M n a id args plan pre picks entry ret F L f prior
    price t result u r Ow At Copy Path Seen (Nat.le_succ_diag_r n) Scope Text Moved Time Report).
Qed.

Definition completed_unit i own site first k K M n a ds limits G r post slot gen cq gq xc xg rc rg :=
  exists plan full picks held N d result,
    let target := (picks,ends k K (State N d) result) in
    let final := response_point (actual i) picks own held k K result 0 in
    copy_walk (actual i) first full final /\ through_call i site (table_reply i plan) full target /\
    client_at i final target /\ charged (actual i) result (requests full) /\
    NativeKernelLinearMembers.moved a M N /\ n <= d /\
    unit_outcome i a ds limits G r post full N result /\
    (result = Normal (accepted VUnit) -> builder_links a N slot gen cq gq xc xg rc rg).

Lemma scoped_unit_at : forall mark i sigma own h k K M n a id args ds limits G r (post : Linear.state -> Prop)
    plan pre picks entry ret F L f prior price t result slot gen cq gq xc xg rc rg,
  let c := Invoke id (RLoc (at_cell a)::args) k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.member_call ds limits G id args M n a r RUnit (fun v U => v = VUnit /\ post U) ->
  (exists cmd frame0 frames heap clock, S mark < clock /\
    passage (actual i) [] (Running (Invoke id (RLoc (at_cell a)::args) Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> n <= S mark -> scope_on mark (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  (result = Normal (accepted VUnit) -> builder_links a (memory t) slot gen cq gq xc xg rc rg) ->
  completed_unit i own site first k K M n a ds limits G r post slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Method (cmd & frame0 & frames & heap & clock & Lower & Test) Walk Run Back Fresh Alive Close Links.
  set (E := replying (environment i) (table_reply i plan)).
  destruct (Method (NativeUnrRun.choosing_as E)) as ([[N d] v|[N d] e| |] & (limit & Stop) & Result);
    try contradiction.
  all: destruct Result as (cell & Put & Later & Good).
  all: first [set (answer := @Normal rv v) | set (answer := @Thrown rv e)].
  all: pose proof (evaluated_report E id (RLoc (at_cell a)::args) limit (State M n)
    (State N d) answer (Stop limit (le_n limit))) as Report.
  all: pose proof (scope_clock _ _ _ _ _ _ _ _ _ _ _ _ _ _ Report Test) as Time.
  all: destruct (scoped_result_at mark i sigma own h k K M n a id (RLoc (at_cell a)::args) plan pre picks entry
    ret F L f prior price t result (State N d) answer Ow At Walk Run Back Fresh Alive Close
    (ex_intro _ cell Put) (Nat.lt_le_trans _ _ _ Lower Time) Report) as (<- & <- & full & held & Copy & Done & Seen & Paid).
  all: exists plan,full,picks,held,N,d,answer;split;[exact Copy|];split;[exact Done|];
    split;[exact Seen|];split;[exact Paid|];split;[now exists cell|];split;[exact Later|];split;[|exact Links].
  - destruct Good as [(v' & U & -> & Built & -> & Progress)|Bad].
    + left. exists U. exact (conj eq_refl (conj Built Progress)).
    + now right.
  - destruct Good as [Storage Level]. split;[exact Storage|]. split;[|exact Level].
    destruct (Paid e eq_refl Storage) as (stamp & j & ns & Present & Fault).
    exists stamp,j,ns. exact (conj (asked_for _ _ _ _ Present) Fault).
Qed.

Lemma scoped_unit : forall i sigma own h k K M n a id args ds limits G r (post : Linear.state -> Prop)
    plan pre picks entry ret F L f prior price t result slot gen cq gq xc xg rc rg,
  let c := Invoke id (RLoc (at_cell a)::args) k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.member_call ds limits G id args M n a r RUnit (fun v U => v = VUnit /\ post U) ->
  (exists cmd frame0 frames heap,
    passage (actual i) [] (Running (Invoke id (RLoc (at_cell a)::args) Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap (S (S n))))) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> scope_on n (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  (result = Normal (accepted VUnit) -> builder_links a (memory t) slot gen cq gq xc xg rc rg) ->
  completed_unit i own site first k K M n a ds limits G r post slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Method (cmd & frame0 & frames & heap & Test) Walk Run Back Alive Close Links.
  eapply (scoped_unit_at n i sigma own h k K M n a id args ds limits G r post
    plan pre picks entry ret F L f prior price t result);
    [exact Ow|exact At| | |exact Walk|exact Run|exact Back|lia|exact Alive|exact Close|exact Links].
  - exact Method.
  - exists cmd,frame0,frames,heap,(S (S n)). split;[lia|exact Test].
Qed.

Definition proposition_post (refute : bool) ds limits G St P :=
  NativeKernelLinear.eventually (fun d => (if refute then Linear.refuted else Linear.fact)
    (signature_of ds) (body_of ds) G (S (max_term_depth limits)) d St P).

Theorem proposition_finish : forall i sigma own h k K M n refute a p ds limits G r St w s x y
    plan pre picks entry ret F L f prior price t result slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt w s) x y in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> scope_on n (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  (result = Normal (accepted VUnit) -> builder_links a (memory t) slot gen cq gq xc xg rc rg) ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Copy Run Seen Scope Exit Kept.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  eapply (scoped_unit i sigma own h k K M n a (if refute then 436 else 435)%positive [RLoc p]
    ds limits G r _ plan pre picks entry ret F L f prior price t result);
    [exact Ow|exact At| | |exact Copy|exact Run|exact Seen|exact Scope|exact Exit|exact Kept].
  - intro E. destruct refute.
    + exact (NativeKernelLinearSystemRefuted.refuted_at ds limits G E NativeKernelCheckRefinement.normalizer
        (NativeKernelCheckRefinement.values_at_all_levels ds limits G E)
        (NativeKernelCheckRefinement.truth_holds ds limits G E) M n a r St (RLoc p) P
        Low Earlier Builder Input Away Size).
    + exact (NativeKernelLinearSystem.fact_at ds limits G E NativeKernelCheckRefinement.normalizer
        (NativeKernelCheckRefinement.values_at_all_levels ds limits G E)
        (NativeKernelCheckRefinement.truth_holds ds limits G E) M n a r St (RLoc p) P
        Low Earlier Builder Input Away Size).
  - pose proof Input as Get. unfold fetch in Get.
    destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
    destruct (current p cl) eqn:Live;[|discriminate Get].
    exists (typed_equality refute a p n),(Automatic (S n)),[Automatic n;Caller Return],
      (eq_store M n (equality_part p cl) w s).
    exact (equality_enter (actual i) refute a p Return [] M n w s x y cl Back Found Live Input).
Qed.

From CppL Require Import NativeUnrTableBuildQuotient NativeUnrTableBuildEntry NativeUnrTablePathConvertText.

Lemma operand_declined : forall i sigma own h k K M n refute a p ds limits G r St w s x y
    plan pre picks entry q L f pos prior slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt w s) x y in
  let ret := eq_callback refute a p n pos in let J := eq_frames n (Caller k::K) pos in
  let R := value_locals pos (eq_store L n q w s) in
  let node := (picks,ends ret J (State R f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> (early_value prior \/ exists e, prior = Thrown e) ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Copy Run Seen Early.
  set (F := eq_frames n [] pos).
  assert (Frames : F ++ Caller k :: K = J) by (destruct pos;reflexivity).
  assert (Scope : scope_on n (snd node)).
  { destruct prior,pos;cbn [node J eq_frames equality_frame ends snd scope_on NativeUnrBufferStack.automatics];
      first [now left|right;now left]. }
  assert (Stop : exists price t result,
    passage (actual i) price (ends ret F (State R f) prior) (ends Return [] t result) /\
    result <> Normal (accepted VUnit)).
  { destruct prior as [v|e].
    - destruct Early as [(err & -> & Error)|(e & Bad)];[|discriminate Bad].
      exists (rejection_cost f err),(State L (rejection_clock f err)),(rejected_type (actual i) f err).
      split;[exact (reject_expression refute _ a p n L q w s [] f err pos Error)|apply rejected_guard].
    - exists [],(State L f),(Thrown e). split;[|discriminate].
      destruct pos;cbn [ends F R eq_frames value_locals equality_frame eq_store eq_memory held_sub];
        repeat apply pass_drop;apply resting. }
  destruct Stop as (price & t & result & Exit & Bad).
  eapply (proposition_finish i sigma own h k K M n refute a p ds limits G r St w s x y
    plan pre picks entry ret F R f prior price t result);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|
     rewrite Frames;exact Copy|rewrite Frames;exact Run|rewrite Frames;exact Seen|rewrite Frames;exact Scope|
     exact Exit|intros Accept;contradiction].
Qed.
