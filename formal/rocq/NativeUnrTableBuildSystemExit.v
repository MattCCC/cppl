From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrScope
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableBuildNormalized
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep
  NativeUnrTableRegistrationConstrain NativeUnrTableBuildSystem NativeUnrTableBuildSystemCall
  NativeUnrTableVariableReturn NativeUnrTablePickedDivisions NativeUnrTableBuildFactReturn NativeUnrTablePathReturn
  NativeUnrTableRangeSteps NativeUnrTableIndexGuard.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelLinear NativeKernelLinearValues
  NativeUnrTableBuilder
  NativeUnrSource NativeUnrRun NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableStack
  NativeUnrBufferSource NativeUnrBufferExecution NativeUnrRealize
  NativeKernelLinearSystemMain NativeKernelCheckRefinement NativeKernelLinearSystem NativeUnrBufferClosed
  NativeUnrBufferClosures NativeUnrBufferJoin NativeUnrTableStable NativeUnrBufferStack
  NativeUnrCalls NativeUnrMarks Linear Syntax.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* A physical client interval fixes one policy on the interval of
   counts it used. This includes any intervening FrameBuffer steps. *)
Lemma client_interval_course : forall i init, ready i ->
  forall first events last, host_walk first events last ->
  forall pi d, past_to i init pi d -> NativeUnrBufferEndpoint.observes i first d ->
  exists policy es z, through_call i d policy es z /\ NativeUnrBufferEndpoint.observes i last z.
Proof.
  intros i init Ready first events last Walk.
  induction Walk as [p|p e q events y Step Walk IH];intros pi d Past View.
  - exists pi,[],d. split;[|exact View]. apply keep_course;[constructor|].
    exact (proj2 (call_paces i init Ready pi) d Past).
  - destruct (non_table_step_exact _ _ _ Step) as [_ Move].
    destruct (NativeUnrBufferExecution.buffer_simulates _ _ _ _ _ View Move) as
      [(fs & x & Bad & Lost)|[[Next _]|(fs & x & _ & Run & Next & _)]].
    + destruct (continued _ _ _ _ _ _ _ Ready Past Bad) as [_ [rho Reached]].
      exfalso. destruct Lost as [Gone|Stray].
      * exact (proj2 (call_paces i init Ready rho) x Reached Gone).
      * exact (NativeUnrBufferClosed.buffer_stays i init rho x Ready Reached Stray).
    + exact (IH pi d Past Next).
    + destruct (continued _ _ _ _ _ _ _ Ready Past Run) as [Le [rho Visit]].
      destruct (IH rho x Visit Next) as (plan & tail & z & [Rest _] & Seen).
      destruct (continued _ _ _ _ _ _ _ Ready Visit Rest) as [_ [theta Finish]].
      pose proof (proj2 (call_paces i init Ready theta) z Finish) as Safe.
      set (policy := fun j => if j <? count x then NativeUnrBufferEndpoint.policy p j else plan j).
      exists policy,(fs ++ tail),z. split;[|exact Seen]. apply keep_course;[|exact Safe].
      eapply course_app.
      * apply (proj2 (proj2 (course_interval _ _ _ _ _ Run
          (proj2 (call_paces i init Ready rho) x Visit)))).
        intros j Bound. unfold policy. destruct (Nat.ltb_spec j (count x));[reflexivity|lia].
      * apply (proj2 (proj2 (course_interval _ _ _ _ _ Rest Safe))).
        intros j Bound. unfold policy. destruct (Nat.ltb_spec j (count x));[lia|reflexivity].
Qed.

(* Variant 18 passes both spans by value.  Run the existing arithmetic
   evaluator under the policy observed on this part of the call. *)
Lemma arithmetic_report : forall E M n pc pl goal ds limits G Fs P q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  NativeCxxLogic.below n M ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  exists d result,
    reports E (system_call pc rows goal pl locals) (State M n) (fun _ => True) (State M d) result /\
    (forall x, result = Normal x -> emitted_result ds limits G Fs P (Normal x)).
Proof.
  intros * Low Context Limits (p & j & ty & head & tail & Arg & Len & Back & Size & Types)
    Origin Window Goal Valid Bound Facts.
  assert (Loc : NativeKernelInterface.locals_at M (RVal locals) G).
  { split;[exact Size|]. split;[exact Types|]. right.
    exists p,j,ty,head,tail. rewrite length_map,length_rev. exact (conj Arg (conj Len Back)). }
  assert (Rows : NativeKernelLinearSystemMain.fact_argument True M (RVal rows) (map enc_of_prop Fs)).
  { destruct Window as [->|(_ & -> & -> & Empty)].
    - destruct Origin as [Read|[_ Impossible]];[|discriminate].
      left. right. exists sp,(List.length before),t,before,rest.
      rewrite length_map. exact (conj eq_refl (conj eq_refl Read)).
    - right. pose proof (f_equal (@List.length _) Empty) as Len0. rewrite length_map in Len0.
      split;[exact I|]. split;[exact Empty|]. unfold rows. rewrite Len0. reflexivity. }
  pose proof (NativeKernelLinearSystemMain.arithmetic_system_emits
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer
    NativeKernelCheckRefinement.values_at_all_levels NativeKernelCheckRefinement.truth_holds
    (NativeUnrRun.choosing_as E) (RLoc pc) (RVal rows) (RLoc goal) (RLoc pl) (RVal locals)
    ds Fs P limits G M n Low Context Rows Goal Limits Loc Bound Facts Valid) as Spec.
  destruct Spec as ([[N d] x|[N d] e| |] & (depth & Run) & Post);try contradiction.
  all: destruct Post as (Eq & _ & Good); change (N = M) in Eq;subst N;
    specialize (Run depth (le_n depth)).
  all: pose proof (NativeUnrRun.kernel_entered E depth depth 465 18%N
    [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] (State M n)) as Enter.
  all: change (NativeUnrRealize.reaches E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (kernel (NativeUnrRun.choosing_as E) 465 [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals]
      depth (State M n)) (system_call pc rows goal pl locals) (State M n)) in Enter.
  all: change (linear_function "arithmetic_system" 0) with 465%positive in Run;rewrite Run in Enter.
  - exists d,(Normal x). split.
    + intros k K. eapply leads_weaken;[exact (Enter k K)|intros;exact I].
    + intros y Eq. injection Eq as <-. destruct Good as [(s & w & -> & Evidence)|Error].
      * left. exists s,w. exact (conj eq_refl Evidence).
      * now right.
  - exists d,(Thrown e). split;[|intros;discriminate].
    intros k K. eapply leads_weaken;[exact (Enter k K)|intros;exact I].
Qed.

Lemma client_response_course : forall i init old sigma own h k K M n j args events picks out ret F L d prior,
  let c := Invoke j args k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let edge := response_point (actual i) picks own out ret F prior 0 in
  let node := (picks,ends ret F (State L d) prior) in
  ready i -> owed i -> fit (environment i) -> past_to i init old site -> client_at i first site ->
  host_walk first events edge -> client_at i edge node ->
  exists policy es, through_call i site policy es node.
Proof.
  intros * Ready Ow Fit Past (Image & Track & _) Walk Seen.
  assert (View : NativeUnrBufferEndpoint.observes i first site) by exact (conj eq_refl (conj Ow (conj Fit (conj Image Track)))).
  destruct (client_interval_course i init Ready first events edge Walk old site Past View)
    as (pi & es & [tau z] & Run & _ & _ & _ & [Time Source] & _).
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Seen) as Eq.
  exists pi,es. change (picks = tau) in Time. subst tau.
  assert (Match : z = ends ret F (State L d) prior).
  { rewrite <- Eq. destruct prior;cbn [edge response_point snd turn_number NativeUnrLibrary.done] in Source;
      inversion Source;subst;reflexivity. }
  subst z. exact Run.
Qed.

Lemma scoped_answer : forall i pi sigma k K M n j args pre picks ret F L d prior
    u result cmd hd frames N t,
  let site := (sigma,Running (Invoke j args k) K (State M n)) in
  let cfg := ends ret F (State L d) prior in
  let node := (picks,ends ret (F ++ Caller k::K) (State L d) prior) in
  let E := replying (environment i) pi in
  owed i -> (exists G, NativeUnrBufferJoin.led i G site) ->
  through_call i site pi pre node -> scope_on n (snd node) ->
  reports E (Invoke j args) (State M n) (fun _ => True) (State M u) result ->
  passage E [] (Running (Invoke j args Return) [] (State M n))
    (Running cmd (hd::frames) (State N (S (S n)))) ->
  passage E [] cfg (ends Return [] t prior) ->
  result = prior.
Proof.
  intros * Ow [G Led] Path Scope Report Entry Exit.
  pose proof (scope_clock_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Report (passage_source _ _ _ _ Entry)) as Time.
  destruct (invocation_body i pi j args (State M n) _ _ _ Report sigma k K)
    as (body & tau & _ & _ & Run & Body & _).
  assert (Gone : NativeUnrTableStable.retired (S n) (snd (tau,ends k K (State M u) result))).
  { assert (Old : NativeUnrTableStable.past (S n) (State M u)).
    { split;[exact Time|]. destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      intro InUse. specialize (Below (S n) InUse). change (S n < n) in Below. lia. }
    destruct result;exact Old. }
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Path Scope Run Gone
    ltac:(destruct result;intros [Lost|Lost];discriminate Lost)) as (qs & Eq & Tail).
  assert (Stack : under_caller k K (picks,cfg) = node) by (destruct prior;reflexivity).
  pose proof (invocation_remainder i pi j args k K sigma (State M n) pre picks cfg qs tau _ _ body
    ltac:(destruct prior;exact I) ltac:(rewrite Stack;exact (proj1 Path)) Eq Body) as Remaining.
  pose proof (passage_join _ _ _ _ _ _ Exit (stop_client E t prior)) as Stop.
  destruct (leads_course i pi _ _ _ (passage_source _ _ _ _ Stop) picks) as (es & last & End & _).
  destruct (common_prefix _ _ _ _ _ Remaining _ _ End) as [(rest & _ & Rest)|(rest & _ & Rest)].
  all: destruct rest;[inversion Rest;destruct result,prior;cbn [NativeUnrTableStack.returned] in *;congruence|
    inversion Rest as [|? ? ? ? ? First _];discriminate First].
Qed.

(* The actual pending removal of the Builder can only complete the
   surrounding invocation. Compare bodies before the caller resumes. *)
Lemma scoped_system : forall i sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t a ret handler pi pre picks cl d answer,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let leave := fun v => Leave (ret (CReturn v)) in
  let F := Automatic a::system_stack handler n k K in
  let L := (a,cl)::system_cells M n rows locals in
  owed i ->
  client_at i first (sigma,Running c K (State M n)) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  through_call i (sigma,Running c K (State M n)) pi pre (picks,ends leave F (State L d) answer) ->
  allocation_exit answer ->
  emitted_result ds limits G Fs P answer.
Proof.
  intros * Ow At Context Limits Locals Origin Window Goal Valid Bound Facts Reply Catch Path Only.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  set (args := [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals]).
  set (E := replying (environment i) pi).
  destruct (arithmetic_report E M n pc pl goal ds limits G Fs P q f sp before rest v t
    Low Context Limits Locals Origin Window Goal Valid Bound Facts) as (u & result & Report & Good).
  pose proof Context as (_ & rev & Read).
  destruct (start_system E pc goal pl q f (List.length G) sp (List.length before) (List.length Fs)
    ds rev P limits Return [] M n Low Read Goal (proj2 Limits)) as (h0 & ret0 & _ & _ & Enter).
  set (frames := [Automatic a; Handler handler; Automatic (S n); Automatic n]).
  assert (Exit : passage E [] (ends leave frames (State L d) answer)
    (ends Return [] (State M d) answer)).
  { unfold frames,L,leave,system_cells. destruct answer as [x|e];cbn [ends].
    - apply pass_leave. rewrite Reply. step_control. do 2 apply pass_leave. apply resting.
    - apply pass_drop. refine (crossing E _ (Action Unwind) _ _ [] _ _ _).
      + exact I.
      + intros. cbn [step NativeUnrMachine.unwind]. rewrite (Catch e Only). reflexivity.
      + do 2 apply pass_drop. apply resting. }
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & g & Led & _).
  assert (Same : result = answer).
  { refine (scoped_answer i pi sigma k K M n system_variant args pre picks leave frames L d answer
      u result _ _ _ _ (State M d) Ow (ex_intro _ g Led) Path _ Report Enter Exit).
    destruct answer;cbn [scope_on snd ends frames app NativeUnrBufferStack.automatics];right;now left. }
  subst result. destruct answer;[apply Good;reflexivity|exact Only].
Qed.

Theorem leaving_system : forall i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t a ret handler events picks out cl d answer,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let leave := fun v => Leave (ret (CReturn v)) in
  let F := Automatic a::system_stack handler n k K in
  let L := (a,cl)::system_cells M n rows locals in
  let endpt := response_point (actual i) picks own out leave F answer 0 in
  ready i -> owed i -> fit (environment i) -> past_to i init old (sigma,Running c K (State M n)) ->
  client_at i first (sigma,Running c K (State M n)) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  host_walk first events endpt -> client_at i endpt (picks,ends leave F (State L d) answer) ->
  allocation_exit answer ->
  emitted_result ds limits G Fs P answer /\
  exists path live,
    let final := response_point (actual i) picks own live k K answer 0 in
    host_walk first path final /\ client_at i final (picks,ends k K (State M d) answer).
Proof.
  intros * Ready Ow Fit Past At Context Limits Locals Origin Window Goal Valid Bound Facts
    Reply Catch Move Seen Only.
  set (args := [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals]).
  destruct (client_response_course i init old sigma own h k K M n system_variant args events picks out leave F L d answer
    Ready Ow Fit Past At Move Seen) as (pi & pre & Path).
  split.
  { exact (scoped_system i sigma own h k K M n pc pl goal ds limits G Fs P q f sp before rest v t
      a ret handler pi pre picks cl d answer Ow At Context Limits Locals Origin Window Goal Valid Bound Facts
      Reply Catch Path Only). }
  assert (Text : passage (actual i) [] (ends leave F (State L d) answer) (ends k K (State M d) answer)).
  { pose proof (system_return (actual i) handler n k K ret M rows locals d answer Reply Catch
      ltac:(intros e ->;exact Only)) as Back.
    unfold leave,F,L. destruct answer;[apply pass_leave|apply pass_drop];exact Back. }
  set (entry := (picks,ends leave F (State L d) answer)).
  destruct (response_progress i entry [] (turn (actual i)) picks own out leave F L d answer k K
    (State M d) answer [] ltac:(apply keep_course;[constructor|destruct answer;intros [Lost|Lost];discriminate])
    Seen Text) as (steps & suffix & live & _ & _ & After & _ & End).
  exists (events ++ suffix),live. exact (conj (walks_together _ _ _ Move _ _ After) End).
Qed.
