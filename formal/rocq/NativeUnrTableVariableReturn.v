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
From CppL Require Import NativeUnrTablePathMove NativeUnrTableClientCalls NativeUnrTableClientRoute.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferAgreement.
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
(* The projected WP records the unsuspended body. Drop exactly the
   already replayed events, recovering the remaining local stack. *)
Lemma body_remainder : forall i pi k K d pre rest z here,
  source i pi d (pre ++ rest) z -> ~ lost z ->
  source i pi (under_caller k K d) pre here ->
  exists x, under_caller k K x = here /\ source i pi x rest z.
Proof.
  intros i pi k K d pre. revert d.
  induction pre as [|e pre IH]; intros d rest z here Run Live Steps.
  - inversion Steps; subst. exists d. now split.
  - inversion Run as [|? event next ? ? First Tail]; subst.
    assert (One : source i pi d [e] next) by (econstructor; [exact First|constructor]).
    destruct (suspend_course _ _ _ _ _ One (proj1 (course_interval _ _ _ _ _ Tail Live)) k K)
      as [Start _].
    inversion Start as [|? event' next' ? ? A B]; subst. inversion B; subst.
    inversion Steps as [|? event' next' ? ? C D]; subst.
    rewrite A in C. injection C as <-. exact (IH _ _ _ _ Tail Live D).
Qed.

Lemma same_local_stack : forall k K x y,
  live_client y ->
  NativeUnrTableStack.suspend k K x = NativeUnrTableStack.suspend k K y -> x = y.
Proof.
  intros k K [c F u|e F u|[u v|u e| |]] [cmd L t|err L t|out] Live Eq;
    try contradiction; cbn [NativeUnrTableStack.suspend] in Eq; try discriminate Eq.
  - injection Eq as -> Rest ->. apply app_inv_tail in Rest. now subst.
  - injection Eq as -> Rest ->. apply app_inv_tail in Rest. now subst.
  - injection Eq as _ Rest _. apply (f_equal (@List.length frame)) in Rest.
    rewrite length_app in Rest. cbn in Rest. lia.
  - injection Eq as _ Rest _. apply (f_equal (@List.length frame)) in Rest.
    rewrite length_app in Rest. cbn in Rest. lia.
Qed.

Lemma local_ready : forall G F k K s,
  @NativeUnrBufferStack.arranged with_closures unobserved G (F ++ Caller k :: K) s ->
  @NativeUnrBufferStack.stacked ClientRegion unobserved F ->
  @NativeUnrBufferStack.arranged ClientRegion unobserved G F s.
Proof.
  intros * (_ & (post & Eq) & Rest) Local.
  split; [exact Local|]. split; [|exact Rest].
  exists (NativeUnrBufferStack.automatics K ++ post).
  rewrite Eq. clear Eq Local Rest. induction F as [|frame F IH]; [reflexivity|].
  destruct frame; cbn [NativeUnrBufferStack.automatics app] in *; try exact IH.
  f_equal. exact IH.
Qed.

Lemma scoped_remainder : forall i k K sigma x point,
  let node := under_caller k K (sigma,x) in
  owed i -> client_at i point node ->
  match x with
  | Running c F _ => @NativeUnrBufferStack.stacked ClientRegion unobserved F /\
      @NativeUnrBufferStack.scoped ClientRegion unobserved F NativeUnrBufferStack.closed c
  | Unwound _ F _ => @NativeUnrBufferStack.stacked ClientRegion unobserved F
  | _ => False
  end -> route x.
Proof.
  intros i k K sigma x point node Ow (_ & (G & Led & _) & _) Local.
  destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as [ghost Ready].
  exists ghost. destruct x as [c F s|e F s|out].
  - exact (@NativeUnrBufferStack.running_closed ClientRegion unobserved ghost F s c
      (local_ready ghost F k K s (proj1 Ready) (proj1 Local)) (proj2 Local)).
  - exact (local_ready ghost F k K s Ready Local).
  - contradiction.
Qed.

Lemma invocation_remainder : forall i pi j args k K sigma s pre picks x fs tau u r body,
  let origin := (sigma,Running (Invoke j args k) K s) in
  let node := under_caller k K (picks,x) in
  let root := (sigma,Running (NativeUnrRun.kernel_enter j args) [] s) in
  let stop := (tau,Stopped (NativeUnrTableStack.returned u r)) in
  live_client x -> source i pi origin pre node ->
  Action Control :: body = pre ++ fs -> source i pi root body stop ->
  source i pi (picks,x) fs stop.
Proof.
  intros * Open Steps Eq Body.
  assert (Safe : ~ lost stop) by (destruct r; intros [Bad|Bad]; discriminate).
  assert (Different : origin <> node).
  { unfold origin,node,under_caller. destruct x as [c F t| |]; [|discriminate|contradiction].
    cbn [NativeUnrTableStack.suspend snd fst]. intro Same. injection Same. intros.
    match goal with Eq : K = F ++ _ |- _ =>
      apply (f_equal (@List.length frame)) in Eq; rewrite length_app in Eq; cbn in Eq; lia end. }
  destruct pre as [|ev0 pre].
  { exfalso. inversion Steps; subst. apply Different. unfold origin, node, under_caller. f_equal. assumption. }
  cbn [app] in Eq. injection Eq as <- ->.
  unfold origin in Steps. inversion Steps as [|? ev first hs ? Head Tail]; subst.
  assert (First : on drawing reply event count (stepping i) pi (sigma,Running (Invoke j args k) K s) =
      Some (Action Control,under_caller k K root)).
  { unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. reflexivity. }
  rewrite First in Head. injection Head as <-.
  destruct (body_remainder _ _ _ _ _ _ _ _ _ Body Safe Tail) as ([q y] & Same & Rest).
  unfold node, under_caller in Same. cbn [fst snd] in Same.
  injection Same as -> Cells. rewrite (same_local_stack _ _ _ _ Open Cells) in Rest. exact Rest.
Qed.

Lemma local_suffix : forall i k K base picks x tau u r fs own h,
  let node := under_caller k K (picks,x) in
  let plan := combine_turns node base (turn (actual i)) in
  let stop := (tau,Stopped (NativeUnrTableStack.returned u r)) in
  let point := staged i picks own h (snd node) in
  owed i -> fit (environment i) -> live_client x -> route x ->
  source i (table_reply i plan) (picks,x) fs stop ->
  client_at i point node ->
  exists held, host_walk point fs (response_point (actual i) tau own held k K r 0) /\
    client_at i (response_point (actual i) tau own held k K r 0) (tau,ends k K u r).
Proof.
  intros * Ow Fit Live Scoped Course At.
  assert (End : ~ lost stop) by (destruct r; intros [Bad|Bad]; discriminate).
  assert (Clock : count (picks,x) = count node).
  { destruct x; [reflexivity|reflexivity|contradiction]. }
  assert (Actual : source i (reply_at (actual i)) (picks,x) fs stop).
  { apply (proj2 (proj2 (course_interval _ _ _ _ _ Course End))).
    intros j Bounds. rewrite Clock in Bounds. unfold table_reply,reply_at.
    cbn [NativeCxxOrderBridge.turning turn]. unfold plan,combine_turns.
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 Bounds)). reflexivity. }
  pose proof (proj1 (suspend_course _ _ _ _ _ Actual End k K)) as Rest.
  pose proof (body_without_members i _ _ _ Actual Scoped k K) as Plain.
  assert (Alive : live_client (snd (under_caller k K stop))) by (destruct r; exact I).
  destruct (client_route _ _ _ _ Rest Ow Fit Plain Alive own h At) as (held & Walk & _ & Seen).
  exists held. destruct r; exact (conj Walk Seen).
Qed.

(* The complete method is evaluated with the turns already used by
   dispatch, then the platform turns for the local suffix. Its unsuspended
   body determines exactly where the suffix stops. *)
Lemma invocation_suffix : forall i sigma own h k K M n a id args history base picks x entry
    full tau u r body mark,
  let c := Invoke id args k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  let policy := combine_turns node base (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first site ->
  through_call i site (table_reply i base) history node ->
  client_at i point node -> scope_on mark (snd node) -> live_client x -> route x ->
  n <= S mark -> S mark < next u -> (exists cl, memory u = update a cl M) ->
  through_call i site (table_reply i policy) full (tau, ends k K u r) ->
  full = Action Control :: body ->
  source i (table_reply i policy) (sigma,Running (NativeUnrRun.kernel_enter id args) [] (State M n))
    body (tau,Stopped (NativeUnrTableStack.returned u r)) ->
  exists suffix held,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    full = history ++ suffix /\ host_walk point suffix final /\ client_at i final target /\
    source i (table_reply i policy) (picks,x) suffix (tau,Stopped (NativeUnrTableStack.returned u r)).
Proof.
  intros * Ow Well At Prefix Seen Scope Open Code Early Time PutAt Run BodyEq Body.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & G0 & Led & _).
  assert (Safe : ~ lost node) by (destruct x; [| |contradiction]; intros [Bad|Bad]; discriminate).
  assert (Prior : through_call i site (table_reply i policy) history node).
  { apply keep_course; [|exact Safe].
    refine (proj1 (proj2 (proj2 Prefix) (table_reply i policy) _)).
    intros j Bounds. unfold table_reply,reply_at.
    cbn [NativeCxxOrderBridge.turning turn]. unfold policy,combine_turns.
    rewrite (proj2 (Nat.ltb_lt _ _) (proj2 Bounds)). reflexivity. }
  assert (Gone : NativeUnrTableStable.retired (S mark) (snd (tau,ends k K u r))).
  { assert (Old : NativeUnrTableStable.past (S mark) u).
    { split; [exact Time|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      destruct PutAt as [cell Put]. rewrite Put,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S mark) InUse). change (S mark < n) in Below. lia. }
    destruct r; exact Old. }
  assert (Alive : ~lost (tau,ends k K u r)) by (destruct r; intros [Bad|Bad]; discriminate).
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Prior Scope Run Gone Alive) as (suffix & -> & End).
  pose proof (invocation_remainder i (table_reply i policy) id args k K sigma (State M n) history picks x
    suffix tau u r body Open (proj1 Prior) (eq_sym BodyEq) Body) as Remaining.
  destruct (local_suffix i k K base picks x tau u r suffix own entry Ow Well Open Code Remaining Seen)
    as (held & Walk & Back).
  exists suffix,held. exact (conj eq_refl (conj Walk (conj Back Remaining))).
Qed.

Theorem variable_suffix : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history base picks x entry,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  let policy := combine_turns node base (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  through_call i site (table_reply i base) history node ->
  client_at i point node -> scope_on n (snd node) -> live_client x -> route x ->
  exists suffix tau held u r,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    host_walk point suffix final /\
    through_call i site (table_reply i policy) (history ++ suffix) target /\
    client_at i final target /\
    source i (table_reply i policy) (picks,x) suffix (tau,Stopped (NativeUnrTableStack.returned u r)) /\
    variable_result i ds limits G budget St prior w s (fst poly) index fs coefficient ts terms
      a M n (history ++ suffix) u r.
Proof.
  intros * Ow Well At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK
    Prefix Seen Scope Open Code.
  destruct (variable_response_body i policy sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK)
    as (full & tau & u & r & Run & _ & Post & body & BodyEq & Body).
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  assert (Arg : fetch M (factor_slot p) = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member; [exact Mono|reflexivity]).
  assert (Small : (Z.of_nat budget < 4294967296)%Z) by (change (budget <= 4096) in Bound; lia).
  pose proof (variable_clock i (table_reply i policy) sigma a ty (factor_slot p) k K M n
    w s fs budget full tau u r (running_below _ _ _ _ _ _ _ _ At) Ty Arg Value Small (proj1 Run)) as Time.
  destruct (invocation_suffix i sigma own h k K M n a 443
    [RLoc (at_cell a); RLoc ty; RLoc (factor_slot p)] history base picks x entry full tau u r body n
    Ow Well At Prefix Seen Scope Open Code (Nat.le_succ_diag_r n) Time (proj1 Post) Run BodyEq Body)
    as (suffix & held & -> & Walk & Back & Remaining).
  exists suffix,tau,held,u,r.
  exact (conj Walk (conj Run (conj Back (conj Remaining Post)))).
Qed.

Theorem variable_finish : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history base picks x entry,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  let policy := combine_turns node base (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  followed first history point -> through_call i site (table_reply i base) history node ->
  client_at i point node -> scope_on n (snd node) -> live_client x -> route x ->
  exists suffix tau held u r,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    host_walk point suffix final /\ followed first (history ++ suffix) final /\
    through_call i site (table_reply i policy) (history ++ suffix) target /\
    client_at i final target /\
    source i (table_reply i policy) (picks,x) suffix (tau,Stopped (NativeUnrTableStack.returned u r)) /\
    variable_result i ds limits G budget St prior w s (fst poly) index fs coefficient ts terms
      a M n (history ++ suffix) u r.
Proof.
  intros * Ow Well At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK
    Reached Prefix Seen Scope Open Code.
  destruct (variable_suffix i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history base picks x entry Ow Well At Builder Before Past Fit Position
    Nonempty Ty Away Mono Far OK Prefix Seen Scope Open Code)
    as (suffix & tau & held & u & r & Walk & Rest).
  exists suffix,tau,held,u,r.
  exact (conj Walk (conj (follow_client _ _ _ _ _ Reached Walk) Rest)).
Qed.
