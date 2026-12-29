From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableQuestions
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps NativeUnrSpecialSource.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.

(* A callback fault stops the cursor. An exception resumes the suspended table. *)
Lemma relay_fault : forall E n h k K d op z,
  relay E n h k K d = Some (Fault op,z) ->
  exists sigma, z = InComparator h k K (sigma,Stopped Undefined).
Proof.
  intros * Step. unfold relay in Step.
  destruct (step _ _ _ _ _) as [[e x]|] eqn:One; [|discriminate Step].
  injection Step as -> <-. rewrite (fault_stops _ _ _ _ _ _ _ One). eexists. reflexivity.
Qed.

Lemma cursor_fault : forall E ctx x op z, table_step E ctx x = Some (Fault op,z) ->
  (forall w, receive E w z = None) /\ table_step E ctx z = None.
Proof.
  intros E ctx [c sigma cmd|h k K d] op z Step.
  - cbn [table_step] in Step.
    destruct (tstep E kernel_special cmd) as [[e y]|] eqn:One.
    + injection Step as -> <-. rewrite (tfault_stops _ _ _ _ _ One). split; reflexivity.
    + unfold ask_at in Step.
      destruct cmd as [t K h| |]; try discriminate.
      destruct t; try discriminate.
      destruct a,b; try discriminate.
      match type of Step with context [if ?r then _ else _] => destruct r; [|discriminate] end.
      match type of Step with context [query_at ?p ?cs ?l ?r] =>
        destruct (query_at p cs l r);[|discriminate] end.
      destruct (relay_fault _ _ _ _ _ _ _ _ Step) as [p ->]. split; reflexivity.
  - destruct (relay_fault _ _ _ _ _ _ _ _ Step) as [p ->]. split; reflexivity.
Qed.

Lemma text_returns : forall x es y, walk segment event segment_step x es y ->
  forall E w ctx st s p, x = AtText E w ctx st -> y = AtClient s p ->
  Forall defined es /\ exists last, walk cursor event (table_step E ctx) st es last /\
    receive E w last = Some (s,p).
Proof.
  intros x es y Run. induction Run as [x|x e x' es z Step Run IH].
  - intros * -> End. discriminate.
  - intros * -> ->. cbn [segment_step] in Step.
    destruct (table_step E ctx st) as [[a t]|] eqn:One; [|discriminate].
    injection Step as -> <-. unfold deliver in *.
    destruct (receive E w t) as [[area q]|] eqn:End.
    + inversion Run as [|? ? ? ? ? Invalid]; [subst|discriminate Invalid].
      split.
      * constructor; [|constructor]. destruct e; try exact I.
        rewrite (proj1 (cursor_fault _ _ _ _ _ One) w) in End. discriminate.
      * exists t. split; [econstructor;[exact One|constructor]|exact End].
    + destruct (IH E w ctx t s p eq_refl eq_refl) as (Safe & last & Body & Reply).
      split.
      * constructor; [|exact Safe]. destruct e; try exact I.
        destruct (cursor_fault _ _ _ _ _ One) as [Dead Stop].
        inversion Body as [|? ? ? ? ? More]; subst.
        -- rewrite Dead in Reply. discriminate.
        -- rewrite Stop in More. discriminate.
      * exists last. split;[econstructor;eassumption|exact Reply].
Qed.

(* Recover the actual invocation and final callback from any completed
   segment, with the same waiting record and remaining picks. *)
Theorem member_returns : forall s p es t q,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  Forall defined es /\ fst q = fst p /\
  exists w x e y ctx c tail d tau z,
    dispatch_site s p = Some (w,x) /\ tstep (fst p) kernel_special x = Some (e,y) /\
    context_at s w = Some ctx /\ table_clock y = Some c /\ es = e :: tail /\
    walk cursor event (table_step (fst p) ctx) (InTable c (fst (snd p)) y) tail (InTable d tau z) /\
    receive_site (fst p) tau w z = Some (t,q).
Proof.
  intros * Run. inversion Run as [|? e y tail ? Step Rest]; subst.
  cbn [segment_step] in Step. unfold launch_site in Step.
  destruct (dispatch_site s p) as [[w x]|] eqn:Dispatch; [|discriminate].
  destruct (tstep (fst p) kernel_special x) as [[a y']|] eqn:Enter; [|discriminate].
  destruct (context_at s w) as [ctx|] eqn:ContextAt; [|discriminate].
  destruct (table_clock y') as [c|] eqn:Clock; [|discriminate].
  injection Step as -> <-.
  destruct (text_returns _ _ _ Rest (fst p) w ctx (InTable c (fst (snd p)) y') t q eq_refl eq_refl)
    as (Safe & [d tau z|] & Body & Leave); [|discriminate].
  split.
  - constructor;[|exact Safe]. destruct e; try exact I.
    rewrite (tfault_stops _ _ _ _ _ Enter) in Clock. discriminate.
  - split.
    + destruct z as [| |[h v|h err| |]]; try discriminate.
      all: cbn [receive receive_site] in Leave; unfold resume_site in Leave;
        match type of Leave with context [read_end ?u ?b ?r] =>
          destruct (read_end u b r) as [[[held result] width]|];[|discriminate] end;
        injection Leave as _ <-;reflexivity.
    + exists w,x,e,y',ctx,c,tail,d,tau,z.
      exact (conj eq_refl (conj Enter (conj ContextAt (conj Clock (conj eq_refl (conj Body Leave)))))).
Qed.

From CppL Require NativeUnrTableResident.
Lemma dispatched_table : forall s p w x, dispatch_site s p = Some (w,x) -> at_table p = true.
Proof. exact NativeUnrTableResident.dispatch_is_marked. Qed.

(* The first event of a marked call belongs to the table machine. *)
Theorem physical_head : forall p es q, physical_path p es q ->
  match es with
  | [] => p = q
  | e :: tail =>
    if at_table p then
      exists s t w x events r rest,
        dispatch_site s p = Some (w,x) /\
        walk segment event segment_step (AtSite s p) (e :: events) (AtClient t r) /\
        tail = events ++ rest /\ physical_path r rest q
    else
      exists r, B.stepP p = Some (e,r) /\ physical_path r tail q
  end.
Proof.
  intros * Path. induction Path as [p es q Client|s p es t q Member|p es q fs r Left IH Right Next].
  - destruct Client as [|p e y es q Step Rest];[reflexivity|].
    destruct (non_table_step_exact _ _ _ Step) as [Outside Head]. rewrite Outside.
    exists y. exact (conj Head (physical_client _ _ _ Rest)).
  - destruct (member_returns _ _ _ _ _ Member)
      as (_ & _ & w & x & e & y & ctx & c & tail & d & tau & z & Dispatch & _ & _ & _ & -> & _).
    rewrite (dispatched_table _ _ _ _ Dispatch). exists s,t,w,x,tail,q,[].
    split;[exact Dispatch|]. split;[exact Member|]. split;[now rewrite app_nil_r|].
    apply physical_client. constructor.
  - destruct es as [|e es].
    + subst p. exact Next.
    + cbn [app]. destruct (at_table p).
      * destruct IH as (s & t & w & x & events & b & rest & Dispatch & Member & -> & Later).
        exists s,t,w,x,events,b,(rest ++ fs).
        split;[exact Dispatch|]. split;[exact Member|]. split;[now rewrite app_assoc|].
        exact (physical_join _ _ _ _ _ Later Right).
      * destruct IH as (b & Step & Later).
        exists b. exact (conj Step (physical_join _ _ _ _ _ Later Right)).
Qed.

Lemma client_defined : forall p es q, walk B.point event B.stepP p es q ->
  B.exitP q <> Some Undefined ->
  B.exitP p <> Some Undefined /\ Forall defined es /\ fst q = fst p.
Proof.
  intros p es q Walk. induction Walk as [p|[E [sigma p]] e z es q Step Rest IH].
  - intro Live. split;[exact Live|]. split;[constructor|reflexivity].
  - intro Live. destruct (IH Live) as (Safe & Tail & Platform).
    unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd] in Step.
    destruct (H.pstep _ _ _ _ _ _ _ p) as [[f r]|] eqn:One; [|discriminate].
    injection Step as -> <-. split.
    + destruct p;try discriminate.
    + split;[|exact Platform]. constructor;[|exact Tail]. destruct e;try exact I.
      rewrite (H.pfault_stops _ _ _ _ _ _ _ _ _ _ One) in Safe. apply Safe. reflexivity.
Qed.

Theorem physical_defined : forall p es q, physical_path p es q ->
  B.exitP q <> Some Undefined ->
  B.exitP p <> Some Undefined /\ Forall defined es /\ fst q = fst p.
Proof.
  intros * Path. induction Path as [p es q Walk|s p es t q Walk|p es q fs r Left IH Right JH].
  - apply client_defined. induction Walk as [|p e y es q Step Rest Later];[constructor|].
    econstructor;[exact (proj2 (non_table_step_exact _ _ _ Step))|exact Later].
  - intro Live. destruct (member_returns _ _ _ _ _ Walk) as (Safe & Same & w & x & e & y & ctx & c &
      tail & d & tau & z & Dispatch & _).
    split;[|exact (conj Safe Same)]. destruct p as [E [sigma [| | |]]];discriminate.
  - intro Live. destruct (JH Live) as (Ok & Last & After).
    destruct (IH Ok) as (Safe & First & Before). split;[exact Safe|].
    split;[now apply Forall_app|exact (eq_trans After Before)].
Qed.

From CppL Require NativeUnrBufferExecution NativeUnrBufferClosed NativeUnrBufferJoin NativeUnrAnswering.
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).
Local Abbreviation wrong := (NativeUnrAnswering.amiss NativeUnrBufferJoin.strays).
Local Abbreviation continue_at i p d e q :=
  (NativeUnrAdaptive.silent drawing B.point (B.observes i) B.smaller p q d \/
   NativeUnrAdaptive.shown drawing reply event count (stepping i) B.point event (B.observes i) B.reflects (B.policy p) p e q d).

(* Keep the original decisions below the return clock. This gives
   the client its own policy from the next instruction onwards. *)
Theorem resumed_client : forall i initial old p d,
  ready i -> reached i old (begun i initial) d -> B.observes i p d ->
  ~ wrong d /\ forall e q, B.stepP p = Some (e,q) -> continue_at i p d e q.
Proof.
  intros * Ready Past Observed.
  assert (Safe : forall pi z, reached i pi (begun i initial) z -> ~ wrong z).
  { intros pi z Run [Lost|Stray].
    - exact (proj2 (call_paces i initial Ready pi) z Run Lost).
    - exact (NativeUnrBufferClosed.buffer_stays i initial pi z Ready Run Stray). }
  split;[exact (Safe _ _ Past)|]. intros e q Step.
  destruct (NativeUnrBufferExecution.buffer_simulates i p d e q Observed Step)
    as [(fs & z & Course & Bad)|Next];[|exact Next].
  exfalso. set (pi := fun n => if n <? count d then old n else B.policy p n).
  pose proof (NativeUnrAnswering.local NativeUnrBufferJoin.strays i) as Local.
  assert (Before : reached i pi (begun i initial) d).
  { refine (reaches_alike drawing reply event count (stepping i) wrong Local
      (begun i initial) Safe old pi d Past _).
    intros n Bound. unfold pi. destruct (Nat.ltb_spec n (count d));[reflexivity|lia]. }
  destruct (course_above drawing reply event count (stepping i) wrong Local (begun i initial)
    Safe (B.policy p) pi d fs z Course Before
    ltac:(intros n Bound;unfold pi;destruct (Nat.ltb_spec n (count d));[lia|reflexivity]))
    as (Replay & _).
  exact (Safe pi z (course_reaches drawing reply event count (stepping i) (begun i initial)
    pi d fs z Replay Before) Bad).
Qed.

From CppL Require Import NativeUnrTableBuildOperand NativeUnrTableSearch NativeUnrTableValuesClient.
From CppL Require NativeUnrTableStack.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation answered_by i := (course drawing reply event count (stepping i)).

Definition resumed_trace i initial old origin first plan es sigma own h k K M c result events :=
  let last := response_point (actual i) sigma own h k K result 0 in
  let target := (sigma,ends k K (State M c) result) in
  exists pi,
    physical_path first events last /\ Forall defined events /\ charged (actual i) result (requests events) /\
    (exists xs ys, es = List.concat xs /\ events = List.concat ys /\ Forall2 (copy_cost (actual i)) xs ys) /\
    (forall e, caused (actual i) es e -> caused (actual i) events e) /\
    (forall j, j < count origin -> pi j = old j) /\
    (forall j, count origin <= j < count target -> pi j = table_reply i plan j) /\
    answered_by i pi origin es target /\ reached i pi (begun i initial) target /\
    B.observes i last target /\ B.clock last = count target /\ ~ wrong target /\
    (forall e q, B.stepP last = Some (e,q) -> continue_at i last target e q).

Definition resumed_execution i initial old origin first plan es sigma own h k K M c result :=
  exists events, resumed_trace i initial old origin first plan es sigma own h k K M c result events.

Theorem resume_trace : forall i initial old origin first plan es sigma own h k K M c result events,
  let last := response_point (actual i) sigma own h k K result 0 in
  let target := (sigma,ends k K (State M c) result) in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i initial) origin ->
  physical_path first events last ->
  (exists xs ys, es = List.concat xs /\ events = List.concat ys /\ Forall2 (copy_cost (actual i)) xs ys) ->
  (forall e, caused (actual i) es e -> caused (actual i) events e) ->
  through_call i origin (table_reply i plan) es target ->
  B.client_at i last target -> charged (actual i) result (requests es) ->
  resumed_trace i initial old origin first plan es sigma own h k K M c result events.
Proof.
  intros * Ready Ow Fit Past Path Costs Cause Run (View & Track & Active) Paid.
  set (pi := fun j => if j <? count origin then old j else table_reply i plan j).
  assert (Earlier : forall j, j < count origin -> pi j = old j).
  { intros j L. unfold pi. now rewrite (proj2 (Nat.ltb_lt _ _) L). }
  assert (Later : forall j, count origin <= j < count target -> pi j = table_reply i plan j).
  { intros j [L _]. unfold pi. now rewrite (proj2 (Nat.ltb_ge _ _) L). }
  destruct (proj2 (proj2 Run) pi Later) as (Text & Advance).
  pose proof (Advance _ _ Past Earlier) as Reached.
  assert (Seen : B.observes i last target).
  { split;[reflexivity|]. split;[exact Ow|]. split;[exact Fit|]. split;[exact View|].
    destruct result;exact Track. }
  destruct (physical_defined _ _ _ Path ltac:(destruct result;discriminate)) as (_ & Safe & _).
  exists pi. split;[exact Path|]. split;[exact Safe|]. split.
  - intros e Throw Fault. destruct (Paid e Throw Fault) as (n & j & ds & Used & Serve).
    destruct (Cause e (ex_intro _ n (ex_intro _ j (ex_intro _ ds (conj (asked_for _ _ _ _ Used) Serve)))))
      as (d & a & ns & Present & Error).
    exists d,a,ns. split;[|exact Error]. apply in_flat_map. exists (RequestAt d a ns). now split;[|left].
  - split;[exact Costs|]. split;[exact Cause|]. split;[exact Earlier|]. split;[exact Later|].
    split;[exact Text|]. split;[exact Reached|]. split;[exact Seen|].
    split;[symmetry;exact (B.on_time _ _ _ Seen)|].
    exact (resumed_client i initial pi last target Ready Reached Seen).
Qed.

Theorem resume_copy : forall i initial old origin first plan es sigma own h k K M c result,
  let last := response_point (actual i) sigma own h k K result 0 in
  let target := (sigma,ends k K (State M c) result) in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i initial) origin ->
  copy_walk (actual i) first es last -> through_call i origin (table_reply i plan) es target ->
  B.client_at i last target -> charged (actual i) result (requests es) ->
  resumed_execution i initial old origin first plan es sigma own h k K M c result.
Proof.
  intros * Ready Ow Fit Past (events & Path & Costs & Cause) Run View Paid.
  exists events. exact (resume_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Ready Ow Fit Past Path Costs Cause Run View Paid).
Qed.

Theorem resume_equal_requests : forall i initial old origin first plan es sigma own h k K M c result events,
  let last := response_point (actual i) sigma own h k K result 0 in
  let target := (sigma,ends k K (State M c) result) in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i initial) origin ->
  physical_path first events last -> requests events = requests es ->
  through_call i origin (table_reply i plan) es target ->
  B.client_at i last target -> charged (actual i) result (requests es) ->
  resumed_trace i initial old origin first plan es sigma own h k K M c result events.
Proof.
  intros * Ready Ow Fit Past Path Same Run View Paid.
  eapply resume_trace;[exact Ready|exact Ow|exact Fit|exact Past|exact Path| |
    exact (causes_transfer _ _ Same (actual i))|exact Run|exact View|exact Paid].
  exists [es],[events]. cbn [List.concat]. rewrite !app_nil_r.
  split;[reflexivity|]. split;[reflexivity|]. constructor;[|constructor].
  exists (requests es),[]. cbn [flat_map]. now rewrite !app_nil_r.
Qed.

From CppL Require Import NativeKernelInterface NativeKernelEncoding NativeKernelObjects NativeKernelLinearState
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildPrefix NativeUnrTableBuildRunFinish
  NativeUnrTableArguments NativeUnrTablePathCoverage.
From CppL Require Linear NativeKernelLinear NativeKernelLinearMembers NativeKernelTrees.

Theorem value_from_facts : forall i initial old sigma own h k K M n a term ty ds limits G r St x w s
    slot gen cq gq xc xg rc rg Fs (A : NativeCxxValue.state) (method part : nat),
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first : B.point := (actual i,(sigma,H.PRunning cmd K own h)) in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i initial) origin ->
  B.client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun d => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) d Linear.empty Fs) St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  exists plan es tau held R c result,
    let target := (tau, ends k K (State R c) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    resumed_execution i initial old origin first plan es tau own held k K R c result /\
    through_call i origin (table_reply i plan) es target /\ B.client_at i final target /\
    value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
      M n a ds limits G r St slot gen cq gq xc xg rc rg R c result.
Proof.
  intros i initial old sigma own h k K M n a term ty ds limits G r St x w s
    slot gen cq gq xc xg rc rg Fs A method part cmd origin first
    Ready Ow Fit Past At Builder Tables Size Prefix Term Off Fits TypeOf Apart Width.
  destruct Tables as (D & m & vt & B0 & tree & X & mx & xt & C & mc & ct & Vars & Div & Small & Get & Cache & Ranges).
  destruct (prefix_count _ _ _ _ _ _ Prefix) as (Account & Room).
  assert (Bound : (Z.of_nat (3 * List.length Fs) <= 3 * 2 ^ 63)%Z).
  { unfold fits_size in Size. rewrite Nat2Z.inj_mul. lia. }
  destruct (value_invoked i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B0 cq gq tree A method part X mx xc xg xt C mc rc rg ct (3 * List.length Fs)
    Ow Fit At Builder Account Term Off Fits TypeOf Apart Width Vars Div Small Get Cache Ranges Room Bound)
    as (plan & es & tau & held & R & c & result & Copy & Run & Seen & Paid & StateOk).
  exists plan,es,tau,held,R,c,result. split;[|exact (conj Run (conj Seen StateOk))].
  exact (resume_copy i initial old origin first plan es tau own held k K R c result
    Ready Ow Fit Past Copy Run Seen Paid).
Qed.
