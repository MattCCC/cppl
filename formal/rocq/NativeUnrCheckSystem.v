(* Locate the Builder declaration or an actual constructor inside the
   observed source prefix. The return walk covers normal and exceptional exits. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelInterface NativeKernelEncoding NativeKernelObjects
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive
  NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferMachine NativeUnrBufferHost
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableLoan NativeUnrTableAlive NativeUnrTableProjection NativeUnrTableClientPath.
From CppL Require NativeUnrTableQuestions NativeUnrTableMachine NativeUnrBufferClosures NativeUnrBufferAgreement
  NativeUnrDefinitionLoads NativeUnrCalls NativeUnrRun NativeUnrMarks NativeUnrSource
  NativeUnrBufferStack NativeUnrTableStable NativeUnrTableVariableReturn NativeUnrTablePathReturn NativeUnrTablePickedDivisions
  NativeUnrTableStack NativeUnrTableRouting NativeUnrTableSorted NativeUnrTablePosted
  NativeUnrBufferEndpoint NativeUnrBufferSource NativeUnrTableEndpoint.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module D := NativeUnrDefinitionLoads.
Module Route := NativeUnrTableRouting.
Module Posted := NativeUnrTablePosted.
Module Client := NativeUnrBufferEndpoint.
Module Endpoint := NativeUnrTableEndpoint.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past i init pi := (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk Route.point event Route.stepP).
From CppL Require Import NativeUnrTableBuildSystemCall NativeUnrTableBuildSystemExit
  NativeUnrTablePathReturn NativeUnrTableBuildFactReturn NativeUnrTableBirth
  NativeUnrTableBuildAdmission NativeUnrTableBuildSystem.
From CppL Require NativeUnrTablePathSingleton NativeUnrTableBufferFrame.
From CppL Require NativeUnrCheckCaller NativeUnrBufferReview NativeUnrTableReceivers
  NativeKernelTrees NativeKernelLinearSystem NativeKernelLinearSystemMain NativeCxxLogic.
Local Abbreviation closure i := (D.captured_lambda_at_in true true false i).
Local Abbreviation kept i := (D.retained_at_in true true false false i (closure i)).
Local Abbreviation check_kept i :=
  (D.retained true true i (D.captured_lambda true i)).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,PRunning cmd K own h)) : Client.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p :=
  (exists s, snd (Endpoint.active (fst (snd y))) = AtClient s p).
Local Abbreviation host_walk := (walk Client.point event non_table_step).
Local Abbreviation entry := NativeUnrBufferReview.entry_number.

From CppL Require NativeUnrCheckLoads NativeUnrTableClientRoute NativeUnrBufferVisible NativeUnrBufferLinks.

Local Abbreviation actual_pi i := (reply_at (actual i)).

Lemma after_client : forall first es mid, host_walk first es mid ->
  forall rest final, host_walk first (es ++ rest) final -> host_walk mid rest final.
Proof.
  intros * Run. induction Run as [p|p e y fs z Step _ IH];intros more last Walk.
  - exact Walk.
  - inversion Walk as [|? ev x ? ? Next Tail];subst.
    rewrite Step in Next. injection Next as <-. exact (IH _ _ Tail).
Qed.

Lemma prefix_client : forall i start es after final,
  via i (actual_pi i) start (es ++ after) final ->
  exists mid, via i (actual_pi i) start es mid /\ via i (actual_pi i) mid after final.
Proof.
  intros i start es. revert start. induction es as [|e es IH];intros x post y Run.
  - exists x. split;[constructor|exact Run].
  - inversion Run as [|? ev u ? ? Step More];subst.
    destruct (IH _ _ _ More) as (mid & First & Last). exists mid. split;[|exact Last].
    econstructor;eassumption.
Qed.

Lemma helper_load_in : forall i monitor, stepping i = stepping monitor ->
  forall sigma own h k K M n j args pre e rest rho d result,
  let c := Invoke j args k in
  let start := (sigma,Running c K (State M n)) in
  let here := at_host i sigma own h c K in
  let terminal := (rho,ends k K (State M d) result) in
  owed i -> fit (environment i) -> Client.client_at i here start ->
  D.away_in true false false j -> Forall (D.local_rv monitor) args ->
  next (store_at monitor) <= n -> D.local_heap monitor M ->
  NativeUnrTableClientRoute.before_return i start (List.length (pre ++ e :: rest)) ->
  via i (actual_pi i) start (pre ++ e :: rest) terminal ->
  forall body, pre ++ e :: rest = Action Control :: body ->
  via i (actual_pi i) (sigma,Running (NativeUnrRun.kernel_enter j args) [] (State M n))
    body (rho,Stopped (NativeUnrTableStack.returned (State M d) result)) ->
  forall tau own' h' q f J value l term,
  host_walk here pre (at_host i tau own' h' (Load q f) J) ->
  fetch (memory (src own' h')) q = Some value ->
  Route.expression_load q value = Some (l,term) -> False.
Proof.
  intros i monitor SameStep. intros * Ow Fit At Allowed Values Bound Heap Local Run body Cut Body * Walk Read Hit.
  destruct (prefix_client _ _ _ _ _ Run) as (mid & Head & Tail).
  assert (Safe : NativeUnrTableClientRoute.before_return i start (List.length pre)).
  { intros fs u Steps Short. refine (Local _ _ Steps _). rewrite length_app. lia. }
  destruct (NativeUnrTableClientRoute.client_route i start pre mid Head Ow Fit Safe
    (NativeUnrTableClientRoute.still_running _ _ _ _ Tail ltac:(destruct result;exact I)) own h At)
    as (out & Moved & _ & Image).
  pose proof (after_client _ _ _ Walk [] (actual i,(fst mid,replay own out (snd mid)))
    ltac:(rewrite app_nil_r;exact Moved)) as End.
  assert (Same : mid = (tau,Running (Load q f) J (src own' h'))).
  { assert (Eq : (actual i,(fst mid,replay own out (snd mid))) = at_host i tau own' h' (Load q f) J)
      by (inversion End;reflexivity).
    rewrite Eq in Image. destruct mid as [pi x]. destruct Image as ([Time Base] & _).
    cbn [snd fst] in Time,Base. inversion Base. subst. reflexivity. }
  subst mid. destruct pre as [|ev pre];[inversion Head|].
  injection Cut as Event Eq. subst ev body.
  inversion Head as [|? ? u ? ? One Rest];subst.
  unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
  rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in One. injection One as <-.
  rewrite SameStep in Body,Rest.
  refine (NativeUnrCheckLoads.coefficient_prefix monitor (actual_pi i) k K pre _ (e::rest) _ Body
    ltac:(destruct result;intros [Bad|Bad];discriminate) ltac:(discriminate)
    _ _ _ _ _ _ Rest _ _ _ Read Hit).
  rewrite <- NativeUnrCalls.same_entered.
  refine (conj (NativeUnrCheckLoads.coefficient_entry monitor j args Allowed Values)
    (conj Bound (conj Heap _))). constructor.
Qed.

Lemma helper_load : forall i sigma own h k K M n j args pre e rest rho d result,
  let c := Invoke j args k in
  let start := (sigma,Running c K (State M n)) in
  let here := at_host i sigma own h c K in
  let terminal := (rho,ends k K (State M d) result) in
  owed i -> fit (environment i) -> Client.client_at i here start ->
  D.away_in true false false j -> Forall (D.local_rv i) args ->
  next (store_at i) <= n -> D.local_heap i M ->
  NativeUnrTableClientRoute.before_return i start (List.length (pre ++ e :: rest)) ->
  via i (actual_pi i) start (pre ++ e :: rest) terminal ->
  forall body, pre ++ e :: rest = Action Control :: body ->
  via i (actual_pi i) (sigma,Running (NativeUnrRun.kernel_enter j args) [] (State M n))
    body (rho,Stopped (NativeUnrTableStack.returned (State M d) result)) ->
  forall tau own' h' q f J value l term,
  host_walk here pre (at_host i tau own' h' (Load q f) J) ->
  fetch (memory (src own' h')) q = Some value ->
  Route.expression_load q value = Some (l,term) -> False.
Proof. intro i. exact (helper_load_in i i eq_refl). Qed.

Lemma admission_load : forall i owner k K M n sigma h pc pl goal sp off len q f count,
  let rows := VSpan sp off len in
  let locals := VSpan q f count in
  let first := at_host i sigma owner h (system_call pc rows goal pl locals k) K in
  let N := system_cells M n rows locals in
  owed i -> fit (environment i) ->
  check_kept i (Running (system_call pc rows goal pl locals k) K (State M n)) ->
  forall prefix d ds,
  test_charge_at (trial_for pc pl locals goal sp) i N first (prefix ++ [Action Access]) d ds ->
  forall tau own' h' place read J value l term,
  host_walk first prefix (at_host i tau own' h' (Load place read) J) ->
  fetch (memory (src own' h')) place = Some value ->
  Route.expression_load place value = Some (l,term) -> False.
Proof.
  intros * Ow Fit [[Inputs _] [Clock [Heap _]]] pre d ds
    (before & inside & after & picks & held & saved & ret & F & m & ctx & span & p & lim &
      rho & out & z & result & Parts & Begin & At & Walk & [Run _] & Last &
      (-> & -> & -> & Which) & Local & body & Cut & Body) * Reach Read Hit.
  destruct inside as [|ev fs] using rev_ind;[discriminate Cut|].
  rewrite app_assoc in Parts. apply app_inj_tail in Parts as [-> <-].
  apply (after_client _ _ _ Begin) in Reach.
  rewrite <- app_assoc in Run,Cut,Local. cbn [app] in Run,Cut,Local.
  assert (Low : next (store_at i) <= m).
  { pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
    specialize (Below (S n) (Cell 0 locals) ltac:(unfold N,system_cells;cbn [lookup];now rewrite Nat.eqb_refl)). change (S n < m) in Below.
    change (next (store_at i) <= n) in Clock. lia. }
  assert (Ps : D.local_rv i (RLoc pc) /\ D.local_value i rows /\ D.local_rv i (RLoc goal) /\
             D.local_rv i (RLoc pl) /\ D.local_value i locals).
  { inversion Inputs as [|? ? Ctx H1];subst. inversion H1 as [|? ? Rows H2];subst.
    inversion H2 as [|? ? Goal H3];subst. inversion H3 as [|? ? Limit H4];subst.
    inversion H4 as [|? ? Locals _];subst.
    exact (conj Ctx (conj Rows (conj Goal (conj Limit Locals)))). }
  destruct Ps as (Ctx & Rows & Goal & Limit & Locals).
  assert (Visible : D.local_rv i (RLoc p)).
  { destruct Which as [->|(gen & j & ->)];[exact Goal|].
    refine (NativeUnrBufferLinks.visible_part i sp _ _ _).
    - split;[reflexivity|]. exists [PIdx j]. reflexivity.
    - exact (Rows rows (or_introl eq_refl)). }
  assert (Fresh : D.local_heap i N).
  { exact (D.begin_local i (born rows (State M n)) locals
      (D.begin_local i (State M n) rows Heap Rows) Locals). }
  refine (helper_load i picks held saved ret F N m 464
    [RLoc pc;RVal locals;RLoc p;RLoc pl] fs (Action Access) (RequestAt d 0 ds :: after)
    rho z result Ow Fit At _ _ Low Fresh Local Run body Cut Body _ _ _ _ _ _ _ _ _ Reach Read Hit).
  - intros _ _ _. vm_compute. reflexivity.
  - constructor;[exact Ctx|]. constructor;[exact Locals|]. constructor;[exact Visible|].
    constructor;[exact Limit|constructor].
Qed.

Lemma rejection_load : forall i M first prefix d ds,
  error_charge_at i M first (prefix ++ [Action Access]) d ds ->
  forall tau own h q f K value l term,
  host_walk first prefix (at_host i tau own h (Load q f) K) ->
  fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,term) -> False.
Proof.
  intros * Paid * Walk Read Hit.
  destruct (rejection_position _ _ _ _ _ _ Paid) as
    (front & before & start & sigma & owner & held & p & k & J & s & err &
     -> & Start & Head & At & Get & (j & t & _ & ->)).
  apply (after_client _ _ _ Start) in Walk.
  pose proof (after_client _ _ _ Head [] _
    ltac:(rewrite app_nil_r;exact Walk)) as End.
  assert (Same : at_host i sigma owner held (Load p k) J = at_host i tau own h (Load q f) K)
    by (inversion End;reflexivity).
  rewrite Same in At. destruct At as ([_ Base] & _). cbn [snd] in Base.
  inversion Base. subst. rewrite Read in Get. injection Get as Equal. rewrite Equal in Hit. discriminate Hit.
Qed.

Lemma system_entry : forall i args, Forall (D.local_rv i) args ->
  D.scoped_in true true false false i (closure i) (entered captured system_variant args).
Proof.
  intros * Inputs.
  rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, NativeUnrSource.function_body, NativeUnrSource.function_program.
  assert (Mark : NativeUnrMarks.mark_at NativeUnrRun.kernel_marks system_variant = None) by reflexivity.
  assert (Table : NativeUnrMarks.table_at NativeUnrRun.kernel_marks system_variant = None) by reflexivity.
  rewrite Mark,Table.
  destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
  assert (Check : D.function_ok_in true true false f = true).
  { enough (match kernel_function (entry system_variant) with
      | Some f => D.function_ok_in true true false f
      | None => false end = true) as Test.
    { change (kernel_function (entry system_variant) = Some f) in Found.
      rewrite Found in Test. exact Test. }
    vm_compute;reflexivity. }
  exact (D.function_at_in true true false false i _ _ _ Check Inputs Return (fun _ H => H)).
Qed.

Lemma guard_entry : forall i j args, D.away_in true false false j ->
  Forall (D.local_rv i) args ->
  D.scoped_in true true false false i (closure i) (entered captured j args).
Proof.
  intros * Allowed Inputs.
  rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, NativeUnrSource.function_body, NativeUnrSource.function_program.
  destruct (NativeUnrMarks.mark_at _ _) as [mk|] eqn:Is.
  - exact (D.buffer_member_in true true false false i _ _ _ Inputs Return (fun _ H => H)).
  - destruct (NativeUnrMarks.table_at _ _) as [u|] eqn:Use.
    + exact (D.coefficient_member true true false false i _ _ _ Inputs Return (fun _ H => H)).
    + destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
      exact (D.function_at_in true true false false i _ _ _
        (D.caller_types_in true true false _ _ (Allowed eq_refl Use Is) Found) Inputs Return (fun _ H => H)).
Qed.

Definition building x :=
  match x with Running (Invoke j _ _) _ _ => entry j = 434%positive | _ => False end.

Lemma guard_move : forall i pi d e z,
  on drawing reply event count (stepping i) pi d = Some (e,z) ->
  kept i (snd d) -> kept i (snd z) \/ building (snd d).
Proof.
  intros * Step Prev. unfold on,stepping,pace in Step.
  match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
  injection Step as <- <-.
  enough (D.enters_in true true false false i (closure i) (snd d) \/ building (snd d)) as [Next|Done].
  { left. exact (D.preserved_in true true false false _ _ _ _ _ _ _ eq_refl Prev Next One). }
  { now right. }
  destruct (snd d) as [c K s| |];[|left;exact I|left;exact I]. destruct c;try (left;exact I).
  - destruct Prev as [[Values [[Allowed|[On _]] _]] _];[|discriminate].
    destruct Allowed as [Ordinary|Cut];[|now right].
    match goal with |- context [Invoke ?j _ _] =>
      destruct (Pos.eq_dec (entry j) 434) as [Yes|No];[now right|]
    end.
    left. refine (conj eq_refl (conj _ (guard_entry i _ _ Ordinary Values))).
    intros [Same|Bad];[|contradiction].
    subst. specialize (Ordinary eq_refl eq_refl eq_refl). vm_compute in Ordinary. discriminate.
  - left. exact (D.applied_in true true false false i _ _ (proj1 (proj1 Prev)) (proj1 (proj2 (proj1 Prev)))).
Qed.

Definition constructor_before i pi k K d es z :=
  exists prefix current e post,
    es = prefix ++ e :: post /\
    via i pi d prefix (under_caller k K current) /\
    via i pi (under_caller k K current) (e :: post) z /\
    kept i (snd current) /\ building (snd current).

Lemma guard_prefix : forall i pi k K pre d rest z,
  via i pi d (pre ++ rest) z -> ~ lost z -> rest <> [] -> kept i (snd d) ->
  forall tau q f J s, via i pi (under_caller k K d) pre (tau,Running (Load q f) J s) ->
  forall v l x, fetch (memory s) q = Some v ->
    Route.expression_load q v = Some (l,x) ->
    constructor_before i pi k K (under_caller k K d) pre (tau,Running (Load q f) J s).
Proof.
  intros i pi k K pre. induction pre as [|e pre IH];intros d rest z Full Live More Safe tau q f J s Run.
  - destruct d as [picks [c F u| |]].
    + inversion Run;subst. cbn [under_caller NativeUnrTableStack.suspend fst snd] in *.
      intros * Read Hit. destruct Safe as [[Visible _] [_ [Heap _]]].
      exfalso. exact (D.no_expression _ _ _ _ _ (D.get_local _ _ _ _ Heap Visible Read) Hit).
    + inversion Run.
    + destruct rest;[contradiction|]. inversion Full as [|? ? ? ? ? One _]. discriminate One.
  - intros * Read Hit. inversion Full as [|? ev y ? ? First Tail]; subst.
    destruct (guard_move _ _ _ _ _ First Safe) as [Good|Cut].
    2: { exists [],d,e,pre. split;[reflexivity|]. split;[constructor|]. exact (conj Run (conj Safe Cut)). }
    assert (One : via i pi d [e] y) by (econstructor;[exact First|constructor]).
    destruct (suspend_course _ _ _ _ _ One (proj1 (course_interval _ _ _ _ _ Tail Live)) k K)
      as [Start _].
    inversion Start as [|? ev next ? ? Step Done]; subst. inversion Done; subst.
    inversion Run as [|? ev next ? ? Actual Later]; subst.
    rewrite Step in Actual. injection Actual as <-.
    destruct (IH _ _ _ Tail Live More Good _ _ _ _ _ Later _ _ _ Read Hit)
      as (prefix & current & ev & post & -> & Before & After).
    exists (e::prefix),current,ev,post. split;[reflexivity|]. split;[|exact After].
    econstructor;eassumption.
Qed.

Lemma client_cut : forall p fs q, host_walk p fs q ->
  forall x es z, runs x es z -> on_client x p ->
  (exists mid rest, es = fs ++ rest /\ runs x fs mid /\ runs mid rest z /\ on_client mid q) \/
  (exists last after, fs = es ++ after /\ after <> [] /\ on_client z last /\
     host_walk p es last /\ host_walk last after q).
Proof.
  intros p fs q Walk. induction Walk as [p|p e y fs q One More IH];intros x es z Run Start.
  - left. exists x,es. split;[reflexivity|]. split;[constructor|now split].
  - destruct (non_table_step_exact _ _ _ One) as [Off Step].
    inversion Run as [|? ev u tail ? Move Next];subst.
    + right. exists p,(e::fs). split;[reflexivity|]. split;[discriminate|].
      split;[exact Start|]. split;[constructor|]. econstructor;eassumption.
    + destruct (NativeUnrCheckCaller.client_move _ _ _ _ Start Off Move) as (p' & At & Actual).
      rewrite Step in Actual. injection Actual as <- <-.
      destruct (IH _ _ _ Next At) as [(mid & rest & -> & Prefix & Suffix & Here)|
        (last & after & -> & Nonempty & Here & Prefix & Suffix)].
      * left. exists mid,rest. split;[reflexivity|]. split;[econstructor;eassumption|now split].
      * right. exists last,after. split;[reflexivity|]. split;[exact Nonempty|].
        split;[exact Here|]. split;[econstructor;eassumption|exact Suffix].
Qed.

(* The active local span keeps the call open even if the source policy
   changes inside a deferred buffer operation. *)
Lemma builder_before_copy : forall i pi sigma k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let start := (sigma,Running c K (State M n)) in
  owed i -> (exists owner, led i owner start) -> check_kept i (snd start) ->
  NativeCxxLogic.below n M ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  forall tau p g J s value l term es,
  let now := (tau,Running (Load p g) J s) in
  through_call i start pi es now -> ~ NativeUnrTableStable.retired (S n) (snd now) ->
  fetch (memory s) p = Some value -> Route.expression_load p value = Some (l,term) ->
  constructor_before i pi k K start es now.
Proof.
  intros * Ow [owner Led] Safe Low Context Limits Locals Origin Window Goal Valid Bound Facts.
  intros * Seen Live Read Hit.
  set (args := [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals]).
  set (E := replying (environment i) pi).
  destruct (arithmetic_report E M n pc pl goal ds limits G Fs P q f sp before rest v t
    Low Context Limits Locals Origin Window Goal Valid Bound Facts) as (d & result & Report & _).
  pose proof Context as (_ & rev & Ctx).
  destruct (start_system E pc goal pl q f (List.length G) sp (List.length before) (List.length Fs)
    ds rev P limits Return [] M n Low Ctx Goal (proj2 Limits)) as (h0 & ret0 & _ & _ & Enter).
  pose proof (scope_clock_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Report (passage_source _ _ _ _ Enter)) as Time.
  destruct (invocation_body i pi system_variant args (State M n) _ _ _ Report sigma k K)
    as (body & rho & _ & _ & Whole & Body & _).
  assert (Gone : NativeUnrTableStable.retired (S n) (snd (rho,ends k K (State M d) result))).
  { assert (Old : NativeUnrTableStable.past (S n) (State M d)).
    { split;[exact Time|]. destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      intro InUse. specialize (Below (S n) InUse). change (S n < n) in Below. lia. }
    destruct result;exact Old. }
  destruct (common_prefix _ _ _ _ _ (proj1 Whole) _ _ (proj1 Seen)) as [(suffix & _ & Tail)|(suffix & Eq & Tail)].
  - destruct (proj1 (proj2 Whole) _ Led) as [next Visit]. exfalso. apply Live.
    exact (NativeUnrTableStable.retired_along _ _ _ _ _ Tail _ _ Ow Visit (or_intror Gone)).
  - destruct suffix as [|e suffix].
    { assert (Same : now = (rho, ends k K (State M d) result)) by (inversion Tail;unfold now;congruence).
      rewrite Same in Live. contradiction. }
    destruct Seen as [Path _]. unfold start,c,system_call,now in Path. destruct es as [|ev es];[inversion Path|].
    injection Eq as <- Steps. subst body.
    inversion Path as [|? ? y ? ? One Rest];subst.
    unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in One. injection One as <-.
    assert (First : kept i (Running (NativeUnrRun.kernel_enter system_variant args) [] (State M n))).
    { destruct Safe as [[Values _] [Clock [Heap _]]].
      rewrite <- NativeUnrCalls.same_entered.
      refine (conj (system_entry _ _ Values) (conj Clock (conj Heap _))). constructor. }
    destruct (guard_prefix i pi k K es _ (e::suffix) _ Body
      ltac:(destruct result;intros [Bad|Bad];discriminate) ltac:(discriminate)
      First _ _ _ _ _ Rest _ _ _ Read Hit)
      as (prefix & current & op & post & -> & Prior & After).
    exists (Action Control::prefix),current,op,post.
    split;[reflexivity|]. split;[|exact After].
    econstructor;[|exact Prior]. unfold stepping. rewrite pace_on. cbn [fst snd].
    rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. reflexivity.
Qed.

Local Abbreviation physical i tau own h x :=
  ((actual i,(tau,replay own h x)) : Client.point).

Lemma observed_live : forall i tau own h x d, live_client x ->
  Client.client_at i (physical i tau own h x) (tau,x) ->
  Client.observes i (physical i tau own h x) d -> d = (tau,x).
Proof.
  intros i tau own h [c K s|err K s|] [sigma y] Open [[_ Then] _] (_ & _ & _ & [Time Now] & _);
    [| |contradiction].
  all: cbn [snd fst replay] in Time,Now,Then;inversion Then;inversion Now;subst;reflexivity.
Qed.

Definition before_load i z final start :=
  forall x es tau own h, runs x es z -> on_client x (physical i tau own h start) ->
  Client.client_at i (physical i tau own h start) (tau,start) ->
  exists pre mid suffix out,
    es = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    on_client mid (physical i tau own out final) /\
    Client.client_at i (physical i tau own out final) (tau,final).

Lemma before_here : forall i z c, before_load i z c c.
Proof.
  intros * x es tau own h Run Here At.
  exists [],x,es,h. split;[reflexivity|]. split;[constructor|]. exact (conj Run (conj Here At)).
Qed.

Definition reading i (z : Route.point) :=
  exists sigma own h q f K, on_client z (at_host i sigma own h (Load q f) K).

Lemma before_step : forall i z final current e next, reading i z ->
  match current with Running (Load _ _) _ _ => False | _ => True end ->
  client_command current ->
  (forall pick, NativeUnrMachine.step (actual i) NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    pick current = Some (e,next)) ->
  live_client next -> before_load i z final next -> before_load i z final current.
Proof.
  intros * (sigma & saved & store & q & f & K & site & LoadAt) Busy Plain Step Live More.
  intros x es tau own h Run Here Seen.
  assert (One : client_trace (actual i) current [e] next)
    by (econstructor;[exact Plain|exact Step|constructor]).
  destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ One Live Seen)
    as (out & Moved & _ & Image).
  inversion Moved as [|? ? v' ? ? Forward Tail];subst.
  inversion Tail;subst.
  destruct (non_table_step_exact _ _ _ Forward) as [Off ClientStep].
  inversion Run as [|? ev middle rest ? RouteStep Remain];subst.
  - destruct Here as [at' Eq]. rewrite Eq in LoadAt. cbn [replay] in LoadAt.
    destruct current as [cmd J s| |];cbn [replay] in LoadAt;try discriminate LoadAt.
    destruct cmd;try contradiction;discriminate LoadAt.
  - destruct (NativeUnrCheckCaller.client_move _ _ _ _ Here Off RouteStep) as (p & At & Move).
    rewrite ClientStep in Move. injection Move as <- <-.
    destruct (More middle rest tau own out Remain At Image) as (pre & mid & suffix & final' & -> & Prefix & Rest).
    exists (e::pre),mid,suffix,final'. split;[reflexivity|]. split;[|exact Rest].
    econstructor;eassumption.
Qed.

Lemma guard_exit_before_load : forall i z k K M n rows locals d handler ret result,
  reading i z -> system_reply ret ->
  (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  (forall e, result = Thrown e -> NativeCxxLogic.only_allocation e) ->
  before_load i z (ends k K (State M d) result)
    (ends (fun v => ret (CReturn v)) (system_stack handler n k K)
      (State (system_cells M n rows locals) d) result).
Proof.
  intros * Read Reply Handler Only. unfold system_stack,system_cells. destruct result as [v|e];cbn [ends].
  - rewrite Reply.
    do 4 (eapply before_step;[exact Read|exact I|split;[reflexivity|intros;exact (conj I eq_refl)]|
      intro pick;cbn [NativeUnrMachine.step NativeUnrMachine.perform release memory next];
        try rewrite Nat.eqb_refl;reflexivity|exact I|]).
    apply before_here.
  - do 4 (eapply before_step;[exact Read|exact I|exact I|
      intro pick;cbn [NativeUnrMachine.step NativeUnrMachine.unwind release memory next];
        try rewrite (Handler e (Only e eq_refl));try rewrite Nat.eqb_refl;reflexivity|exact I|]).
    apply before_here.
Qed.

Definition reached_declaration i first x es z owner k K M n rows locals :=
  exists fs mid rest tau h F pc pl ps goal facts ret q f count fc fl d handler,
    let cmd := launch_builder pc pl ps goal facts ret in
    let here := at_host i tau owner h cmd F in
    let N := system_cells M n rows locals in
    es = fs ++ rest /\ runs x fs mid /\ runs mid rest z /\ on_client mid here /\
    host_walk first fs here /\ Client.client_at i here (tau,Running cmd F (State N d)) /\
    fetch N pc = Some (VObj C_Context fc) /\ fetch N ps = Some (VSpan q f count) /\
    fetch N pl = Some (VObj C_CoreLimits fl) /\ n < d /\ system_reply ret /\
    F = system_stack handler n k K /\ (forall e, NativeCxxLogic.only_allocation e -> handler e = None) /\
    exists ds limits G Fs P sp before rest v t,
      NativeKernelInterface.context_at N (RLoc pc) ds /\ limits_at N (RLoc pl) limits /\
      locals_at N (RLoc ps) G /\
      fetch N facts = Some (VSpan sp (List.length before) (List.length Fs)) /\
      NativeKernelLinearSystemMain.fact_origin N sp v /\
      NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest /\
      fetch N goal = Some (enc_of_prop P) /\
      NativeKernelTrees.prop_fits P /\ NativeKernelLinearSystem.admitted P /\
      fits_size (List.length Fs) /\ every NativeKernelTrees.prop_fits Fs /\
      every NativeKernelLinearSystem.admitted Fs.

Definition guard_copy i first start k K n es (z : Route.point) :=
  exists tau own h q f J pi fs,
    let p := at_host i tau own h (Load q f) J in
    let now := (tau,Running (Load q f) J (src own h)) in
    on_client z p /\ host_walk first es p /\
    through_call i start pi fs now /\ ~ NativeUnrTableStable.retired (S n) (snd now) /\
    constructor_before i pi k K start fs now.

(* When the actual read precedes the declaration or the diagnostic
   return, retain the exact remaining client interval to that point. *)
From CppL Require NativeUnrTablePathSingleton.

Lemma indexed_load : forall i sigma held mem start K s route prefix d ds rest,
  let first := at_host i sigma held mem start K in
  Client.client_at i first (sigma,Running start K s) ->
  indexed_payments (actual i) (Running start K s) route ->
  route = prefix ++ Action Access :: RequestAt d 0 ds :: rest ->
  forall tau own h q f J value l term,
  host_walk first prefix (at_host i tau own h (Load q f) J) ->
  fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,term) -> False.
Proof.
  intros * At Costs Eq * Walk Read Hit.
  destruct (Costs _ _ _ _ Eq) as (mid & Prefix & [Live Fields]).
  destruct (NativeUnrTablePathSingleton.trace_client _ _ _ _ _ _ _ Prefix Live At)
    as (out & Move & _ & Image).
  pose proof (after_client _ _ _ Move [] _ ltac:(rewrite app_nil_r;exact Walk)) as End.
  assert (Same : physical i sigma held out mid = at_host i tau own h (Load q f) J)
    by (inversion End;reflexivity).
  change (Client.client_at i (physical i sigma held out mid) (sigma,mid)) in Image.
  rewrite Same in Image. destruct Image as ([_ Base] & _). cbn [snd] in Base.
  assert (Which : mid = Running (Load q f) J (src own h)) by (inversion Base;reflexivity).
  destruct (Fields q f J (src own h) value Which Read) as (n & ->). discriminate Hit.
Qed.

Definition guard_charge (after : list event) :=
  forall d ds rest, after <> Action Access :: RequestAt d 0 ds :: rest.

Definition guard_tail_with (fee : list event -> Prop) i (z : Route.point) owner k K M n j args :=
  exists p after rho out handler ret rows locals d,
    let F := system_stack handler n k K in
    let N := system_cells M n rows locals in
    on_client z p /\ fee after /\ system_reply ret /\ n < d /\
    (exists pc goal pl, j = system_variant /\
      args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals]) /\
    ((exists result, let last := ends (fun x => ret (CReturn x)) F (State N d) result in
      host_walk p after (physical i rho owner out last) /\
      Client.client_at i (physical i rho owner out last) (rho,last) /\
      guard_charge after) \/
     (exists pc pl ps goal facts, let cmd := launch_builder pc pl ps goal facts ret in
      let last := at_host i rho owner out cmd F in
      host_walk p after last /\ Client.client_at i last (rho,Running cmd F (State N d)) /\
      guard_charge after)).

Definition guard_tail := guard_tail_with (fun after => after <> []).
Definition declared_at i first x es z owner k K M n j args :=
  exists pc rows goal pl locals, j = system_variant /\
    args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
    reached_declaration i first x es z owner k K M n rows locals.

Definition guarded_at i first x es z owner k K start M n j args :=
  guard_copy i first start k K n es z /\
  (guard_tail i z owner k K M n j args \/ declared_at i first x es z owner k K M n j args).

Definition in_system i x post z sigma held mem j args k K :=
  let c := Invoke j args k in
  let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (src held mem)) in
  let M := memory (src held mem) in let n := next (src held mem) in
  (guard_copy i first start k K n post z /\ guard_tail i z held k K M n j args) \/
  exists pc rows goal pl locals, j = system_variant /\
    args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
    reached_declaration i first x post z held k K M n rows locals.

From CppL Require Import NativeUnrTableBuildFacts NativeUnrTableBuildBoundary
  NativeUnrTableBuildPrefixFlow NativeUnrTableBuildLinks NativeUnrTableArguments
  NativeUnrTableBuildProposition NativeUnrTableSorted NativeKernelLinearState
  NativeUnrTableInitialBuilder NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruthLiteral
  NativeUnrTableScaleText NativeUnrTableSubtractText NativeUnrTableSubtractReference
  NativeUnrTablePathStep NativeUnrTableAgreement.
From CppL Require NativeUnrBufferActive NativeUnrTableBuilder NativeKernelLinear
  NativeUnrTableStored NativeUnrTableFinishText Linear.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation retired := NativeUnrTableStable.retired.
Local Abbreviation past_cell := NativeUnrTableStable.past.

Lemma retired_release : forall a b s t, release b s = Some t ->
  past_cell a s -> past_cell a t.
Proof.
  intros a b [M n] t Pop [Early Gone]. unfold release in Pop. cbn [memory] in Pop.
  destruct M as [|[p cell] rest];[discriminate|].
  destruct (Nat.eqb b p);[|discriminate]. injection Pop as <-.
  split;[exact Early|]. intro Old. apply Gone. now right.
Qed.

(* This applies to the exceptional continuation offered by the first
   operation, independently of the actual choice of allocator result. *)
Lemma retired_trace : forall E current es final,
  client_trace E current es final -> forall a, retired a current -> retired a final.
Proof.
  intros * Run. induction Run as [x|x ev y trace z Plain Step Rest IH];[trivial|].
  intros a Gone. apply IH. specialize (Step 0).
  destruct x as [c K s|ex K s|];[destruct c| |discriminate];
    cbn [NativeUnrMachine.step NativeUnrMachine.perform] in Step;try unfold NativeUnrMachine.unwind in Step;
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
    unfold NativeUnrMachine.wrong in Step; inversion Step;subst;
    first [exact I|exact Gone|exact (conj (Nat.lt_lt_succ_r _ _ (proj1 Gone)) (proj2 Gone))|
      solve [eapply retired_release;[eassumption|exact Gone]]|idtac].
  - match goal with Put : assign _ _ _ _ = Some _ |- _ =>
      pose proof (NativeUnrBufferActive.assign_names _ _ _ _ _ Put) as Keys end.
    split;[exact (proj1 Gone)|]. cbn [memory]. rewrite Keys. exact (proj2 Gone).
  - destruct Gone as [Low Absent].
    split;[exact (Nat.lt_lt_succ_r _ _ Low)|].
    intros [Eq|Old];[exact (Nat.lt_neq _ _ Low (eq_sym Eq))|exact (Absent Old)].
Qed.

Lemma still_present : forall E x req k K M d (result : ending rv) a,
  passage E req x (ends k K (State M d) result) ->
  In a (map fst M) -> ~ retired a x.
Proof.
  intros * Path Here Gone. destruct (Path (turn E)) as (events & Run & _).
  pose proof (retired_trace _ _ _ _ Run _ Gone) as Missing.
  destruct result;exact (proj2 Missing Here).
Qed.

Definition initial_probe cmd M :=
  (exists a key k, cmd = Invoke 135 [RLoc (field a F_values_); RLoc (at_cell key)] k /\
    fetch M (field a F_values_) = Some (map_value NativeUnrTableStored.T_values [])) \/
  exists a k, cmd = Invoke 133 [RLoc (terms_member (at_cell a))] k /\
    fetch M (terms_member (at_cell a)) = Some (map_value NativeUnrTableStored.T_terms []).

From CppL Require NativeUnrTableBuildPrefixKey NativeUnrTableCache NativeKernelLinearValues.

Definition probe_at cmd M d :=
  initial_probe cmd M /\
  match cmd with
  | Invoke 135 [RLoc p;RLoc q] k =>
    exists a key w sign x term ty n f,
      p = field a F_values_ /\ q = at_cell key /\ d = S key /\ a < d /\
      NativeKernelLinearValues.key_fits (w,sign,x) /\ fetch M q = Some (enc_typed w sign x) /\
      k = NativeUnrTableCache.cache_resume
        (NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key)
        (NativeUnrTableBuildPrefixKey.prepared_exit n)
  | Invoke 133 [RLoc p] k =>
    forall g, exists done, k (RVal (VIter (stamped g p) 0)) = Invoke 134 [RLoc p] done
  | _ => False
  end.

Definition system_owner i first own a ret K M :=
  exists sigma h pc rows goal pl locals k J handler,
    let start := system_call pc rows goal pl locals k in let n := next (src own h) in
    first = at_host i sigma own h start J /\ n < a /\
    system_reply ret /\ (forall e, NativeCxxLogic.only_allocation e -> handler e = None) /\
    K = system_stack handler n k J /\ M = system_cells (memory (src own h)) n rows locals.

Definition lookup_context i a ret K M cl F L (keep : links -> list place -> Prop) :=
  let stack := Automatic a::K in let base := (a,cl)::M in
  exists k env places, error_source k /\ refusal_origin (actual i) a ret stack base F L k /\
    keep env places /\
    next_operand_after (actual i) a F L (system_exit (actual i) a ret stack base)
      (system_pass (actual i) a ret stack base env places).

Definition probe_frame_for (caller : nat -> (control -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop)
    (keep : nat -> NativeCxxLogic.heap -> links -> list place -> Prop)
    i St cmd F L d :=
  (exists a key resume w sign x ret K M cl,
    cmd = NativeUnrTableCache.cache_find a key resume /\ d = S key /\
    caller a ret K M /\
    NativeKernelLinearValues.key_fits (w,sign,x) /\ fetch L (at_cell key) = Some (enc_typed w sign x) /\
    lookup_context i a ret K M cl F L (keep a M) /\
    prepared_lookup a key L resume w sign x (actual i) F ret (Automatic a::K) ((a,cl)::M)
      (Nat.pred fuel_bound) St) \/
  exists a tick resume frames N ret K M cl ds limits G env places cont,
    let start := S (S (S tick)) in let p := terms_member (at_cell tick) in
    cmd = Invoke 133 [RLoc p] cont /\ d = S (S start) /\
    F = scale_stack start (impossible_result a tick) (impossible_frames tick resume frames) /\
    L = NativeUnrTableFinishText.building start 1 (factor_memory (S tick) 1 (impossible_heap N tick)) 0 [] 0 /\
    a < tick /\ caller a ret K M /\
    NativeKernelLinear.builder_at N a ds limits G fuel_bound St /\
    NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St /\
    builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 /\
    fetch ((a,cl)::M) (field a F_values_) = Some (map_value NativeUnrTableStored.T_values []) /\
    constraint_resume (actual i) a resume frames N ret (Automatic a::K) ((a,cl)::M) env places /\
    keep a M env places /\
    forall g, let value := RVal (VIter (stamped g p) 0) in
      exists done, cont value = Invoke 134 [RLoc p] done /\
        done value = NativeUnrTableFinishText.finish_ret start (at_cell tick) CNext.

Definition probe_frame i first own St cmd F L d :=
  exists bound, probe_frame_for (system_owner i first own) (fun a M => remaining_facts a M bound) i St cmd F L d.

Definition observed_frame i first own St :=
  exists events tau out cmd K M d,
    let site := at_host i tau own out cmd K in
    host_walk first events site /\ at_table site = true /\
    Client.client_at i site (tau,Running cmd K (State M d)) /\ probe_frame i first own St cmd K M d.

Definition first_member i first own n St caller keep :=
  exists events tau out cmd K M d,
    let site := at_host i tau own out cmd K in
    host_walk first events site /\ at_table site = true /\
    Client.client_at i site (tau,Running cmd K (State M d)) /\ probe_at cmd M d /\
    ~ past_cell (S n) (State M d) /\ probe_frame_for caller keep i St cmd K M d.

Lemma operation_member : forall i first own a ret K M St
  (caller : nat -> (control -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop)
  (P : nat -> NativeCxxLogic.heap -> links -> list place -> Prop) n entry,
  error_source entry -> with_origins entry i first own a ret K M St (P a M) ->
  In (S n) (map fst M) -> caller a ret K M -> first_member i first own n St caller P.
Proof.
  intros * Known [(events & picks & out & L & key & x & w & sign & frames & resume &
    Walk & Seen & Probe & Valid & Key & cl & (term & ty & level & f & ds & limits & G &
    Cont & Model & Value & TypeRead & Away & Back & Context) & _ & env & places & Remaining & Take & k & Which & Origin)|
    (events & picks & out & L & tick & frames & resume & Walk & Seen & ds & limits & G & cl &
     Built & Base & Links & EmptyCache & env & places & (Equal & Back & Forward) & Remaining)] Present Caller.
  - eexists events,picks,out,_,frames,L,(S key).
    split;[exact Walk|]. split;[reflexivity|]. split;[exact Seen|].
    split.
    { split;[left;exists a,key,resume;now split|].
      destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
      pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ Seen)) as Early.
      exists a,key,w,sign,x,term,ty,level,f.
      exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Early (conj Valid (conj Key Cont)))))). }
    split.
    2: { left. exists a,key,resume,w,sign,x,ret,K,M,cl.
         split;[reflexivity|]. split;[reflexivity|]. split;[exact Caller|]. split;[exact Valid|]. split;[exact Key|].
         split.
         { exists k,env,places. split;[destruct Which as [->|Paid];assumption|].
           exact (conj Origin (conj Remaining Take)). }
         exists term,ty,level,f,ds,limits,G.
         exact (conj Cont (conj Model (conj Value (conj TypeRead (conj Away (conj Back Context)))))). }
    destruct (Back (S key) (Thrown AllocationFailure) eq_refl) as (price & clock & answer & _ & _ & Exit).
    exact (still_present _ _ _ _ _ _ _ _ (S n) Exit (or_intror Present)).
  - destruct (impossible_scan (actual i) L tick a resume frames) as (intro0 & cont & Enter & Text & Empty & Query).
    set (c := impossible_call a resume).
    set (start := (picks,Running c frames (State L tick))).
    set (d := S (S (S tick))).
    set (N := NativeUnrTableFinishText.building d 1 (factor_memory (S tick) 1 (impossible_heap L tick)) 0 [] 0).
    set (F := scale_stack d (impossible_result a tick) (impossible_frames tick resume frames)).
    set (call := Invoke 133 [RLoc (terms_member (at_cell tick))] cont).
    destruct (client_progress i start [] (turn (actual i)) picks own out c frames L tick (fun _ => call)
      F (State N (S (S d))) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen
      (passage_join _ [] _ _ [] _ Enter (recording_cost _ _ _ _ Text)))
      as (pre & more & live & _ & _ & Tail & _ & View).
    exists (events ++ more),picks,live,call,F,N,(S (S d)).
    split;[exact (walks_together _ _ _ Walk _ _ Tail)|]. split;[reflexivity|]. split;[exact View|].
    split.
    { split;[right;exists tick,cont;now split|].
      intro g. destruct (Query g) as (done & Hit & _). now exists done. }
    split.
    2: { right. exists a,tick,resume,frames,L,ret,K,M,cl,ds,limits,G,env,places,cont.
         do 4 (split;[reflexivity|]).
         destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Built) as (fields & Obj).
         pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ Seen)) as Early.
         exact (conj Early (conj Caller (conj Built (conj Base (conj Links (conj EmptyCache
           (conj (conj Equal (conj Back Forward)) (conj Remaining Query)))))))). }
    intros [_ Gone]. apply (still_present _ _ _ _ _ _ _ _ (S n) (Back (S (S n)) AllocationFailure)
      (or_intror Present)).
    split;[exact (Nat.lt_succ_diag_r _)|]. intro Held. apply Gone. do 4 right. exact Held.
Qed.

Lemma builder_exit_before_load : forall i z k K M n rows locals d handler ret a cell result,
  reading i z -> system_reply ret ->
  (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  (forall e, result = Thrown e -> NativeCxxLogic.only_allocation e) ->
  before_load i z (ends k K (State M d) result)
    (ends (fun v => Leave (ret (CReturn v))) (Automatic a::system_stack handler n k K)
      (State ((a,cell)::system_cells M n rows locals) d) result).
Proof.
  intros * Read Reply Handler Only.
  pose proof (guard_exit_before_load i z k K M n rows locals d handler ret result Read Reply Handler Only)
    as Resume.
  destruct result as [v|e];cbn [ends] in Resume |- *.
  - eapply before_step;[exact Read|exact I|split;[reflexivity|intros;exact (conj I eq_refl)]|
      intro pick;cbn [NativeUnrMachine.step NativeUnrMachine.perform release memory next];
        rewrite Nat.eqb_refl;reflexivity|exact I|exact Resume].
  - eapply before_step;[exact Read|exact I|exact I|
      intro pick;cbn [NativeUnrMachine.step NativeUnrMachine.unwind release memory next];
        rewrite Nat.eqb_refl;reflexivity|exact I|exact Resume].
Qed.

Definition until_member i first x es z owner n :=
  exists prefix prior suffix tau h cmd K M d,
    let site := at_host i tau owner h cmd K in
    es = prefix ++ suffix /\ runs x prefix prior /\ runs prior suffix z /\
    on_client prior site /\ host_walk first prefix site /\ at_table site = true /\
    Client.client_at i site (tau,Running cmd K (State M d)) /\ probe_at cmd M d /\
    ~ past_cell (S n) (State M d).

Definition active_read i x es z sigma held mem j args k K :=
  let c := Invoke j args k in let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (src held mem)) in
  let M := memory (src held mem) in let n := next (src held mem) in
  guarded_at i first x es z held k K start M n j args \/
  (until_member i first x es z held n /\ observed_frame i first held Linear.empty /\
    exists pc rows goal pl locals, j = system_variant /\
      args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
      reached_declaration i first x es z held k K M n rows locals).

Lemma guard_or_after : forall i init, ready i -> owed i ->
  forall x es z tau own h place g J value l term,
  let p := at_host i tau own h (Load place g) J in
  let now := (tau,Running (Load place g) J (src own h)) in
  runs x es z -> on_client z p -> fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let M := memory (src held mem) in let n := next (src held mem) in
  let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (State M n)) in
  on_client x first -> past i init path start -> Client.observes i first start ->
  check_kept i (snd start) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  forall route rho owner out cfg, live_client cfg -> ~ retired (S n) cfg ->
  host_walk first route (physical i rho owner out cfg) ->
  Client.client_at i (physical i rho owner out cfg) (rho,cfg) ->
  (exists mid tail, es = route ++ tail /\ runs x route mid /\ runs mid tail z /\
    on_client mid (physical i rho owner out cfg)) \/
  (guard_copy i first start k K n es z /\
    exists after, route = es ++ after /\ after <> [] /\ host_walk p after (physical i rho owner out cfg)).
Proof.
  intros i init Ready Ow x es z tau own h place g J value l term p now Run End Read Hit
    path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
    rows locals c M n first start Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts
    route rho owner out cfg Alive Pending Walk At.
  destruct (client_cut _ _ _ Walk x es z Run Here) as [Done|(last & after & Eq & More & Last & Left & Right)].
  - now left.
  - right. assert (Same : last = p).
    { destruct Last as [s L], End as [t' E]. rewrite L in E. now injection E. }
    subst last. split.
    2: { exists after. now split. }
    destruct (client_interval_course i init Ready first es p Left path start Past View)
      as (pi & fs & node & Through & Observed).
    assert (Now : node = now) by exact (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ Observed).
    subst node. destruct (continued _ _ _ _ _ _ _ Ready Past (proj1 Through)) as [_ [plan Visit]].
    assert (Seen : Client.client_at i first start).
    { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
    pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
    destruct Seen as [_ [[A [Led _]] _]]. destruct (proj1 (proj2 Through) _ Led) as [B Led'].
    assert (Live : ~ retired (S n) (snd now)).
    { destruct (client_interval_course i init Ready p after _ Right plan now Visit Observed)
        as (plan' & events & next & [Next _] & Observe).
      pose proof (observed_live _ _ _ _ _ _ Alive At Observe) as Same. subst next.
      intro Gone. apply Pending.
      exact (NativeUnrTableStable.retired_along _ _ _ _ _ Next _ _ Ow Led' (or_intror Gone)). }
    exists tau,own,h,place,g,J,pi,fs.
    refine (conj End (conj Left (conj Through (conj Live _)))).
    exact (builder_before_copy i pi sigma k K M n pc pl goal ds limits G Fs P q f sp before rest v t
      Ow (ex_intro _ _ Led) Safe Low Context Limits Locals Origin Window Goal Valid Bound Facts
      tau place g J (src own h) value l term fs Through Live Read Hit).
Qed.

Lemma system_load : forall i init, ready i -> owed i -> fit (environment i) ->
  forall x es z tau own h place g J value l term,
  let p := at_host i tau own h (Load place g) J in
  let now := (tau,Running (Load place g) J (src own h)) in
  runs x es z -> on_client z p -> fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let args := [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] in
  let c := system_call pc rows goal pl locals k in
  let M := memory (src held mem) in let n := next (src held mem) in
  let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (State M n)) in
  on_client x first -> past i init path start -> Client.observes i first start ->
  check_kept i (snd start) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  in_system i x es z sigma held mem system_variant args k K \/
  exists fs mid suffix rho out d result,
    let final := response_point (actual i) rho held out k K result 0 in
    let source := (rho,ends k K (State M d) result) in
    es = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
    Client.client_at i final source /\ n < d /\ emitted_result ds limits G Fs P result.
Proof.
  intros i init Ready Ow Fit x es z tau own h place g J value l term p now Run End Read Hit
    path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
    rows locals args c M n first start Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts.
  assert (Seen : Client.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  assert (Short : forall route rho owner out cfg, live_client cfg -> scope_on n cfg ->
      host_walk first route (physical i rho owner out cfg) ->
      Client.client_at i (physical i rho owner out cfg) (rho,cfg) ->
      (exists mid tail, es = route ++ tail /\ runs x route mid /\ runs mid tail z /\
        on_client mid (physical i rho owner out cfg)) \/
      (guard_copy i first start k K n es z /\
        exists after, route = es ++ after /\ after <> [] /\ host_walk p after (physical i rho owner out cfg))).
  { intros * Alive Scope Walk At.
    refine (guard_or_after i init Ready Ow x es z tau own h place g J value l term Run End Read Hit
      path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
      Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts
      route rho owner out cfg Alive _ Walk At).
    destruct At as [_ [[A [Led _]] _]]. exact (not_past _ _ _ _ Ow Led Scope). }
  destruct (checked_system_body_by true i init path sigma held mem k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t Ready Ow Fit Past Seen Context Limits Locals Origin Window Goal Valid Bound Facts)
    as (handler & ret & policy & full & rho & out & d & result & Reply & Catch & _ & _ & At & _ & Late & Good & Branch).
  destruct Branch as [(route & [Walk Costs])|(route & rho0 & owner & out0 & F & pc0 & pl0 & ps & goal0 & facts & ret0 &
    addr & offset & count & fc & fl & N & clock & [Walk Costs] & At0 & ReadC & ReadS & ReadL & Owner & Store &
    Since & ReturnTo & (handler0 & Frames & Handles) & Inputs)].
  - set (cfg := ends (fun x => ret (CReturn x)) (system_stack handler n k K)
      (State (system_cells M n rows locals) d) result).
    assert (Edge : physical i rho held out cfg =
       response_point (actual i) rho held out (fun x => ret (CReturn x)) (system_stack handler n k K) result 0)
      by (destruct result;reflexivity).
    rewrite <- Edge in Walk,At.
    destruct (Short route rho held out cfg ltac:(destruct result;exact I)
      ltac:(destruct result;cbn [cfg ends scope_on system_stack NativeUnrBufferStack.automatics];now left)
      Walk At) as [(mid & tail & Split & Before & After & AtEntry)|Early].
    2: { left. left. destruct Early as [Guard (after & Cut & More & Right)]. split;[exact Guard|].
         exists p,after,rho,out,handler,ret,rows,locals,d.
         refine (conj End (conj More (conj Reply (conj Late _)))).
         split;[exists pc,goal,pl;now split|]. left. exists result.
         split;[exact Right|]. split;[exact At|]. intros tick needs rest' Eq.
         destruct Guard as (tau0 & own0 & h0 & q0 & f0 & J0 & pi0 & evs & [site0 Point0] & Before & _).
         destruct End as [site Point]. rewrite Point in Point0.
         assert (Same : p = at_host i tau0 own0 h0 (Load q0 f0) J0) by congruence.
         rewrite <- Same in Before.
         destruct Costs as [Index|Charged].
         { exact (indexed_load _ _ _ _ _ _ _ _ es tick needs rest' Seen Index
             ltac:(now rewrite Cut,Eq) tau own h place g J value l term Before Read Hit). }
         destruct (Charged (es ++ [Action Access]) tick needs rest'
           ltac:(rewrite Cut,Eq,<- app_assoc;reflexivity)) as [Helper|Copy].
         2: { exact (rejection_load _ _ _ _ _ _ Copy tau own h place g J value l term Before Read Hit). }
         exact (admission_load i held k K M n sigma mem pc pl goal sp
           (List.length before) (List.length Fs) q f (List.length G) Ow Fit Safe es tick needs
           Helper tau own h place g J value l term Before Read Hit). }
    right. assert (Request : reading i z) by (exists tau,own,h,place,g,J;exact End).
    destruct (guard_exit_before_load i z k K M n rows locals d handler ret result Request Reply Catch
      ltac:(intros e ->;exact Good) mid tail rho held out After AtEntry At)
      as (part & y & suffix & final & Cut & Body & Tail & There & Image).
    exists (route ++ part),y,suffix,rho,final,d,result.
    split;[now rewrite Split,Cut,app_assoc|].
    split;[exact (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Before Body)|].
    split;[exact Tail|]. destruct result;exact (conj There (conj Image (conj Late Good))).
  - subst owner N.
    set (cmd := launch_builder pc0 pl0 ps goal0 facts ret0).
    destruct (Short route rho0 held out0 (Running cmd F (State (system_cells M n rows locals) clock))
      I ltac:(rewrite Frames;cbn [scope_on system_stack NativeUnrBufferStack.automatics];now left)
      Walk At0) as [(mid & tail & Split & Before & After & AtEntry)|Early].
    2: { left. left. destruct Early as [Guard (after & Cut & More & Right)]. split;[exact Guard|].
         exists p,after,rho0,out0,handler0,ret0,rows,locals,clock.
         refine (conj End (conj More (conj ReturnTo (conj Since _)))).
         split;[exists pc,goal,pl;now split|]. right. exists pc0,pl0,ps,goal0,facts. subst F.
         split;[exact Right|]. split;[exact At0|].
         intros d0 needs rest' Eq.
         destruct Guard as (tau0 & own0 & h0 & q0 & f0 & J0 & pi0 & evs & [site0 Point0] & Before & _).
         destruct End as [site Point]. rewrite Point in Point0.
         assert (Same : p = at_host i tau0 own0 h0 (Load q0 f0) J0) by congruence.
         rewrite <- Same in Before.
         refine (admission_load i held k K M n sigma mem pc pl goal sp (List.length before) (List.length Fs)
           q f (List.length G) Ow Fit Safe es d0 needs _ tau own h place g J value l term Before Read Hit).
         apply (Costs (es ++ [Action Access]) d0 needs rest'). rewrite Cut,Eq,<- app_assoc. reflexivity. }
    left. right. exists pc,rows,goal,pl,locals. split;[reflexivity|]. split;[reflexivity|].
    exists route,mid,tail,rho0,out0,F,pc0,pl0,ps,goal0,facts,ret0,addr,offset,count,fc,fl,clock,handler0.
    exact (conj Split (conj Before (conj After (conj AtEntry (conj Walk (conj At0 (conj ReadC (conj ReadS
      (conj ReadL (conj Since (conj ReturnTo (conj Frames (conj Handles Inputs))))))))))))).
Qed.

Lemma member_read : forall i init, ready i -> owed i -> fit (environment i) ->
  forall x es z tau own h place g J value l term,
  let p := at_host i tau own h (Load place g) J in
  let now := (tau,Running (Load place g) J (src own h)) in
  runs x es z -> on_client z p -> fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let args := [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] in
  let c := system_call pc rows goal pl locals k in
  let M := memory (src held mem) in let n := next (src held mem) in
  let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (State M n)) in
  on_client x first -> past i init path start -> Client.observes i first start ->
  check_kept i (snd start) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  active_read i x es z sigma held mem system_variant args k K \/
  exists fs mid suffix rho out d result,
    let final := response_point (actual i) rho held out k K result 0 in
    let source := (rho,ends k K (State M d) result) in
    es = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
    Client.client_at i final source /\ n < d /\ emitted_result ds limits G Fs P result.
Proof.
  intros i init Ready Ow Fit x es z tau own h place g J value l term p now Run End Read Hit
    path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
    rows locals args c M n first start Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts.
  destruct (system_load i init Ready Ow Fit x es z tau own h place g J value l term Run End Read Hit
    path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
    Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts) as [[Guard|Decl]|Done].
  { left. left. destruct Guard as [Copy Tail]. split;[exact Copy|now left]. }
  2: { now right. }
  pose proof Decl as (pc' & rows' & goal' & pl' & locals' & _ & Args & Reached).
  unfold args in Args. injection Args as <- <- <- <- <-.
  destruct Reached as (fs & mid & tail & rho & out & F & pc0 & pl0 & ps & goal0 & facts & ret & addr & offset &
    count & fc & fl & clock & handler & Split & Before & After & Entry & Walk & At & ReadC & ReadS & ReadL &
    Since & ReturnTo & Frames & Handles & ds0 & lim0 & G0 & Fs0 & P0 & sp0 & before0 & rest0 & v0 & t0 &
    AtContext & AtLimits & Locals0 & Rows & Orig & Window0 & Goal0 & Size & Ok & Limit & Sizes & All).
  set (N := system_cells M n rows locals).
  set (cmd := launch_builder pc0 pl0 ps goal0 facts ret).
  set (site := at_host i rho held out cmd F).
  set (entry := (rho,Running cmd F (State N clock))).
  assert (Seen : Client.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (client_interval_course i init Ready first fs site Walk path start Past View)
    as (pi & steps & node & Through & Observed).
  assert (Eq : node = entry) by exact (observed_live i rho held out (Running cmd F (State N clock)) node I At Observed).
  subst node.
  destruct (continued _ _ _ _ _ _ _ Ready Past (proj1 Through)) as [_ [pi0 Reached0]].
  set (a := S (S (S (S clock)))).
  destruct (dispatch_with_source i init pi0 (turn (actual i)) rho held out ret F N clock
    pc0 pl0 ps goal0 facts addr offset count ds0 lim0 G0 sp0 before0 Fs0 rest0 v0 t0
    Ready Ow Fit Reached0 At AtContext AtLimits Locals0 ReadS Rows Orig Window0)
    as (Builder & Links & places & k0 & _ & h0 & Len & Points & Answer & Source & _ & _ & Start & route & Go).
  assert (Early : root goal0 < a).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Goal0 (running_below _ _ _ _ _ _ _ _ At)).
    unfold a. lia. }
  pose proof (fun j l R A B => proj2 (Points j l R A B)) as Found.
  set (cell := Cell 0 (NativeUnrTableBuilder.empty_builder pc0 pl0 addr offset count)).
  assert (Empty : fetch ((a,cell)::N) (field a F_values_) = Some (map_value NativeUnrTableStored.T_values [])).
  { unfold cell,fetch. cbn [root NativeCxxValue.member at_cell lookup]. now rewrite Nat.eqb_refl. }
  pose proof (guard_or_after i init Ready Ow x es z tau own h place g J value l term Run End Read Hit
    path sigma held mem k K pc pl goal ds limits G Fs P q f sp before rest v t
    Here Past View Safe Context Limits Locals Origin Window Goal Valid Bound Facts) as Cut.
  pose proof (walks_together _ _ _ Walk _ _ Go) as Initial.
  destruct (facts_with_origin i held ret F N a pc0 pl0 ps goal0 facts
    ds0 lim0 G0 Linear.empty Fs0 P0 cell (List.length places) Ow Fit Goal0 Early Size Ok Sizes All Builder Links Empty
    places 0 rho h0 k0 (S a) (Nat.le_refl _) Len Found (Nat.lt_succ_diag_r a) Answer Start k0 (or_introl eq_refl))
    as [(events & picks & finish & L & tick & result & Exit & AtEnd & Late & Only & cl & Cells)|Next].
  - subst L F.
    set (leave := fun v => Leave (ret (CReturn v))).
    set (frames := Automatic a::system_stack handler n k K).
    set (last := ends leave frames (State ((a,cl)::N) tick) result).
    assert (Edge : physical i picks held finish last =
        response_point (actual i) picks held finish leave frames result 0)
      by (destruct result;reflexivity).
    pose proof (walks_together _ _ _ Initial _ _ Exit) as Full.
    destruct (client_response_course i init path sigma held mem k K M n system_variant args
      ((fs ++ route) ++ events) picks finish leave frames ((a,cl)::N) tick result Ready Ow Fit Past Seen Full AtEnd)
      as (plan & pre & Path).
    pose proof (scoped_system i sigma held mem k K M n pc pl goal ds limits G Fs P q f sp before rest v t
      a ret handler plan pre picks cl tick result Ow Seen Context Limits Locals Origin Window Goal Valid Bound Facts
      ReturnTo Handles Path Only) as Good.
    assert (Live : ~ retired (S n) last).
    { destruct result;intros [_ Gone];apply Gone;right;now left. }
    destruct (Cut ((fs ++ route) ++ events) picks held finish last ltac:(destruct result;exact I) Live
      ltac:(rewrite Edge;exact Full) ltac:(rewrite Edge;exact AtEnd)) as
      [(y & rem & CutAt & First & Later & Arrived)|Guard].
    2: { left. left. split;[exact (proj1 Guard)|now right]. }
    right. assert (Request : reading i z) by (exists tau,own,h,place,g,J;exact End).
    destruct (builder_exit_before_load i z k K M n rows locals tick handler ret a cl result Request
      ReturnTo Handles ltac:(intros e ->;exact Only) y rem picks held finish Later Arrived
      ltac:(destruct result;exact AtEnd)) as (part & final & suffix & live & SplitAt & Body & Tail & There & Image).
    exists (((fs ++ route) ++ events) ++ part),final,suffix,picks,live,tick,result.
    split;[now rewrite CutAt,SplitAt,app_assoc|].
    split;[exact (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ First Body)|].
    split;[exact Tail|]. assert (Time : n < tick) by (unfold a in Late;lia).
    destruct result;exact (conj There (conj Image (conj Time Good))).
  - assert (Caller : system_owner i first held a ret F N).
    { exists sigma,mem,pc,rows,goal,pl,locals,k,K,handler.
      refine (conj eq_refl (conj _ (conj ReturnTo (conj Handles (conj Frames eq_refl))))).
      change (n < a). unfold a. lia. }
    destruct (operation_member _ _ _ _ _ _ _ _ (system_owner i first held)
      (fun b V => remaining_facts b V (List.length places)) n k0 Source
      Next (or_introl eq_refl) Caller)
      as (events & picks & finish & call & frames & L & tick & More & Table & ClientAt & Probe & Live & SavedFrame).
    pose proof (walks_together _ _ _ Initial _ _ More) as Full.
    destruct (Cut ((fs ++ route) ++ events) picks held finish (Running call frames (State L tick))
      I Live Full ClientAt) as [(y & rem & CutAt & First & Later & Arrived)|Guard].
    2: { left. left. split;[exact (proj1 Guard)|now right]. }
    left. right. split.
    2: { split;[|exact Decl]. exists ((fs ++ route) ++ events),picks,finish,call,frames,L,tick.
         exact (conj Full (conj Table (conj ClientAt (ex_intro _ (List.length places) SavedFrame)))). }
    exists ((fs ++ route) ++ events),y,rem,picks,finish,call,frames,L,tick.
    exact (conj CutAt (conj First (conj Later (conj Arrived (conj Full (conj Table (conj ClientAt (conj Probe Live)))))))).
Qed.

From CppL Require NativeObligations NativeUnrBufferUnwind NativeUnrOpaque.

(* The monitor's input places name exactly the arguments at the nested
   normalize invocation. Its environment, clock and source memory are
   the same as those of the running client. *)
Definition normalization_inputs (ctx : NativeObligations.call) im M n pc p pl :=
  let c := NativeObligations.Call
    (NativeObligations.machine ctx) (NativeObligations.low_byte_first ctx)
    (NativeObligations.depth ctx) (State M n)
    (NativeObligations.definitions ctx) (NativeObligations.revision ctx)
    (NativeObligations.model_context ctx) (NativeObligations.goal ctx)
    (NativeObligations.evidence ctx) (NativeObligations.limits ctx)
    (RLoc pc) (RLoc p) (RVal VUnit) (RLoc pl) in
  Check c im.

Lemma normalization_projection : forall i M p v,
  fetch M p = Some v -> D.local_value i v ->
  forall q w tail, root q = root p ->
    NativeCxxValue.path q = NativeCxxValue.path p ++ tail ->
    fetch M q = Some w -> D.local_value i w.
Proof.
  intros * Get Local q w tail Root Steps Read.
  unfold fetch in Get,Read. rewrite Root in Read.
  destruct (lookup (root p) M) as [cl|];[|discriminate].
  destruct (current p cl);[|discriminate]. destruct (current q cl);[|discriminate].
  rewrite Steps,NativeCxxLogic.path_get_app,Get in Read.
  exact (D.local_get _ _ _ _ Read Local).
Qed.

Lemma monitor_heap : forall ctx im M n pc p pl,
  let i := normalization_inputs ctx im M n pc p pl in
  NativeCxxLogic.below n M ->
  (forall arg, In arg [pc;p;pl] -> exists v, fetch M arg = Some v /\ D.local_value i v) ->
  D.local_heap i M.
Proof.
  intros * Below Inputs. split.
  - intros a c Here Fresh.
    change (Nat.leb n a = true) in Fresh. apply Nat.leb_le in Fresh.
    assert (Found : exists other, lookup a M = Some other).
    { clear - Here. induction M as [|[b d] ms IH];[contradiction|].
      cbn [lookup]. destruct (Nat.eqb_spec a b) as [->|Diff];[eexists;reflexivity|].
      destruct Here as [Eq|Inside];[congruence|now apply IH]. }
    destruct Found as (other & Get). exfalso. exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ Fresh (Below _ _ Get))).
  - intros q w (base & tail & [At|At] & Root & Steps) Read.
    all: change (fetch M q = Some w) in Read.
    all: cbn [i normalization_inputs arguments] in At;
      destruct At as [Eq|[Eq|[Eq|[Eq|[]]]]];try discriminate;injection Eq as <-.
    all: match type of Root with
    | _ = root ?q0 => destruct (Inputs q0 ltac:(now simpl;auto)) as (value & Found & Valid);
      exact (normalization_projection _ _ _ _ Found Valid _ _ _ Root Steps Read)
    end.
Qed.

Lemma normalization_entry : forall ctx im M n pc p pl ds rev term limits,
  let i := normalization_inputs ctx im M n pc p pl in
  NativeCxxLogic.below n M ->
  fetch M pc = Some (enc_context ds rev) ->
  fetch M p = Some (enc_of_term term) ->
  fetch M pl = Some (enc_limits limits) ->
  D.retained_at_in true false false false i (D.captured_lambda_at_in true false false i)
    (Running (Invoke 334 [RLoc pc;RLoc p;RLoc pl] Return) [] (State M n)).
Proof.
  intros * Below Context Term Limit. split.
  - split.
    + repeat apply Forall_cons;[| | |constructor].
      all: right;unfold NativeUnrBufferUnwind.under_argument.
      * exists pc,[]. split;[left;now left|now rewrite app_nil_r].
      * exists p,[]. split;[left;right;now left|now rewrite app_nil_r].
      * exists pl,[]. split;[left;right;right;right;now left|now rewrite app_nil_r].
    + split.
      * left. intros _ _ _. vm_compute. reflexivity.
      * intros r Local _. exact Local.
  - split;[apply Nat.le_refl|]. split;[|constructor].
    refine (monitor_heap ctx im M n pc p pl Below _). intros arg [<-|[<-|[<-|[]]]].
    + exists (enc_context ds rev). exact (conj Context (D.context i _ _)).
    + exists (enc_of_term term). split;[exact Term|].
      unfold enc_of_term,enc_term. apply NativeUnrOpaque.every_obj;[reflexivity|].
      constructor;[apply D.local_terms|constructor].
    + exists (enc_limits limits). exact (conj Limit (D.local_limits i _)).
Qed.

From CppL Require Import NativeUnrTableBuildPrefix NativeCxxSyntax NativeUnrTableRegistrationConstrain.
Import BodySteps.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Lemma normalization_scope : forall E M n a term k K ds limits G r St t,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term t) ->
  exists pc pl rev next,
    fetch M pc = Some (enc_context ds rev) /\ context_fits ds /\
    fetch M pl = Some (enc_limits limits) /\ limits_at M (RLoc pl) limits /\
    passage E [] (Running (Invoke 438 [RLoc (at_cell a);RLoc term] k) K (State M n))
      (Running (Invoke 334 [RLoc pc;RLoc term;RLoc pl] next) (Caller k::K) (State M n)) /\
    forall d r, (match r with Normal v => normal_reply ds limits t v | Thrown e => NativeCxxLogic.only_allocation e end) ->
      passage E [] (ends next (Caller k::K) (State M d) r) (ends k K (State M d) r).
Proof.
  intros * (g & b & pc & pl & lv & rev & q & first & ty & front & tail &
    Look & Obj & Pc & Ctx & Fits & Pl & Limit & Size & _) Read.
  exists pc,pl,rev. eexists. split;[exact Ctx|]. split;[exact Fits|]. split;[exact Limit|].
  split;[now split|]. split. destruct Obj as (hints & vt & xt & dt & rt & _ & -> & _).
  nested_call; expose_source.
  eapply pass_peek;[exact Read|reflexivity|expose_source].
  eapply pass_peek with (v:=VRef pc);
    [unfold fetch;cbn [memory root NativeCxxValue.member at_cell];rewrite Look;reflexivity|reflexivity|expose_source].
  eapply pass_peek with (v:=VRef pl);
    [unfold fetch;cbn [memory root NativeCxxValue.member at_cell];rewrite Look;reflexivity|reflexivity|expose_source].
  apply resting.
  intros d [v|e] Good.
  - destruct Good as [(x & -> & _)|(err & -> & _)].
    all: cbn [ends]; expose_source; step_control; apply resting.
  - refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting].
Qed.

From CppL Require NativeKernelCheckRefinement.
Lemma monitored_return : forall i monitor, stepping i = stepping monitor ->
  forall x es z tau own h q f J value l t sigma owner storage k K M n j args P X,
  let here := at_host i tau own h (Load q f) J in
  let cmd := Invoke j args k in let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) -> runs x es z ->
  on_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) ->
  on_client x first -> Client.client_at i first (sigma,Running cmd K (State M n)) ->
  NativeUnrBufferReview.client_number j = true -> D.away_in true false false j ->
  Forall (D.local_rv monitor) args -> next (store_at monitor) <= n -> D.local_heap monitor M ->
  NativeCxxLogic.pure
    (kernel (NativeUnrRun.choosing_as (replying (environment i) (actual_pi i))) j args) M n P X ->
  exists events rho out d result mid tail,
    let target := (rho,ends k K (State M d) result) in
    let final := response_point (actual i) rho owner out k K result 0 in
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    on_client mid final /\ host_walk first events final /\ Client.client_at i final target /\
    n <= d /\ match result with Normal v => P v | Thrown e => X e end.
Proof.
  intros i monitor SameStep. intros * Ow Fit Run [label End] Read Hit Begin At Code Allowed Inputs Clock Heap Pure.
  destruct (pure_client_by true i sigma owner storage k K M n j args P X Ow Fit At Code Pure)
    as (events & rho & out & d & result & [Walk (Local & body & Cut & Trace)] & [Source _] &
      Seen & _ & Later & Good).
  destruct (client_cut _ _ _ Walk x es z Run Begin)
    as [(mid & tail & Split & Prefix & Suffix & Arrived)|
        (pt & after & Split & More & [site Past] & Left & Right)].
  - exists events,rho,out,d,result,mid,tail.
    exact (conj Split (conj Prefix (conj Suffix (conj Arrived
      (conj Walk (conj Seen (conj Later Good))))))).
  - exfalso. rewrite End in Past. assert (Same : pt = here) by congruence. subst pt.
    destruct after as [|e after];[contradiction|]. rewrite Split in Local,Source,Cut.
    exact (helper_load_in i monitor SameStep sigma owner storage k K M n j args es e after rho d result
      Ow Fit At Allowed Inputs Clock Heap Local Source body Cut Trace _ _ _ _ _ _ _ _ _ Left Read Hit).
Qed.

Lemma normalization_return : forall ctx im x es z tau own h q f J value l t
    sigma owner storage k K M n pc p pl ds rev term limits,
  let i := Check ctx im in let here := at_host i tau own h (Load q f) J in
  let cmd := Invoke 334 [RLoc pc;RLoc p;RLoc pl] k in
  let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) -> runs x es z ->
  on_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) ->
  on_client x first -> Client.client_at i first (sigma,Running cmd K (State M n)) ->
  fetch M pc = Some (enc_context ds rev) -> context_fits ds ->
  fetch M p = Some (enc_of_term term) -> NativeKernelTrees.term_fits term ->
  fetch M pl = Some (enc_limits limits) -> limits_at M (RLoc pl) limits ->
  exists events rho out d result mid tail,
    let target := (rho,ends k K (State M d) result) in
    let final := response_point (actual i) rho owner out k K result 0 in
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    on_client mid final /\ host_walk first events final /\ Client.client_at i final target /\
    n <= d /\ match result with
    | Normal v => normal_reply ds limits term v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Fit Run End Read Hit Begin At Context Fits Term Size Limit Valid.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeKernelCheckRefinement.normalizer
    (NativeUnrRun.choosing_as (replying (environment i) (actual_pi i)))
    (RLoc pc) (RLoc p) (RLoc pl) ds term limits M n Low
    (conj Fits (ex_intro _ rev Context)) Term Size Valid) as Pure.
  destruct (normalization_entry ctx im M n pc p pl ds rev term limits Low Context Term Limit)
    as [[Inputs _] [Clock [Heap _]]].
  refine (monitored_return i (normalization_inputs ctx im M n pc p pl) eq_refl
    x es z tau own h q f J value l t sigma owner storage k K M n 334 [RLoc pc;RLoc p;RLoc pl] _ _
    Ow Fit Run End Read Hit Begin At ltac:(vm_compute;reflexivity) _ Inputs Clock Heap Pure).
  intros _ _ _. vm_compute. reflexivity.
Qed.

From CppL Require NativeKernelLinearValue NativeKernelPolynomial.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableArguments.

Lemma local_integer_type : forall i w sign,
  D.local_value i (type_value w sign).
Proof.
  intros *. unfold type_value,enc_int.
  apply NativeUnrOpaque.every_obj;[reflexivity|].
  constructor;[apply NativeUnrOpaque.every_leaf;[reflexivity|exact I]|].
  constructor;[apply NativeUnrOpaque.every_leaf;[reflexivity|exact I]|constructor].
Qed.

Lemma polynomial_return : forall ctx im x es z tau own h q f J value l t
    sigma owner storage k K M n pc a g pl ds rev term limits w sign,
  let i := Check ctx im in let here := at_host i tau own h (Load q f) J in
  let p := extend g (at_cell a) PSome in
  let cmd := Invoke 310 (polynomial_args a g w sign pl) k in
  let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) -> runs x es z ->
  on_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) ->
  on_client x first -> Client.client_at i first (sigma,Running cmd K (State M n)) ->
  fetch M pc = Some (enc_context ds rev) ->
  fetch M p = Some (enc_of_term term) -> NativeKernelTrees.term_fits term ->
  fetch M pl = Some (enc_limits limits) -> limits_at M (RLoc pl) limits -> fits_width w ->
  exists events rho out d result mid tail,
    let target := (rho,ends k K (State M d) result) in
    let final := response_point (actual i) rho owner out k K result 0 in
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    on_client mid final /\ host_walk first events final /\ Client.client_at i final target /\
    n <= d /\ polynomial_reply w sign term result.
Proof.
  intros * Ow Fit Run End Read Hit Begin At Context Term Size Limit Valid Width.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeKernelLinearValue.polynomial_at NativeKernelPolynomial.polynomial_refines_proof
    (NativeUnrRun.choosing_as (replying (environment i) (actual_pi i)))
    (RLoc p) (RVal (type_value w sign)) pl term w sign limits M n
    Low Term Size eq_refl Width (proj1 Valid) Limit) as Pure.
  destruct (normalization_entry ctx im M n pc p pl ds rev term limits Low Context Term Limit)
    as [[Inputs _] [Clock [Heap _]]].
  refine (monitored_return i (normalization_inputs ctx im M n pc p pl) eq_refl
    x es z tau own h q f J value l t sigma owner storage k K M n 310 (polynomial_args a g w sign pl) _ _
    Ow Fit Run End Read Hit Begin At ltac:(vm_compute;reflexivity) _ _ Clock Heap Pure).
  - intros _ _ _. vm_compute. reflexivity.
  - inversion Inputs as [|? ? _ Rest];subst. inversion Rest as [|? ? First Last];subst.
    constructor;[exact First|]. constructor;[|exact Last].
    apply local_integer_type.
Qed.

From CppL Require NativeKernelRing NativeUnrTableBuildRead NativeUnrTableBuildBounded.

Lemma scalar_return : forall ctx im x es z tau own h q f J value l t
    sigma owner storage k K M n ty w sign scalar,
  let i := Check ctx im in let here := at_host i tau own h (Load q f) J in
  let args := NativeUnrTableBuildBounded.centered_args ty scalar in
  let cmd := Invoke 308 args k in let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) -> runs x es z ->
  on_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) ->
  on_client x first -> Client.client_at i first (sigma,Running cmd K (State M n)) ->
  fetch M ty = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true -> fits_wide scalar ->
  exists events rho out d result mid tail,
    let target := (rho,ends k K (State M d) result) in
    let final := response_point (actual i) rho owner out k K result 0 in
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    on_client mid final /\ host_walk first events final /\ Client.client_at i final target /\
    n <= d /\ NativeUnrTableBuildRead.scalar_reply false w sign scalar result.
Proof.
  intros * Ow Fit Run End Read Hit Begin At TypeAt Width Wide.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeKernelRing.value_of_spec
    (NativeUnrRun.choosing_as (replying (environment i) (actual_pi i)))
    (RLoc ty) (RVal (V_wide scalar)) w sign scalar M n Low TypeAt eq_refl Width
    (NativeKernelLinearValues.int_ty_ok_width _ _ Width) Wide) as Pure.
  refine (monitored_return i (normalization_inputs ctx im M n ty ty ty) eq_refl
    x es z tau own h q f J value l t sigma owner storage k K M n 308 args _ _
    Ow Fit Run End Read Hit Begin At ltac:(vm_compute;reflexivity) _ _ (Nat.le_refl n) _ Pure).
  - intros _ _ _. vm_compute. reflexivity.
  - constructor.
    + right. unfold NativeUnrBufferUnwind.under_argument.
      exists ty,[]. split;[left;now left|now rewrite app_nil_r].
    + constructor;[apply NativeUnrOpaque.every_leaf;[reflexivity|exact I]|constructor].
  - refine (monitor_heap ctx im M n ty ty ty Low _).
    intros arg [<-|[<-|[<-|[]]]]. all: exists (type_value w sign);split;[exact TypeAt|apply local_integer_type].
Qed.
