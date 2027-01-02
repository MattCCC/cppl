(* A certificate may call the coefficient maps.  Check local values
   through those marked calls on the actual source path, keeping the
   public continuation outside the certificate activation. *)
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
From CppL Require NativeUnrBufferVisible NativeUnrBufferDefinitions.
Module D := NativeUnrDefinitionLoads.
Module Route := NativeUnrTableRouting.
Module Posted := NativeUnrTablePosted.
Module Client := NativeUnrBufferEndpoint.
Module Endpoint := NativeUnrTableEndpoint.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past i init pi := (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Local Abbreviation closure i := (D.captured_lambda_at_in true false false i).
Local Abbreviation kept i := (D.retained_at_in true false false false i (closure i)).

Section Marked.
Context {coverage : D.object_policy}.
Lemma coefficient_entry : forall i j args, D.away_in true false false j ->
  Forall (D.local_rv i) args ->
  D.scoped_in true false false false i (closure i) (entered captured j args).
Proof.
  intros * Allowed Inputs.
  rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, NativeUnrSource.function_body, NativeUnrSource.function_program.
  destruct (NativeUnrMarks.mark_at _ _) as [mk|] eqn:Is.
  - exact (D.buffer_member_in true false false false i _ _ _ Inputs Return (fun _ H => H)).
  - destruct (NativeUnrMarks.table_at _ _) as [u|] eqn:Use.
    + exact (D.coefficient_member true false false false i _ _ _ Inputs Return (fun _ H => H)).
    + destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
      exact (D.function_at_in true false false false i _ _ _
        (D.caller_types_in true false false _ _ (Allowed eq_refl Use Is) Found) Inputs Return (fun _ H => H)).
Qed.

Lemma coefficient_course : forall i pi d fs z,
  via i pi d fs z -> kept i (snd d) -> kept i (snd z).
Proof.
  intros * Run. induction Run as [x|x e y trace u Step _ IH]; [trivial|].
  intros Prev. apply IH. unfold on,stepping,pace in Step.
  match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
  injection Step as <- <-.
  refine (D.preserved_in true false false false _ _ _ _ _ _ _ eq_refl Prev _ One).
  destruct (snd x) as [c K s| |];[|exact I|exact I]. destruct c;try exact I.
  - destruct Prev as [[Values [[Allowed|[On _]] _]] _];[|discriminate].
    exact (conj eq_refl (conj (fun _ => eq_refl) (coefficient_entry i _ _ Allowed Values))).
  - exact (D.applied_in true false false false i _ _ (proj1 (proj1 Prev)) (proj1 (proj2 (proj1 Prev)))).
Qed.
End Marked.

Lemma loaded_value : forall i init pi tau q f K s,
  NativeUnrBufferDefinitions.checking i -> owed i -> past i init pi (tau,Running (Load q f) K s) ->
  NativeUnrBufferVisible.visible i q /\
  forall raw, fetch (memory s) q = Some raw -> @D.local_value D.AllValues i raw.
Proof.
  intros * Check Ow Past.
  destruct (@D.check_inputs D.AllValues i Check Ow) as [Bound Inputs].
  set (closure0 := @D.captured_lambda_at_in D.AllValues true false false i).
  assert (Allowed : @D.permitted_call_in D.AllValues true false false false i (symbol i) (arguments i)).
  { left. intros _ _ _. destruct i;try contradiction;reflexivity. }
  pose proof (@D.launch_with D.AllValues true false false false i closure0 Bound Inputs Allowed) as Entry.
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Past) as [events Path].
  destruct (@coefficient_course D.AllValues i _ _ _ _ Path Entry) as [[Seen _] [_ [Heap _]]].
  split;[exact Seen|]. intros raw Read.
  exact (@D.get_local D.AllValues _ _ _ _ Heap Seen Read).
Qed.

Theorem loaded_place_visible : forall i init pi tau q f K s,
  NativeUnrBufferDefinitions.checking i -> owed i -> past i init pi (tau,Running (Load q f) K s) ->
  NativeUnrBufferVisible.visible i q.
Proof. intros * C O P. exact (proj1 (loaded_value _ _ _ _ _ _ _ _ C O P)). Qed.

(* Join the policies actually selected by each physical step on the
   counts it consumed. Earlier requests already have a dispatch proof. *)
Lemma route_course : forall i init n, ready i -> earlier i init n ->
  forall x es y, runs x es y ->
  forall pre pi d, runs (Route.initial i init) pre x ->
  List.length pre + List.length es <= n -> past i init pi d -> Posted.observes i (snd x) d ->
  exists policy fs z, through_call i d policy fs z /\ Posted.observes i (snd y) z.
Proof.
  intros * Ready Earlier x es y Run.
  induction Run as [x|[r v] e [t w] fs y Step Tail IH]; intros pre pi d Prefix Len Past View.
  - exists pi,[],d. split;[|exact View]. apply keep_course;[constructor|].
    exact (proj2 (call_paces i init Ready pi) d Past).
  - cbn [List.length] in Len.
    pose proof (Earlier pi pre r v d ltac:(lia) Prefix Past View) as Can.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step Can)
      as (events & d' & Path & Next & _).
    destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [_ [rho Moved]].
    destruct (IH _ _ _ (one_more _ _ _ _ _ Prefix Step)
      ltac:(rewrite length_app;cbn [List.length];lia) Moved Next)
      as (plan & tail & z & [Rest _] & Seen).
    destruct (continued _ _ _ _ _ _ _ Ready Moved Rest) as [_ [theta Finish]].
    pose proof (proj2 (call_paces i init Ready theta) z Finish) as Safe.
    set (policy := fun j => if j <? count d' then Posted.policy v j else plan j).
    exists policy,(events ++ tail),z. split;[|exact Seen]. apply keep_course;[|exact Safe].
    eapply course_app.
    + apply (proj2 (proj2 (course_interval _ _ _ _ _ Path
        (proj2 (call_paces i init Ready rho) d' Moved)))).
      intros j Bound. unfold policy. destruct (Nat.ltb_spec j (count d'));[reflexivity|lia].
    + apply (proj2 (proj2 (course_interval _ _ _ _ _ Rest Safe))).
      intros j Bound. unfold policy. destruct (Nat.ltb_spec j (count d'));[lia|reflexivity].
Qed.

(* Inspect the same command with the caller stack removed, for both
   a Load and the creation of a new automatic. *)
Lemma coefficient_frame : forall i pi k K pre d rest z,
  via i pi d (pre ++ rest) z -> ~ lost z -> rest <> [] -> kept i (snd d) ->
  forall tau c J s, via i pi (under_caller k K d) pre (tau,Running c J s) ->
    exists F, kept i (Running c F s).
Proof.
  intros i pi k K pre. induction pre as [|e pre IH];intros d rest z Full Live More Safe tau cmd J s Run.
  - destruct d as [picks [c F u| |]].
    + inversion Run;subst. cbn [under_caller NativeUnrTableStack.suspend fst snd] in *.
      exists F. exact Safe.
    + inversion Run.
    + destruct rest;[contradiction|]. inversion Full as [|? ? ? ? ? One _]. discriminate One.
  - inversion Full as [|? ev y ? ? First Tail]; subst.
    assert (One : via i pi d [e] y) by (econstructor;[exact First|constructor]).
    destruct (suspend_course _ _ _ _ _ One (proj1 (course_interval _ _ _ _ _ Tail Live)) k K)
      as [Start _].
    inversion Start as [|? ev next ? ? Step Done]; subst. inversion Done; subst.
    inversion Run as [|? ev next ? ? Actual Later]; subst.
    rewrite Step in Actual. injection Actual as <-.
    exact (IH _ _ _ Tail Live More (coefficient_course _ _ _ _ _ One Safe) _ _ _ _ Later).
Qed.

Lemma coefficient_prefix : forall i pi k K pre d rest z,
  via i pi d (pre ++ rest) z -> ~ lost z -> rest <> [] -> kept i (snd d) ->
  forall tau q f J s, via i pi (under_caller k K d) pre (tau,Running (Load q f) J s) ->
  forall v l x, fetch (memory s) q = Some v ->
    Route.expression_load q v = Some (l,x) -> False.
Proof.
  intros * Full Live More Safe. intros * Run. intros * Read Hit.
  destruct (coefficient_frame _ _ _ _ _ _ _ _ Full Live More Safe _ _ _ _ Run)
    as (F & [Visible _] & _ & Heap & _).
  exact (D.no_expression _ _ _ _ _ (D.get_local _ _ _ _ Heap Visible Read) Hit).
Qed.

(* A marked call can borrow the client. Keep its saved frames through
   a buffer method, table dispatch and a return with pending turns. *)
Definition has_slot a (p : Client.point) :=
  match snd (snd p) with
  | PRunning _ K _ _ | PUnwound _ K _ _ => In (Automatic a) K
  | PInside m _ => In (Automatic a) (p_frames m)
  | PStopped _ => True
  end.
Definition client_releasing a (p : Client.point) :=
  match snd (snd p) with
  | PRunning (Leave _) (Automatic b::_) _ _ | PUnwound _ (Automatic b::_) _ _ => a = b
  | _ => False
  end.

Lemma client_slot : forall a p e q, Client.stepP p = Some (e,q) ->
  has_slot a p -> has_slot a q \/ client_releasing a p.
Proof.
  intros a [E [tau cfg]] e q Step Held.
  unfold Client.stepP,Client.advance,ppace in Step. cbn [snd fst] in Step.
  destruct (pstep _ _ _ _ _ _ _ cfg) as [[j y]|] eqn:One; [|discriminate].
  injection Step as _ <-. unfold has_slot,client_releasing in *. cbn [snd] in *.
  destruct cfg as [c K own h|err K own h|m x|];[destruct c| | |discriminate].
  all: cbn [pstep pperform] in One;try unfold punwind in One;try unfold pleave in One.
  all: repeat lazymatch type of One with
    | context [match ?r with _ => _ end] => destruct r
    end;try discriminate;inversion One;subst;try (left;exact I);try (left;exact Held);
      try (left;right;exact Held).
  all: cbn [In] in Held; try contradiction.
  all: try solve [lazymatch type of Held with _ \/ _ =>
    destruct Held as [Eq|Old];[try discriminate;right;now injection Eq|left;first [exact Old|right;exact Old]] end].
  all: try solve [match goal with |- context [inside _ ?y] => destruct y;try (left;exact Held) end;
      destruct o;left;first [exact I|exact Held]].
Qed.

Definition segment_slot a x :=
  match x with
  | AtSite _ p | AtClient _ p => has_slot a p
  | AtText _ wait _ _ => In (Automatic a) (p_frames (saved_call wait))
  end.
Definition segment_release a x :=
  match x with AtClient _ p => client_releasing a p | _ => False end.

Lemma dispatch_slot : forall a s p w x, dispatch_site s p = Some (w,x) ->
  has_slot a p -> In (Automatic a) (p_frames (saved_call w)).
Proof.
  intros a s [E [tau cfg]] w x Launch Held.
  unfold has_slot in Held. cbn [snd] in Held.
  unfold dispatch_site in Launch. cbn [snd] in Launch.
  repeat lazymatch type of Launch with
  | (match ?q with _ => _ end = _) => destruct q
  | (None = Some _) => discriminate Launch
  end.
  all: try unfold iterator_site in Launch;try unfold insert_site in Launch;
    try unfold query_site in Launch;try unfold term_site in Launch;
    cbn [snd] in Launch;repeat lazymatch type of Launch with
    | (match ?q with _ => _ end = _) => destruct q
    | (None = Some _) => discriminate Launch
    end.
  all: injection Launch as <- _;exact Held.
Qed.

Lemma segment_preserved : forall a x e y, segment_step x = Some (e,y) ->
  segment_slot a x -> segment_slot a y.
Proof.
  intros a [s p|E w ctx st|s p] e y Step Held;[| |discriminate].
  - unfold segment_step,launch_site in Step.
    destruct (dispatch_site s p) as [[wait code]|] eqn:Selected;[|discriminate].
    match type of Step with context [NativeUnrTableMachine.tstep ?r ?f ?q] =>
      destruct (NativeUnrTableMachine.tstep r f q) as [[ev dest]|];[|discriminate] end.
    destruct (context_at s wait), (NativeUnrTableQuestions.table_clock dest); try discriminate.
    injection Step as _ <-. exact (dispatch_slot _ _ _ _ _ Selected Held).
  - unfold segment_step in Step. destruct (table_step E ctx st) as [[ev z]|];[|discriminate].
    injection Step as _ <-. unfold deliver.
    destruct (receive E w z) as [[site back]|] eqn:Return;[|exact Held].
    destruct z as [n tau code|];[|discriminate].
    destruct code as [| |result];try discriminate.
    destruct result;try discriminate.
    all: cbn [receive receive_site] in Return;unfold resume_site in Return;
      match type of Return with context [read_end ?r ?f ?q] =>
        destruct (read_end r f q) as [[[saved res] digits]|];[|discriminate] end;
      injection Return as _ <-;destruct res;exact Held.
Qed.

Lemma loan_slot : forall a x e y, loan_step x = Some (e,y) ->
  segment_slot a (snd x) -> segment_slot a (snd y) \/ segment_release a (snd x).
Proof.
  intros a [b x] e y Step Held.
  destruct x as [s p|E w ctx st|s p];pose proof Step as Original;unfold loan_step in Step.
  3: destruct (at_table p) eqn:Table.
  1-3: unfold NativeUnrTableLoan.forward in Step;
    match type of Step with context [segment_step ?q] =>
      destruct (segment_step q) as [[ev t]|] eqn:Move;[|discriminate] end;
    injection Step as _ <-;left;exact (segment_preserved _ _ _ _ Move Held).
  destruct y as [b' q].
  destruct (Endpoint.outside_move _ _ _ _ _ _ Table Original) as (site & back & -> & Move).
  exact (client_slot a _ _ _ Move Held).
Qed.

Definition active_segment (x : Route.point) := snd (Endpoint.active (fst (snd x))).
Lemma route_slot : forall a x e y, Route.stepP x = Some (e,y) ->
  segment_slot a (active_segment x) ->
  segment_slot a (active_segment y) \/ segment_release a (active_segment x).
Proof.
  intros a [r v] e [t w] Step Held.
  destruct (Route.picked _ _ _ _ _ Step) as (u & Pick & Next).
  pose proof (Route.loan_transition _ _ _ Next) as Move.
  unfold Route.select in Pick. destruct (Route.calling v) as [p|] eqn:Call.
  - destruct (Route.locate (fst r) p) as [site|] eqn:Look;[|discriminate]. injection Pick as <-.
    destruct (Route.called _ _ Call) as (b & s & c & rs & pi & -> & _).
    exact (loan_slot a _ _ _ Move Held).
  - injection Pick as <-. exact (loan_slot a _ _ _ Move Held).
Qed.

Lemma slot_in_run : forall a x es y, runs x es y -> segment_slot a (active_segment x) ->
  segment_slot a (active_segment y) \/
  exists pre z e rest, es = pre ++ e :: rest /\ runs x pre z /\ runs z (e :: rest) y /\
    segment_release a (active_segment z).
Proof.
  intros * Run. induction Run as [x|x e y trace u Step Tail IH];intro Held;[now left|].
  destruct (route_slot _ _ _ _ Step Held) as [Next|Released].
  - destruct (IH Next) as [Final|(pre & z & j & rest & -> & Before & After & At)].
    + now left.
    + right. exists (e::pre),z,j,rest. split;[reflexivity|]. split;[|exact (conj After At)].
      econstructor;eassumption.
  - right. exists [],x,e,trace. split;[reflexivity|]. split;[constructor|]. split;[|exact Released].
    econstructor;eassumption.
Qed.

Local Abbreviation physical i tau own h x :=
  ((actual i,(tau,replay own h x)) : Client.point).
Local Abbreviation on_client y p :=
  (exists s, snd (Endpoint.active (fst (snd y))) = AtClient s p).
Local Abbreviation autos := NativeUnrBufferStack.automatics.

Definition releasing a x :=
  match x with
  | Running (Leave _) (Automatic b::_) _ | Unwound _ (Automatic b::_) _ => a = b
  | _ => False
  end.
Definition holding a x :=
  match x with Running _ K _ | Unwound _ K _ => In (Automatic a) K | _ => False end.

Lemma at_release : forall i x a d, Posted.observes i (snd x) d ->
  segment_release a (active_segment x) ->
  releasing a (snd d) /\
  exists held mem, on_client x (physical i (fst d) held mem (snd d)) /\
    Client.client_at i (physical i (fst d) held mem (snd d)) d.
Proof.
  intros i [r [[[arm [site p|E w ctx st|site p]] old events policy] [|n]]] a [tau cfg] View At;
    try contradiction.
  2: { destruct View as [_ (E & sigma & own & h & cmd & K & bits & Eq & _)].
       subst p. exact (False_rect _ At). }
  destruct View as [Seen [Eq _]]. cbn [Endpoint.client_point] in Eq. subst old.
  destruct p as [E [sigma state]].
  change (Client.observes i (E,(sigma,state)) (tau,cfg)) in Seen.
  destruct Seen as (Actual & _ & _ & [Pick Image] & Track). cbn [fst snd] in Actual,Pick,Image,Track.
  subst E sigma.
  destruct state as [cmd K own h|err K own h| |];try contradiction.
  all: inversion Image;subst;split;[exact At|];exists own,h;
    split;[exists site;reflexivity|exact (conj (conj eq_refl Image) (conj Track I))].
Qed.

Lemma auto_slot : forall a K, In (Automatic a) K -> In a (autos K).
Proof.
  intros a K. induction K as [|f K IH];[trivial|].
  intros [Eq|Held];[subst f;now left|]. destruct f;try exact (IH Held). right. exact (IH Held).
Qed.

Lemma last_live : forall i G d a, owed i -> led i G d -> holding a (snd d) ->
  ~ NativeUnrTableStable.retired a (snd d).
Proof.
  intros * Ow Run Active.
  pose proof (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) as [ghost Frame].
  destruct (snd d) as [cmd K s|err K s|];[| |contradiction].
  - destruct Frame as ((_ & (rest & Eq) & _) & _).
    intros [_ Absent]. apply Absent. rewrite Eq. apply in_or_app. left. exact (auto_slot _ _ Active).
  - destruct Frame as (_ & (rest & Eq) & _).
    intros [_ Absent]. apply Absent. rewrite Eq. apply in_or_app. left. exact (auto_slot _ _ Active).
Qed.

Lemma no_later_release : forall i G d a, owed i -> led i G d -> releasing a (snd d) ->
  match snd d with
  | Running _ (_::K) _ | Unwound _ (_::K) _ => ~ In (Automatic a) K
  | _ => False
  end.
Proof.
  intros * Ow Lead Here.
  pose proof (NativeUnrBufferClosures.frames_along _ _ _ Ow Lead) as [ghost Frame].
  pose proof (NativeUnrTableStable.unique_led _ _ _ Ow Lead) as Unique.
  destruct (snd d) as [cmd K s|err K s|];[| |contradiction].
  - destruct Frame as ((_ & (rest & Eq) & _) & _).
    destruct cmd;try contradiction. destruct K as [|[] K];try contradiction.
    cbn [releasing] in Here. subst.
    pose proof (Forall_inv Unique) as Single.
    unfold NativeUnrBufferAgreement.once in Single. rewrite Eq in Single.
    cbn [autos app filter] in Single. rewrite Nat.eqb_refl in Single.
    inversion Single as [|? ? Not _];subst.
    intro Active. apply Not. apply filter_In. split;[apply in_or_app;left;exact (auto_slot _ _ Active)|apply Nat.eqb_refl].
  - destruct Frame as (_ & (rest & Eq) & _).
    destruct K as [|[] K];try contradiction. cbn [releasing] in Here. subst.
    pose proof (Forall_inv Unique) as Single.
    unfold NativeUnrBufferAgreement.once in Single. rewrite Eq in Single.
    cbn [autos app filter] in Single. rewrite Nat.eqb_refl in Single.
    inversion Single as [|? ? Not _];subst.
    intro Active. apply Not. apply filter_In. split;[apply in_or_app;left;exact (auto_slot _ _ Active)|apply Nat.eqb_refl].
Qed.

Lemma no_nested_release : forall i G a ret J d, owed i ->
  let here := under_caller ret (Automatic a::J) d in
  led i G here -> releasing a (snd here) -> live_client (snd d) -> False.
Proof.
  intros * Ow here Lead About Live.
  pose proof (no_later_release _ _ _ _ Ow Lead About) as End.
  destruct d as [tau [cmd K s|err K s|]];[| |contradiction].
  - destruct cmd;try contradiction. destruct K as [|f K];[contradiction|].
    apply End. apply in_or_app. right. now right;left.
  - destruct K as [|f K];[contradiction|].
    apply End. apply in_or_app. right. now right;left.
Qed.

(* Compare with the real execution using the choices taken so far.
   Distinct live automatics exclude a release inside a nested call. *)
Definition copying_from (d : drawing) :=
  exists tau q f K s v l t,
    d = (tau,Running (Load q f) K s) /\
    fetch (memory s) q = Some v /\ Route.expression_load q v = Some (l,t).

Lemma first_end : forall i pi sigma a cell M n ret J (result : ending rv) e es d,
  let c := ends ret (Automatic a::J) (State ((a,cell)::M) n) result in
  releasing a c -> via i pi (sigma,c) (e::es) d -> e = EndCell a.
Proof.
  intros * About Run.
  inversion Run as [|? ? ? ? ? Step _];subst.
  unfold stepping in Step. rewrite pace_on in Step. cbn [fst snd] in Step.
  destruct result as [v|err];cbn [c ends] in Step,About.
  1: destruct (ret v);try contradiction.
  all: cbn [NativeUnrMachine.step NativeUnrMachine.perform NativeUnrMachine.unwind
      release memory] in Step; rewrite Nat.eqb_refl in Step; now injection Step.
Qed.

Lemma before_release : forall i pi sigma j args s a ret J last d fs G,
  let start := (sigma,Running (Invoke j args ret) (Automatic a::J) s) in
  owed i -> led i G start ->
  through_call i start pi fs d ->
  ~ NativeUnrTableStable.retired a (snd d) ->
  kept i (Running (Invoke j args ret) (Automatic a::last) s) ->
  forall cell M n result,
  let final := State ((a,cell)::M) n in
  NativeUnrTablePickedDivisions.reports (replying (environment i) pi) (Invoke j args) s
    (fun _ => True) final result ->
  releasing a (ends ret (Automatic a::J) final result) ->
  (releasing a (snd d) -> snd d = ends ret (Automatic a::J) final result) /\
  (forall tau c F u, d = (tau,Running c F u) -> exists T, kept i (Running c T u)) /\
  kept i (ends ret (Automatic a::last) final result).
Proof.
  intros * Ow Lead Seen Active Safe. intros * Report About.
  assert (Exit : kept i (ends ret (Automatic a::last) final result)).
  { destruct (invocation_body i pi j args s _ _ _ Report sigma ret (Automatic a::last))
      as (local & tau & _ & _ & Path & _).
    exact (coefficient_course _ _ _ _ _ (proj1 Path) Safe). }
  assert (Done : forall rho, d = (rho,ends ret (Automatic a::J) final result) ->
      forall tau c F u, d = (tau,Running c F u) -> exists T, kept i (Running c T u)).
  { intros rho -> tau c F u End. destruct result;[|discriminate].
    injection End as _ <- <- <-. eexists. exact Exit. }
  destruct (invocation_body i pi j args s _ _ _ Report sigma ret (Automatic a::J))
    as (body & rho & More & _ & Whole & Body & _).
  assert (Live : ~ lost (rho,Stopped (NativeUnrTableStack.returned final result)))
    by (intros [Bad|Bad];destruct result;discriminate).
  destruct (proj1 (proj2 Seen) _ Lead) as [g Led].
  destruct (NativeUnrTablePathReturn.common_prefix _ _ _ _ _ (proj1 Whole) _ _ (proj1 Seen))
    as [(post & Eq & Tail)|(post & Eq & Tail)].
  - destruct post as [|e post].
    + inversion Tail;subst. exact (conj (fun _ => eq_refl) (conj (Done rho eq_refl) Exit)).
    + destruct (proj1 (proj2 Whole) _ Lead) as [h Ends].
      exfalso. apply Active. apply (NativeUnrTableStable.retired_along _ _ _ _ _ Tail _ _ Ow Ends).
      left;left;exact (first_end _ _ _ _ _ _ _ _ _ _ _ _ _ About Tail).
  - destruct post as [|e post].
    { inversion Tail;subst. exact (conj (fun _ => eq_refl) (conj (Done rho eq_refl) Exit)). }
    destruct Seen as [Path _]. destruct fs as [|ev fs].
    { inversion Path;subst. split;[contradiction|]. split;[|exact Exit].
      intros tau c F u End. injection End as _ <- <- <-. eexists. exact Safe. }
    injection Eq as <- Steps. subst body. inversion Path as [|? ? y ? ? One Rest];subst.
    unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in One. injection One as <-.
    refine (conj _ (conj _ Exit)).
    + intros Leaving.
      destruct (NativeUnrTableVariableReturn.body_remainder _ _ ret (Automatic a::J) _ _ _ _
          d Body Live Rest) as ([picks x] & Eq & Remain). subst d.
      exfalso. apply (no_nested_release _ _ _ _ _ _ Ow Led Leaving).
      destruct x;[exact I|exact I|]. inversion Remain as [|? ? ? ? ? First _]. discriminate First.
    + intros tau c F u ->.
      assert (Local : kept i (Running (Invoke j args ret) [] s)).
      { destruct Safe as [Cmd [Bound [Heap _]]].
        refine (conj Cmd (conj Bound (conj Heap _))). constructor. }
      assert (First : via i pi (sigma,Running (Invoke j args ret) [] s) [Action Control]
        (sigma,Running (NativeUnrRun.kernel_enter j args) [Caller ret] s)).
      { econstructor;[|constructor]. unfold stepping. rewrite pace_on. cbn [fst snd].
        rewrite NativeUnrCalls.same_entered,NativeUnrCalls.same_opened. reflexivity. }
      pose proof (coefficient_course _ _ _ _ _ First Local) as [Entered [Bound [Heap _]]].
      refine (coefficient_frame i pi ret (Automatic a::J) fs _ (e::post) _ Body
        Live ltac:(discriminate) _ _ _ _ _ Rest).
      refine (conj Entered (conj Bound (conj Heap _))). constructor.
Qed.

Lemma response_when_live : forall i pi sigma j args s a ret J last d fs G,
  let start := (sigma,Running (Invoke j args ret) (Automatic a::J) s) in
  owed i -> led i G start ->
  through_call i start pi fs d ->
  holding a (snd d) -> (releasing a (snd d) \/ copying_from d) ->
  kept i (Running (Invoke j args ret) (Automatic a::last) s) ->
  forall cell M n result,
  let final := State ((a,cell)::M) n in
  NativeUnrTablePickedDivisions.reports (replying (environment i) pi) (Invoke j args) s
    (fun _ => True) final result ->
  releasing a (ends ret (Automatic a::J) final result) ->
  snd d = ends ret (Automatic a::J) final result /\
  kept i (ends ret (Automatic a::last) final result).
Proof.
  intros * Ow Lead Seen Active Demand Safe. intros * Report About.
  destruct (proj1 (proj2 Seen) _ Lead) as [g Led].
  destruct (before_release i pi sigma j args s a ret J last d fs G Ow Lead Seen
    (last_live _ _ _ _ Ow Led Active) Safe cell M n result Report About)
    as (Eq & Kept & Exit).
  destruct Demand as [Leave|(tau & q & f & K & u & v & l & t & -> & Read & Hit)].
  - exact (conj (Eq Leave) Exit).
  - destruct (Kept _ _ _ _ eq_refl) as (F & [Visible _] & _ & Heap & _).
    exact (False_rect _ (D.no_expression _ _ _ _ _ (D.get_local _ _ _ _ Heap Visible Read) Hit)).
Qed.
