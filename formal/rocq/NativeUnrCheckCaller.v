(* The first call whose body can touch an ordered table must enter
   the arithmetic subsystem from the source check. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeKernelSourceDispatch NativeKernelProgram
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrAdaptive NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferUnwind NativeUnrBufferVisible.
From CppL Require NativeUnrSource NativeUnrMarks NativeUnrRun NativeUnrCalls NativeUnrBufferReview
  NativeUnrBufferWholeUses NativeUnrTableSorted NativeUnrTablePickedHost.
From CppL Require Import NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferCalls NativeUnrKernelMembers.
From CppL Require NativeUnrTableAlive NativeUnrBufferClosed NativeUnrBufferExecution.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferSteps NativeUnrBufferReturn.
From CppL Require Import NativeUnrDefinitionLoads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation kept w i := (retained w true i (captured_lambda w i)).
Local Abbreviation enter := (NativeUnrHost.entered NativeKernelSourceDispatch.captured).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Module B := NativeUnrBufferEndpoint.
Module Frame := NativeUnrBufferReturn.
Local Abbreviation index := NativeUnrBufferReview.entry_number.
Local Opaque kernel_names kernel_layout kernel_tables kernel_functions.

Definition boundary j :=
  NativeUnrMarks.mark_at marks j = None /\ (index j = 465%positive \/ index j = 318%positive).
Definition arithmetic (d : drawing) :=
  match snd d with
  | Running (Invoke j _ _) _ _ => boundary j
  | _ => False
  end.

Lemma before_entry : forall w i j args, away w true j -> Forall (local_rv i) args ->
  scoped w true i (captured_lambda w i)
    (NativeUnrHost.entered NativeKernelSourceDispatch.captured j args) \/ (w = true /\ boundary j).
Proof.
  intros * Called Inputs. destruct (Called eq_refl) as [Off Allowed].
  rewrite NativeUnrCalls.same_entered. unfold NativeUnrRun.kernel_enter,T.function_body,T.function_program.
  destruct (NativeUnrMarks.mark_at _ _) as [mk|] eqn:Is.
  - left. exact (buffer_member w true i _ _ _ Inputs Return (fun _ H => H)).
  - rewrite Off. specialize (Allowed eq_refl).
    assert (Ways : ordinary w (index j) = true \/ (w = true /\ linear_entry (index j) = true)).
    { destruct w;[|left;exact Allowed].
      apply orb_prop in Allowed as [Top|Lin];[now left|right;now split]. }
    destruct Ways as [Top|[-> Normal]].
    + left. destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
      exact (function_at w true i _ _ _ (caller_types _ _ _ Top Found) Inputs Return (fun _ H => H)).
    + right. split;[reflexivity|]. split;[exact Is|]. apply orb_prop in Normal as [F|F];
        apply Pos.eqb_eq in F;[now left|now right].
Qed.

Lemma advances : forall w i E pick x e y,
  kept w i x -> NativeUnrMachine.step E (NativeUnrHost.entered NativeKernelSourceDispatch.captured)
    (NativeUnrHost.opened NativeKernelSourceDispatch.captured) pick x = Some (e,y) ->
  kept w i y \/ match x with Running (Invoke j _ _) _ _ => w = true /\ boundary j | _ => False end.
Proof.
  intros * Prev Step.
  assert (Next : enters w true i (captured_lambda w i) x -> kept w i y)
    by (intros Entry;exact (preserved w true _ _ _ _ _ _ _ Prev Entry Step)).
  destruct x as [c K s| |];[|left;exact (Next I)|left;exact (Next I)].
  destruct c;try (left;exact (Next I)).
  - destruct (before_entry w i _ _ (proj1 (proj2 (proj1 Prev))) (proj1 (proj1 Prev))) as [Safe|At].
    + exact (or_introl (Next Safe)).
    + now right.
  - left. exact (Next (applied w true i _ _ (proj1 (proj1 Prev)) (proj1 (proj2 (proj1 Prev))))).
Qed.

Local Abbreviation reached i init pi :=
  (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).

Lemma closed_course : forall i pi d fs z, via i pi d fs z ->
  kept false i (snd d) -> kept false i (snd z).
Proof.
  intros * Run. induction Run as [x|x e y trace u Step _ IH]; [exact (fun H => H)|].
  intros Prev. apply IH. unfold on,stepping,pace in Step.
  match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
  injection Step as <- <-.
  destruct (advances false i _ _ _ _ _ Prev One) as [Ok|Bad]; [exact Ok|].
  destruct (snd x) as [c K s| |]; try contradiction. destruct c; try contradiction.
  now discriminate (proj1 Bad).
Qed.

(* Run the member with an empty outer stack. Its own caller can be
   restored with the actual continuation and any enclosing frames. *)
Lemma handoff : forall i m o,
  kept true i (B.call_site m) ->
  (exists mk, NativeUnrMarks.mark_at marks (p_index m) = Some mk) ->
  comes_back i (Frame.answers i m) (p_index m) (p_args m) (src (p_held m) (p_store m)) o ->
  match o with
  | Returned t r => kept true i (Running (p_next m r) (p_frames m) t)
  | Raised t e => kept true i (Unwound e (p_frames m) t)
  | _ => True
  end.
Proof.
  intros i [j args k K own h] o [[Inputs [_ Next]] [Bound [Heap Frames]]] [mk Mark] Back.
  assert (Ready : kept false i (Running (enter j args) [Caller Return] (src own h))).
  { split.
    - rewrite (entered_member _ _ _ Mark). exact (buffer_member false true i _ _ _ Inputs Return (fun _ H => H)).
    - split;[exact Bound|]. split;[exact Heap|]. constructor;[intros r Good;exact Good|constructor]. }
  specialize (Back (fun _ => 0) Return []).
  destruct o as [t r|t ex| |];try exact I.
  - destruct Back as (es & [Run _] & _).
    destruct (closed_course i _ _ _ _ Run Ready) as [Ok [Time [Memory _]]].
    exact (conj (Next _ Ok) (conj Time (conj Memory Frames))).
  - destruct Back as (es & [Run _] & _).
    destruct (closed_course i _ _ _ _ Run Ready) as [Time [Memory _]].
    exact (conj Time (conj Memory Frames)).
Qed.

Definition suspended i m :=
  kept true i (B.call_site m) /\
  (exists mk, NativeUnrMarks.mark_at marks (p_index m) = Some mk) /\
  Frame.member_reply i m.

Definition protected i (p : B.point) :=
  match snd (snd p) with
  | PRunning cmd K own h => kept true i (Running cmd K (src own h))
  | PUnwound e K own h => kept true i (Unwound e K (src own h))
  | PInside m _ => suspended i m
  | PStopped _ => True
  end.

Lemma inside : forall i E tau m x d e z,
  let p := ((E,(tau,PInside m x)) : B.point) in
  B.observes i p d -> suspended i m -> B.stepP p = Some (e,z) -> protected i z.
Proof.
  intros i E tau m x d e z p (Eq & _ & _ & [_ Seen] & Back) Safe Step.
  unfold p in *. clear p. cbn [fst snd] in Eq,Seen,Back. subst E.
  assert (History : exists gs ns, bruns (allocator (environment i)) (kernel_buffer (allocator (environment i)))
    (B.started_at (allocator (environment i)) m) gs ns x).
  { inversion Seen;subst. assumption. }
  destruct History as (gs & ns & Run).
  cbv beta iota zeta delta [B.stepP B.advance ppace fst snd pstep pleave parranges] in Step.
  destruct x as [c J h|ex J h|[h r|h ex| |]];try (injection Step as _ <-;exact I).
  1,2: destruct (bstep _ _ _) as [[ev y]|];[|discriminate];
    injection Step as _ <-; destruct y as [| |[]];first [exact Safe|exact I].
  - destruct (j_back _ h r) as [[[val own] h']|] eqn:Hand;
      injection Step as _ <-; [|exact I].
    destruct Safe as [Call [Mark Reply]].
    exact (handoff i m (Returned (src own h') val) Call Mark (Reply _ _ _ Run _ _ _ Hand)).
  - injection Step as _ <-. destruct Safe as [Call [Mark Reply]].
    exact (handoff i m (Raised (src (p_held m) h) ex) Call Mark (Reply _ _ _ Run)).
Qed.

Definition crossing (p : B.point) :=
  match snd (snd p) with
  | PRunning (Invoke j _ _) _ _ _ => boundary j
  | _ => False
  end.

Lemma client : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> protected i p ->
  outside join (snd (snd p)) = true -> B.stepP p = Some (e,q) ->
  protected i q \/ crossing p.
Proof.
  intros * Ready Past View Good Out Step.
  destruct (NativeUnrTableAlive.client_pace _ _ _ _ _ _ _ Ready Past View Out Step) as (G & d' & Lead & Pace & [_ Image]).
  assert (Safe : kept true i (snd d) /\ (arithmetic d -> crossing p)).
  { destruct View as (_ & _ & _ & [_ Seen] & _). destruct p as [E [tau p]].
    cbn [snd] in Seen. destruct p;try discriminate Out.
    all: unfold arithmetic; inversion Seen;subst;now split. }
  destruct Safe as [Before Hit].
  assert (After : kept true i (snd d') \/ arithmetic d).
  { unfold on,stepping,pace in Pace.
    match type of Pace with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
      destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
    injection Pace as <- <-.
    destruct (advances true i _ _ _ _ _ Before One) as [Ok|Call];[now left|right].
    unfold arithmetic. destruct (snd d) as [c K s| |];try contradiction.
    destruct c; try contradiction. exact (proj2 Call). }
  destruct After as [After|At];[left|right;exact (Hit At)].
  destruct p as [E [tau p]].
  unfold B.stepP,B.advance,ppace in Step. cbn [fst snd] in Step.
  destruct (pstep _ _ _ _ _ _ _ _) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as <- <-.
  pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Move)) as Valid.
  destruct d' as [rho t]. cbn [snd] in Image,After. destruct y;try contradiction;try exact I.
  all: inversion Image;subst;exact After.
Qed.

Lemma moved : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> B.stepP p = Some (e,q) ->
  exists theta z, reached i init theta z /\ B.observes i q z.
Proof.
  intros * Ready Past View Step.
  destruct (NativeUnrBufferExecution.buffer_simulates _ _ _ _ _ View Step)
    as [(fs & z & Path & Bad)|[[Next Less]|(fs & z & NE & Path & Next & _ )]].
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path) as [_ [theta Seen]].
    exfalso. destruct Bad as [Lost|Stray].
    + exact (proj2 (call_paces i init Ready theta) z Seen Lost).
    + exact (NativeUnrBufferClosed.buffer_stays i init theta z Ready Seen Stray).
  - now exists pi,d.
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path) as [_ [theta Seen]].
    now exists theta,z.
Qed.

Lemma unmarked : forall i p, protected i p -> NativeUnrTablePickedHost.at_table p = false.
Proof.
  intros i [E [tau [c K own h| | |]]] Good;try reflexivity.
  destruct c;try reflexivity. destruct Good as [[_ [Off _]] _].
  unfold NativeUnrTablePickedHost.at_table,NativeUnrTablePickedHost.calls_table,
    NativeUnrTablePickedHost.table_member. cbn [snd]. now rewrite (proj1 (Off eq_refl)).
Qed.

From CppL Require NativeUnrTablePicks NativeUnrTableReceivers NativeUnrTableRouting NativeUnrTableEndpoint NativeUnrTablePosted NativeUnrTableLoan.
Module Route := NativeUnrTableRouting.
Module A := NativeUnrTableEndpoint.
Module P := NativeUnrTablePosted.
Local Abbreviation at_host i tau own h cmd K :=
  ((allocator (environment i),(tau,PRunning cmd K own h)) : B.point).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Local Abbreviation place_at R site p := ((R,(A.outside false site p,0)) : Route.point).

Lemma next_client : forall R site p e t w,
  NativeUnrTablePickedHost.at_table p = false -> Route.stepP (place_at R site p) = Some (e,(t,w)) ->
  exists q, w = (A.outside false site q,0) /\ B.stepP p = Some (e,q).
Proof.
  intros * Off Step.
  destruct (Route.picked _ _ _ _ _ Step) as (a & Pick & Next).
  unfold Route.select in Pick. cbn [Route.calling A.outside] in Pick. rewrite Off in Pick. injection Pick as <-.
  unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step in Next.
  cbn [A.outside A.active] in Next. rewrite Off in Next.
  destruct (B.stepP p) as [[j q]|] eqn:One;[|discriminate].
  injection Next as <- <-. exists q. now split.
Qed.

Lemma protects : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> protected i p ->
  B.stepP p = Some (e,q) -> protected i q \/ crossing p.
Proof.
  intros * Ready Past View Good Step.
  destruct (outside join (snd (snd p))) eqn:Out.
  - exact (client _ _ _ _ _ _ _ Ready Past View Good Out Step).
  - left. destruct p as [E [tau [c K own h| |m x|]]].
    2: discriminate Out.
    2: exact (inside _ _ _ _ _ _ _ _ View Good Step).
    2: discriminate Step.
    destruct c;try discriminate Out.
    cbn [snd outside] in Out. destruct (join own i0 args) eqn:Join;try discriminate Out.
    pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
    pose proof (NativeUnrBufferExecution.member_reply_at _ _ _ _ _ _ _ _ _ Ready View Join) as Reply.
    unfold B.stepP,B.advance,ppace in Step. cbn [fst snd pstep pperform parranges] in Step.
    rewrite Join in Step. injection Step as <- <-.
    split;[exact Good|]. split;[|exact Reply].
    unfold join in Join.
    destruct (NativeUnrMarks.mark_at _ i0) as [mk|] eqn:Is;[now exists mk|discriminate].
Qed.

Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = NativeUnrTablePicks.AtClient site p).

Lemma client_move : forall x p e y, on_client x p ->
  NativeUnrTablePickedHost.at_table p = false ->
  Route.stepP x = Some (e,y) ->
  exists q, on_client y q /\ B.stepP p = Some (e,q).
Proof.
  intros [r [[[b st] c notes policy] n]] p e [t w] [site At] Off Step.
  cbn [snd fst A.active] in At. subst st.
  destruct (Route.picked _ _ _ _ _ Step) as (a & Pick & Next).
  assert (No : Route.calling (A.Point (b,NativeUnrTablePicks.AtClient site p) c notes policy,n) = None).
  { destruct n;[cbn [Route.calling];now rewrite Off|reflexivity]. }
  unfold Route.select in Pick. rewrite No in Pick. injection Pick as <-.
  destruct (A.active (fst w)) as [b0 st0] eqn:Out.
  pose proof (Route.loan_transition _ _ _ Next) as Took. rewrite Out in Took.
  destruct (A.outside_move _ _ _ _ _ _ Off Took) as (s & q & Eq & Move).
  exists q. split;[|exact Move].
  exists s. change (snd (A.active (fst w)) = NativeUnrTablePicks.AtClient s q). now rewrite Out.
Qed.

Lemma public_prefix : forall i init, ready i ->
  forall es x p z, runs x es z -> on_client x p ->
  forall pi d, reached i init pi d -> B.observes i p d -> protected i p ->
  (exists q, on_client z q /\ protected i q) \/
  exists pre e post y q theta r,
    es = pre ++ e :: post /\ runs x pre y /\ runs y (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step p pre q /\
    on_client y q /\ reached i init theta r /\ B.observes i q r /\ protected i q /\ crossing q.
Proof.
  intros i init Ready es. induction es as [|e es IH];intros x p z Run Here pi d Past View Good.
  - inversion Run;subst. left. now exists p.
  - inversion Run as [|start ev y fs finish One Tail];subst.
    destruct (client_move _ _ _ _ Here (unmarked _ _ Good) One) as (q & At & Move).
    destruct (protects _ _ _ _ _ _ _ Ready Past View Good Move) as [Safe|Reached].
    + destruct (moved _ _ _ _ _ _ _ Ready Past View Move) as (rho & y' & Seen & Next).
      destruct (IH _ _ _ Tail At _ _ Seen Next Safe) as [Done|(pre & j & post & U & u & theta & r & -> & Head & Rest & Walk & After)];
        [now left|right].
      exists (e::pre),j,post,U,u,theta,r.
      split;[reflexivity|]. split;[econstructor;eassumption|]. split;[exact Rest|].
      split;[|exact After]. econstructor;[|exact Walk].
      unfold NativeUnrTablePickedHost.non_table_step. now rewrite (unmarked _ _ Good).
    + right. exists [],e,es,x,p,pi,d. split;[reflexivity|]. split;[constructor|].
      split;[exact Run|]. split;[constructor|]. exact (conj Here (conj Past (conj View (conj Good Reached)))).
Qed.

Lemma fresh_walk : forall p es q, walk B.point event NativeUnrTablePickedHost.non_table_step p es q ->
  forall R site y, runs (place_at R site p) es y -> exists T, y = place_at T site q.
Proof.
  intros p es q Walk. induction Walk as [p|p e r es q One _ IH];intros R site y Run.
  - inversion Run;subst. now exists R.
  - inversion Run as [|start ev [T w] fs finish Step Tail];subst.
    unfold NativeUnrTablePickedHost.non_table_step in One.
    destruct (NativeUnrTablePickedHost.at_table p) eqn:Off;[discriminate|].
    destruct (next_client R site p _ _ _ Off Step) as (u & -> & Move).
    rewrite One in Move. injection Move as <-. exact (IH _ _ _ Tail).
Qed.

(* This prefix uses the very same table store, allocator, operand
   choices and continuation as the request. The suffix is nonempty,
   even when the request is a copy triggered by a load. *)
Definition launched_arithmetic i init es z :=
  exists R site pre e post theta picks j args k K own h,
    let p := at_host i picks own h (Invoke j args k) K in
    let x := place_at R site p in
    let d := (picks,Running (Invoke j args k) K (src own h)) in
    es = pre ++ e :: post /\ runs (Route.initial i init) pre x /\ runs x (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) pre p /\
    reached i init theta d /\ B.observes i p d /\ kept true i (snd d) /\ boundary j.

Theorem check_caller : forall i init, ready i -> owed i -> fit (environment i) -> checking i ->
  forall es R b site u tau cmd K own h,
    let p := at_host i tau own h cmd K in
    let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
    runs (Route.initial i init) es z ->
    NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
    launched_arithmetic i init es z.
Proof.
  intros * Ready Ow Fit Check. intros * Run Demand.
  assert (Safe : protected i (B.initial i init)).
  { destruct (check_inputs i Check Ow) as [Bound Inputs].
    cbn [protected B.initial snd]. rewrite bare_view.
    exact (launch true i _ Bound Inputs). }
  unfold Route.initial,Route.launch in Run.
  destruct (public_prefix i init Ready es _ (B.initial i init) z Run (ex_intro _ _ eq_refl)
    (reply_at (allocator (environment i))) (begun i init) (Reached _ _ _ _ _ _ _) (B.first i init Ow Fit) Safe)
    as [(q & [st Eq] & End)|(T & e & post & U & [E [picks [c J held mem| | |]]] & theta & d & Split & Start & Rest & Path & _ & Past & View & Good & Hit)];
    try contradiction.
  - cbn [A.active fst snd] in Eq. injection Eq as _ <-. exact (False_rect _ (no_rows _ _ _ _ _ _ _ End Demand)).
  - destruct c; try contradiction.
    pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
    pose proof (NativeUnrTableReceivers.running_source i picks held mem _ J d View) as Now. subst d.
    destruct (fresh_walk _ _ _ Path _ _ U Start) as (T0 & ->).
    do 13 eexists. exact (conj Split (conj Start (conj Rest (conj Path (conj Past (conj View (conj Good Hit))))))).
Qed.
