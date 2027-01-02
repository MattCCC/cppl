(* Keep the actual client activation through ordinary results, failed
   translation, allocation refusal and a raised exception. *)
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
From CppL Require NativeUnrTableBufferFrame NativeUnrTableSumRequest NativeUnrTableSearch NativeUnrTableSystemResume
  NativeUnrTableCheckRoot NativeUnrTableOrigin NativeUnrTableRowAccess NativeUnrTableBuildSystemCall NativeUnrTableBuildSystem.
From CppL Require Import NativeUnrTableLogic.
From CppL Require Import NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelCertificate NativeArithmeticCertificate.
From CppL Require NativeKernelLinearSystem NativeKernelLinearSystemMain NativeKernelTrees NativeUnrOpaque.
From CppL Require Import NativeUnrDefinitionLoads NativeUnrCheckCaller.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation kept w i := (retained w true i (captured_lambda w i)).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation reached i init pi :=
  (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = NativeUnrTablePicks.AtClient site p).
Local Abbreviation at_host i tau own h cmd K :=
  ((allocator (environment i),(tau,PRunning cmd K own h)) : B.point).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Module System := NativeUnrTableBuildSystem.
Module Translate := NativeUnrTableBuildSystemCall.
Module CheckRoot := NativeUnrTableCheckRoot.
Module Read := NativeUnrTableSystemResume.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation after i tau own h k K r :=
  (NativeUnrTablePickedHost.response_point (actual i) tau own h k K r 0).
Local Abbreviation ends := NativeUnrTableSearch.ends.
Local Abbreviation joined_path := NativeUnrTableBufferFrame.routed_join.

Lemma actual_entry : forall i init (es : list event) x tau own h j args k K,
  let c := Invoke j args k in let p := at_host i tau own h c K in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  forall prefix, runs (Route.initial i init) prefix x -> on_client x p -> List.length prefix <= List.length es ->
  exists b site pi, snd x = (A.outside b site p,0) /\
    reached i init pi (tau,Running c K (src own h)) /\ B.observes i p (tau,Running c K (src own h)).
Proof. exact (Public.actual_entry). Qed.


From CppL Require NativeUnrBufferClient NativeUnrCheckLoads NativeUnrTableStorage NativeUnrTableConstraintRange
  NativeUnrTablePicks NativeUnrTablePosted NativeUnrTableDonors NativeUnrTableEndpoint.
Local Abbreviation directory x := (NativeUnrTableStorage.headers (fst (fst (x : Route.point)))).
Local Abbreviation has_root a x :=
  (NativeUnrCheckLoads.segment_slot a (NativeUnrCheckLoads.active_segment x)).


(* A physical header belongs to a still active automatic. A private
   member's frame is kept separately from that of the client. *)
Lemma live_header : forall x es y, runs x es y ->
  (forall p q, In (p,q) (directory x) -> has_root (root p) x) ->
  forall p q, In (p,q) (directory y) -> has_root (root p) y.
Proof.
  intros * Run. induction Run as [x|[r v] e [t w] fs y Step Rest IH];[auto|].
  intros Live. apply IH. intros p q Here.
  destruct (NativeUnrTableConstraintRange.header_step _ _ _ _ _ _ _ Step Here)
    as [Before|(b & site & E & tau & K & own & h & val & k & On & Eq & -> & _)].
  2: { destruct (client_move (r,v) (E,(tau,PRunning (Begin val k) K own h)) _ (t,w)
        (ex_intro _ site (f_equal snd On)) eq_refl Step) as (back & [s At] & One).
       unfold B.stepP,B.advance,ppace in One.
       change (NativeUnrCheckLoads.active_segment (t,w) = NativeUnrTablePicks.AtClient s back) in At. rewrite At,Eq. injection One as <-.
       cbn [NativeUnrCheckLoads.segment_slot NativeUnrCheckLoads.has_slot fst snd]. now left. }
  destruct (NativeUnrCheckLoads.route_slot _ _ _ _ Step (Live _ _ Before)) as [Held|End];[exact Held|].
  unfold NativeUnrCheckLoads.active_segment in End.
  change (NativeUnrCheckLoads.segment_release (root p) (snd (A.active (fst v)))) in End.
  destruct (A.active (fst v)) as [b [s pt|E waiting ctx st|site [E [tau raw]]]] eqn:At;try contradiction.
  assert (Off : NativeUnrTablePickedHost.at_table (E,(tau,raw)) = false).
  { destruct raw as [c J own h| | |];try contradiction;try reflexivity.
    destruct c;try contradiction;reflexivity. }
  destruct (client_move (r,v) (E,(tau,raw)) _ (t,w)
    (ex_intro _ site (f_equal snd At)) Off Step) as (back & [s Now] & Next).
  assert (Ends : e = EndCell (root p) \/ has_root (root p) (t,w)).
  { change (NativeUnrCheckLoads.active_segment (t,w) = NativeUnrTablePicks.AtClient s back) in Now. rewrite Now.
    unfold B.stepP,B.advance,ppace in Next. cbn [fst snd] in Next.
    destruct (pstep _ _ _ _ _ _ _ raw) as [[j next]|] eqn:One;[|discriminate].
    injection Next as <- <-.
    destruct raw as [c J own h|ex J own h| |];try contradiction.
    1: destruct c;try contradiction.
    all: destruct J as [|[] J];try contradiction.
    all: cbn [NativeUnrCheckLoads.segment_release NativeUnrCheckLoads.client_releasing snd] in End.
    all: cbn [pstep pperform punwind] in One.
    all: destruct (NativeUnrBufferClient.retired _ _) eqn:Ret;injection One as <- <-;[left;now rewrite End|right;exact I]. }
  destruct Ends as [->|Held];[|exact Held].
  assert (Pick : Route.select (fst r) v = Some v).
  { assert (No : Route.calling v = None).
    { destruct (Route.calling v) as [pt|] eqn:C;[|reflexivity].
      destruct (Route.called _ _ C) as (arm & old & owner & notes & u & Eq & Yes).
      subst v. injection At as _ _ Eq. rewrite Eq in Yes. exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym Yes) Off))). }
    unfold Route.select. now rewrite No. }
  unfold Route.stepP in Step. rewrite Pick in Step.
  destruct (NativeUnrTablePosted.stepP _) as [[ev a]|] eqn:Move;[|discriminate].
  destruct (Route.prepare _ _) as [after0|];[|discriminate].
  injection Step as -> <- <-. cbn [fst] in Here. unfold Route.finish_event in Here.
  destruct (Route.returning_local _ _ _) as [l|] eqn:Return.
  - destruct (Route.returning_end _ _ _ _ Return) as [Eq _]. injection Eq as Eq.
    apply filter_In in Here as [_ Bad]. cbn [fst] in Bad. rewrite Eq,Nat.eqb_refl in Bad. discriminate.
  - unfold Route.commit in Here. rewrite At in Here.
    change (snd (A.active (fst a)) = NativeUnrTablePicks.AtClient s back) in Now.
    rewrite Now in Here. destruct b;destruct raw as [c J own h| | |];try contradiction.
    all: apply filter_In in Here as [_ Bad];cbn [fst] in Bad;rewrite Nat.eqb_refl in Bad;discriminate.
Qed.


From CppL Require NativeUnrTableLastCache NativeUnrBufferClosures NativeUnrTableStable.
Lemma old_header : forall i init n,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init n ->
  forall x es y, runs x es y -> forall pre, runs (Route.initial i init) pre x ->
  List.length pre + List.length es <= n ->
  forall p q, root p < Route.clock x -> In (p,q) (directory y) -> In (p,q) (directory x).
Proof.
  intros * Ready Ow Fit Earlier x es y Path.
  induction Path as [x|[r v] e [t w] fs z One Rest IH];[auto|].
  intros pre Start Len p q Old Here. cbn [List.length] in Len.
  pose proof (NativeUnrTableAlive.one_more _ _ _ _ _ Start One) as Next.
  assert (Age : Route.clock (r,v) <= Route.clock (t,w)).
  { refine (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier (r,v) [e] (t,w)
      _ pre Start ltac:(cbn [List.length];lia)). econstructor;[exact One|constructor]. }
  specialize (IH _ Next ltac:(rewrite length_app;cbn [List.length];lia) p q
    (Nat.lt_le_trans _ _ _ Old Age) Here).
  destruct (NativeUnrTableAlive.live_path _ _ _ Ready Ow Earlier _ _ _ Start []
    (reply_at (actual i)) (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & _ & Seen & _).
  destruct (NativeUnrTableConstraintRange.header_created _ _ _ _ _ _ _ _ _ Seen One IH)
    as [Before|[Eq _]];[exact Before|].
  change (Route.clock (r,v) = root p) in Eq. rewrite Eq in Old. exfalso. exact (Nat.lt_irrefl _ Old).
Qed.


Lemma caller_header : forall i init n,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init n ->
  forall prefix previous flag s picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  runs (Route.initial i init) prefix x -> B.observes i first now ->
  forall fs here mid rho out result,
  runs x fs here -> List.length prefix + List.length fs <= n ->
  on_client mid (after i rho held out k J result) ->
  forall p q, In (p,q) (directory here) -> has_root (root p) mid ->
    In (p,q) (directory x).
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Seen. intros * Run Bound [site End] p q Here Active.
  change (NativeUnrCheckLoads.active_segment mid = NativeUnrTablePicks.AtClient site
    (after i rho held out k J result)) in End. rewrite End in Active.
  assert (Kept : In (Automatic (root p)) J) by (destruct result;exact Active).
  destruct Seen as (_ & _ & _ & _ & G & Led & _).
  destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (guard & (_ & (base & Layout) & Low & _) & _).
  assert (Age : root p < next (src held mem)).
  { apply Low. rewrite Layout. apply in_or_app. left. exact (NativeUnrCheckLoads.auto_slot _ _ Kept). }
  refine (old_header _ _ _ Ready Ow Fit Earlier _ _ _ Run prefix Start Bound _ _ _ Here).
  change (root p < next (src held mem) + 0). now rewrite Nat.add_0_r.
Qed.

Lemma restored_headers : forall i init n,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init n ->
  forall prefix previous flag s picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  runs (Route.initial i init) prefix x -> B.observes i first now ->
  forall fs mid rho out result,
  runs x fs mid -> List.length prefix + List.length fs <= n ->
  on_client mid (after i rho held out k J result) ->
  incl (directory mid) (directory x).
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Seen. intros * Run Bound End [p q] Here.
  refine (caller_header _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ Start Seen
    _ _ _ _ _ _ Run Bound End p q Here _).
  exact (live_header _ _ _ (joined_path _ _ _ _ _ Start Run)
    ltac:(intros a b []) p q Here).
Qed.


Definition upcoming_for i init es z (keep : Route.store -> list event -> Prop) :=
  exists prefix e post R b site pi tau own h j args k K,
    let c := Invoke j args k in let p := at_host i tau own h c K in
    let x := (R,(A.outside b site p,0)) in
    let d := (tau,Running c K (src own h)) in
    es = prefix ++ e :: post /\ runs (Route.initial i init) prefix x /\ runs x (e :: post) z /\
    reached i init pi d /\ B.observes i p d /\ kept true i (snd d) /\ boundary j /\
    keep R post.

Definition upcoming i init es z left :=
  upcoming_for i init es z (fun _ post => List.length post < left).
Definition upcoming_from i init es z left previous :=
  upcoming_for i init es z (fun r post =>
    List.length post < left /\ preserves_roots previous r).

Lemma upcoming_map : forall i init es z (P Q : Route.store -> list event -> Prop),
  upcoming_for i init es z P ->
  (forall r post, P r post -> Q r post) -> upcoming_for i init es z Q.
Proof. exact (Public.upcoming_map). Qed.

Lemma next_entry_from : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix x post first d, es = prefix ++ post ->
  runs (Route.initial i init) prefix x -> runs x post z -> on_client x first ->
  fst first = actual i -> B.client_at i first d -> protected false i first ->
  upcoming_from i init es z (List.length post) (fst x).
Proof. exact (Public.next_entry_from). Qed.

Lemma next_entry : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix x post first d, es = prefix ++ post ->
  runs (Route.initial i init) prefix x -> runs x post z -> on_client x first ->
  fst first = actual i -> B.client_at i first d -> protected false i first ->
  upcoming i init es z (List.length post).
Proof. exact (Public.next_entry). Qed.

Lemma restored : forall i tau own h j args k K out d result,
  let c := Invoke j args k in let M := memory (src own h) in
  let final := after i tau own out k K result in
  kept true i (Running c K (src own h)) ->
  B.client_at i final (tau, ends k K (State M d) result) ->
  next (src own h) < d ->
  (forall v, result = Normal v -> local_rv i v /\ (converting true true i j args = true -> returned_kind j v)) -> protected false i final.
Proof.
  intros * [[_ [_ Next]] [Bound [Heap Frames]]] [[_ Shown] _] Later Local.
  assert (Image : src own out = State M d).
  { destruct result;cbn [final ends NativeUnrTablePickedHost.response_point snd] in Shown;
      inversion Shown;subst;reflexivity. }
  assert (Time : next (store_at i) <= d) by lia.
  destruct result as [v|err];cbn [protected final NativeUnrTablePickedHost.response_point snd];rewrite Image.
  - destruct (Local v eq_refl) as [LocalValue Typed].
    left. exact (conj (Next v LocalValue (conj Typed (fun _ => eq_refl))) (conj Time (conj Heap Frames))).
  - left. exact (conj Time (conj Heap Frames)).
Qed.

Lemma reply_headers : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  forall fs mid suffix rho out d result,
  let final := after i rho held out k J result in
  let source := (rho, ends k J (State M d) result) in
  e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> on_client mid final ->
  B.client_at i final source -> next (src held mem) < d ->
  (forall v, result = Normal v -> local_rv i v /\ (converting true true i j args = true -> returned_kind j v)) ->
  List.length suffix <= List.length post /\ upcoming_from i init es z (List.length suffix) (fst mid).
Proof.
  intros * Ready Ow Fit Earlier Demand. intros * Cut Start Past Seen Safe.
  intros * Split Returned Tail At View Later Local.
  assert (Next : protected false i final) by exact (restored _ _ _ _ _ _ _ _ _ _ _ Safe View Later Local).
  assert (Nonempty : fs <> []).
  { intros ->. inversion Returned;subst mid. destruct At as [name Eq]. cbn [x A.active fst snd] in Eq.
    assert (Same : first = final).
    { change (NativeUnrTablePicks.AtClient s first = NativeUnrTablePicks.AtClient name final) in Eq.
      exact (f_equal (fun a => match a with NativeUnrTablePicks.AtClient _ u => u | _ => first end) Eq). }
    assert (End : B.observes i final source).
    { destruct View as [Raw [Track _]]. destruct result;exact (conj eq_refl (conj Ow (conj Fit (conj Raw Track)))). }
    pose proof (B.on_time _ _ _ Seen) as Before. pose proof (B.on_time _ _ _ End) as After.
    rewrite <- Same in After. rewrite <- Before in After.
    assert (Time : count source = d) by (destruct result;reflexivity).
    change (count now < d) in Later. lia. }
  assert (Short : List.length suffix <= List.length post).
  { destruct fs; [contradiction|]. injection Split as _ ->. rewrite length_app. lia. }
  split; [exact Short|].
  exact (next_entry_from i init es R b site u tau cmd K own h Ready Ow Fit Earlier Demand
    (prefix ++ fs) mid suffix final source ltac:(now rewrite Cut,Split,app_assoc)
    (joined_path _ _ _ _ _ Start Returned) Tail At eq_refl View Next).
Qed.

Lemma after_reply_with_suffix : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  forall fs mid suffix rho out d result,
  let final := after i rho held out k J result in
  let source := (rho, ends k J (State M d) result) in
  e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> on_client mid final ->
  B.client_at i final source -> next (src held mem) < d ->
  (forall v, result = Normal v -> local_rv i v /\ (converting true true i j args = true -> returned_kind j v)) ->
  List.length suffix <= List.length post /\ upcoming i init es z (List.length suffix).
Proof.
  intros * Ready Ow Fit Earlier Demand. intros * Cut Start Past Seen Safe.
  intros * Split Body Tail At View Later Local.
  destruct (reply_headers i init es R b site u tau cmd K own h Ready Ow Fit Earlier Demand
    prefix e post previous flag s pi picks held mem j args k J Cut Start Past Seen Safe
    fs mid suffix rho out d result Split Body Tail At View Later Local) as [Short More].
  exact (conj Short (upcoming_map _ _ _ _ _ _ More (fun _ _ H => proj1 H))).
Qed.

Lemma upcoming_before : forall i init es z l m, l <= m ->
  upcoming i init es z l -> upcoming i init es z m.
Proof. exact (Public.upcoming_before). Qed.

Lemma after_reply : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  forall fs mid suffix rho out d result,
  let final := after i rho held out k J result in
  let source := (rho, ends k J (State M d) result) in
  e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> on_client mid final ->
  B.client_at i final source -> next (src held mem) < d ->
  (forall v, result = Normal v -> local_rv i v /\ (converting true true i j args = true -> returned_kind j v)) -> upcoming i init es z (List.length post).
Proof.
  intros * Ready Ow Fit Earlier Demand. intros * Cut Start Past Seen Safe.
  intros * Split Returned Tail At View Later Local.
  destruct (after_reply_with_suffix i init es R b site u tau cmd K own h Ready Ow Fit Earlier Demand
    prefix e post previous flag s pi picks held mem j args k J Cut Start Past Seen Safe
    fs mid suffix rho out d result Split Returned Tail At View Later Local) as [Short More].
  exact (upcoming_before _ _ _ _ _ _ Short More).
Qed.

Local Abbreviation Request := NativeUnrTableSorted.requests_rows.
Local Abbreviation Earlier := NativeUnrTableAlive.earlier.
Local Abbreviation Prior := NativeUnrTableOrigin.receivers_before.
Local Abbreviation Origin := NativeUnrTableRowAccess.row_origin.
Local Abbreviation Builder i init es z own h cmd :=
  (NativeUnrTableSorted.builder_at_request i init es z own h cmd /\ Read.pending_builder i init es z own h).

Definition system_data M c pc pl goal ds limits G Fs P :=
  exists q f sp before rest v t,
    let rows := VSpan sp (List.length before) (List.length Fs) in
    let locals := VSpan q f (List.length G) in
    c = Translate.system_call pc rows goal pl locals /\
    NativeKernelInterface.context_at M (RLoc pc) ds /\ limits_at M (RLoc pl) limits /\
    NativeKernelLinearSystem.span_argument M (RVal locals) G /\
    NativeKernelLinearSystemMain.fact_origin M sp v /\
    NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest /\
    fetch M goal = Some (enc_of_prop P) /\
    NativeKernelTrees.prop_fits P /\ fits_size (List.length Fs) /\ every NativeKernelTrees.prop_fits Fs.

Definition system_inputs M c :=
  exists pc pl goal ds limits G Fs P, system_data M c pc pl goal ds limits G Fs P.

Definition checker_inputs M c :=
  exists ps q pl sys v cert L, c = CheckRoot.refutes_call ps q pl /\
    fetch M ps = Some v /\ system_object sys v /\
    fetch M q = Some (enc_certificate cert) /\ fetch M pl = Some (enc_limits L) /\
    system_fits sys /\ fits_certificate cert /\ limits_fit L.

Definition success c (v : rv) :=
  exists pc rows goal pl locals s w, c = Translate.system_call pc rows goal pl locals /\
     Normal v = System.system_ok w /\ system_object s w /\ system_fits s.

Definition possible_success c (v : rv) :=
  success c v \/
  (exists ps q pl w, c = CheckRoot.refutes_call ps q pl /\ v = RVal (VExp RUnit RStr true w)).

Lemma system_value : forall i ds limits G Fs P result pc rows goal pl locals,
  System.system_result ds limits G Fs P result ->
  forall v, result = Normal v -> local_rv i v \/ success (Translate.system_call pc rows goal pl locals) v.
Proof.
  intros * Good v ->.
  destruct Good as [(s & w & Eq & Object & Fits & _)|(obj & -> & k & msg & _ & ->)].
  - right. eexists pc,rows,goal,pl,locals,_,w. exact (conj eq_refl (conj Eq (conj Object Fits))).
  - left. apply local_expected; [reflexivity|reflexivity|].
    apply NativeUnrOpaque.every_obj;[reflexivity|].
    repeat (apply Forall_cons;[apply NativeUnrOpaque.every_leaf;[reflexivity|exact I]|]).
    constructor.
Qed.

Lemma checker_value : forall i sys cert result ps q pl,
  CheckRoot.refutes_answer sys cert result ->
  forall v, result = Normal v -> local_rv i v \/ possible_success (CheckRoot.refutes_call ps q pl) v.
Proof.
  intros * Good v Eq. destruct (Good _ Eq) as [(w & -> & _)|(msg & ->)].
  - right;right. now exists ps,q,pl,w.
  - left. apply local_expected; [reflexivity|reflexivity|].
    apply NativeUnrOpaque.every_leaf; [reflexivity|exact I].
Qed.

(* The successful checker payload is the unit from the leaf, even
   after a case split, nested descent and the outer handler. *)
Lemma checked_value : forall i sys cert result,
  CheckRoot.refutes_answer_with_result true sys cert result ->
  forall v, result = Normal v -> local_rv i v.
Proof.
  intros * Good v Eq. destruct (Good _ Eq) as [(w & -> & _ & ->)|(msg & ->)].
  all: apply local_expected; [reflexivity|reflexivity|].
  all: apply NativeUnrOpaque.every_leaf; [reflexivity|exact I].
Qed.

Definition completed i x c k J held mem z post (claim : Prop) :=
  exists fs mid suffix rho out d v,
    let final := after i rho held out k J (Normal v) in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
    B.client_at i final (rho,Running (k v) J (State (memory (src held mem)) d)) /\
    next (src held mem) < d /\ success c v /\ (local_rv i v -> claim).

Lemma emitted_value : forall i ds limits G Fs P result,
  System.emitted_result ds limits G Fs P result ->
  forall v, result = Normal v -> local_rv i v.
Proof.
  intros * Good v ->.
  destruct Good as [(s & w & Eq & Object & _)|(obj & -> & k & msg & _ & ->)].
  - unfold System.system_ok in Eq. injection Eq as ->.
    apply local_expected; [reflexivity|reflexivity|]. exact (local_emitted _ _ _ Object).
  - apply local_expected; [reflexivity|reflexivity|].
    apply NativeUnrOpaque.every_obj;[reflexivity|].
    repeat (apply Forall_cons;[apply NativeUnrOpaque.every_leaf;[reflexivity|exact I]|]).
    constructor.
Qed.

(* This is the translation which actually returned on the current
   trace, with its input window, emitted payload and exact continuation. *)
From CppL Require NativeUnrTableCacheOrigin NativeUnrTableConstraintRange NativeUnrTableBuilderFrame.

Definition returned_segment
    (at_reply : list event -> list event -> Route.store -> Route.point -> B.point -> ending rv -> Prop) i init es z left :=
  exists prefix fs mid suffix previous flag s pi picks held mem args k J rho out d result,
    let c := Invoke Translate.system_variant args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    let final := after i rho held out k J result in
    es = prefix ++ fs ++ suffix /\ runs (Route.initial i init) prefix x /\ runs x fs mid /\
    runs mid suffix z /\ reached i init pi now /\ B.observes i first now /\ at_reply prefix fs previous mid final result /\
    B.client_at i final (rho, ends k J (State M d) result) /\ next (src held mem) < d /\
    left <= List.length suffix /\
    exists pc pl goal ds limits G Fs P,
      system_data M (Invoke Translate.system_variant args) pc pl goal ds limits G Fs P /\
      System.emitted_result ds limits G Fs P result.

Definition returned_matching
    (at_reply : Route.store -> Route.point -> B.point -> ending rv -> Prop) :=
  returned_segment (fun _ _ => at_reply).

Definition returned_by (at_reply : Route.point -> B.point -> ending rv -> Prop) :=
  returned_matching (fun _ => at_reply).

From CppL Require NativeUnrTableOwnership.
Local Abbreviation detached := NativeUnrTableOwnership.detached.

Definition delivered_tree previous (mid : Route.point) final (result : ending rv) tree :=
  on_client mid final /\ root_headers previous /\ root_headers (fst mid) /\
  NativeUnrTableStorage.outgoing (fst (fst mid)) = Some tree /\ exists value, result = Normal value.

Definition returned_tree i init es z left tree :=
  returned_matching (fun previous mid final result => delivered_tree previous mid final result tree)
    i init es z left.

From CppL Require NativeUnrCheckSystem.

(* The public caller cannot initialize an expression on its own. Match
   any proposed continuation to the actual prefix, up to the next
   translation or checker call. *)
Definition reentry_before_delivery (mid : Route.point) final :=
  forall events E tau K own h v k,
    let target : B.point := (E,(tau,PRunning (Begin v k) K own h)) in
    walk B.point event NativeUnrTablePickedHost.non_table_step final events target ->
    NativeUnrTableStorage.expression (at_cell (next (NativeUnrBufferMachine.client h))) v <> None ->
    exists pre e post y q, events = pre ++ e :: post /\ runs mid pre y /\
      walk B.point event NativeUnrTablePickedHost.non_table_step final pre q /\
      on_client y q /\ crossing q /\ preserves_roots (fst mid) (fst y).

Lemma reentry_on_run : forall i mid suffix z final d,
  ready i -> owed i -> fit (environment i) -> runs mid suffix z ->
  (forall p, on_client z p -> NativeUnrTablePickedHost.at_table p = true) ->
  on_client mid final -> fst final = actual i -> B.client_at i final d ->
  protected false i final -> reentry_before_delivery mid final.
Proof.
  intros * Ready Ow Fit Tail At End Env [Raw [Track Outside]] Safe.
  pose proof Track as (G & Lead & _).
  destruct (led_reaches i G d Ready Lead) as (start & choices & Before).
  assert (Seen : B.observes i final d).
  { split;[exact Env|]. split;[exact Ow|]. split;[exact Fit|]. split;[exact Raw|].
    destruct (snd (snd final));try contradiction;exact Track. }
  intros events E tau K own h v k target Walk Expr.
  destruct (NativeUnrCheckSystem.client_cut _ _ _ Walk _ _ _ Tail End)
    as [(dest & rest & _ & Run & _ & [site Arrived])|(last & [|ev after] & _ & Many & Here & _ & More)].
  - destruct (public_prefix i start Ready events mid final dest Run End _ _ Before Seen Safe)
      as [(q & [place Eq] & Local)|(pre & e & post & y & q & theta & r & Cut & Prefix & _ & Path & Kept & Here & _ & _ & _ & Hit)].
    + rewrite Arrived in Eq. injection Eq as _ <-. apply public_begin in Local.
      exact (False_rect _ (Expr (local_not_expression _ _ Local _))).
    + exists pre,e,post,y,q. now split.
  - contradiction.
  - inversion More as [|? ? ? ? ? One _];subst.
    pose proof (proj1 (NativeUnrTablePickedHost.non_table_step_exact _ _ _ One)) as Off.
    rewrite (At _ Here) in Off. discriminate.
Qed.

(* Earlier systems may have returned different expressions. Keep the tree
   at this boundary and locate a whole call which started with no rows. *)
Definition clean_return i init es z left :=
  returned_matching (fun previous mid final result =>
    detached (fst previous) = NativeKernelOrderedTable.Leaf /\
    reentry_before_delivery mid final /\
    exists tree, tree <> NativeKernelOrderedTable.Leaf /\ delivered_tree previous mid final result tree)
    i init es z left.

Definition entry_store i init es z left r :=
  root_headers r /\
  forall tree, NativeUnrTableStorage.outgoing (fst r) = Some tree ->
    returned_tree i init es z left tree /\ (tree <> NativeKernelOrderedTable.Leaf -> clean_return i init es z left).

Definition returned_translation :=
  returned_by (fun mid final _ => on_client mid final).

(* The returned client is on the path to this very request. Retain the
   actual site, including any outstanding loan and pending digits. *)
Definition ordinary_translation i init es z d :=
  returned_by (fun mid final result =>
    exists value arm site digits theta events source,
      result = Normal value /\ snd mid = (A.outside arm site final,digits) /\
      P.observes i (snd mid) source /\ reached i init theta source /\
      course drawing reply event count (stepping i) theta source events d) i init es z.

Lemma ordinary_exit : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let d := (tau,Running cmd K (src own h)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTablePickedHost.at_table p = true ->
  forall prefix fs mid suffix previous flag s picks held mem args k J rho out next' result,
    let first := at_host i picks held mem (Invoke Translate.system_variant args k) J in
    let x := (previous,(A.outside flag s first,0)) in
    let final := after i rho held out k J result in
    let M := memory (src held mem) in
    es = prefix ++ fs ++ suffix -> runs (Route.initial i init) prefix x ->
    runs x fs mid -> runs mid suffix z -> on_client mid final ->
    B.client_at i final (rho, ends k J (State M next') result) ->
    (exists pc pl goal ds limits G Fs P,
      system_data M (Invoke Translate.system_variant args) pc pl goal ds limits G Fs P /\
      System.emitted_result ds limits G Fs P result) ->
    exists value arm site digits theta events source,
      result = Normal value /\ snd mid = (A.outside arm site final,digits) /\
      P.observes i (snd mid) source /\ reached i init theta source /\
      course drawing reply event count (stepping i) theta source events d.
Proof.
  intros * Ready Ow Fit Earlier Table. intros * Cut Start Body Tail At View Good.
  pose proof (joined_path _ _ _ _ _ Start Body) as Beg.
  destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Beg _ At) as (arm & name & digits & Here).
  assert (Len : List.length (prefix ++ fs) + List.length suffix <= List.length es)
    by (rewrite Cut,!length_app;lia).
  destruct (NativeUnrTableAlive.live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (psi & source & Before & Observed & _).
  destruct (NativeUnrTableCacheOrigin.source_interval i init _ Ready Earlier
    mid suffix z Tail _ _ _ Beg Len Before Observed) as (theta & events & last & Reach & Path & End).
  assert (EndView : B.observes i p last) by exact (proj1 End).
  pose proof (NativeUnrTableReceivers.running_source i tau own h cmd K last EndView) as Final. subst last.
  destruct result as [value|ex].
  - exists value,arm,name,digits,theta,events,source. exact (conj eq_refl (conj Here (conj Observed (conj Reach Path)))).
  - rewrite Here in Observed. destruct digits as [|m].
    2: { destruct Observed as [_ (E & z' & held' & mem' & op & frames & bits & Eq & _)]. discriminate. }
    destruct View as (Raw & Track & _).
    pose proof (NativeUnrTableBuilderFrame.single_view i
      (A.outside arm name (after i rho held out k J (Thrown ex)),0) source
      (rho,Unwound ex J (State (memory (src held mem)) next')) eq_refl eq_refl Observed
      (conj eq_refl (conj Ow (conj Fit (conj Raw Track))))) as Same. subst source.
    destruct Good as (pc & pl & goal & ds & limits & G & Fs & P' & _ & Failure).
    destruct Track as (g & Lead & _).
    pose proof (NativeUnrTableConstraintRange.cleanup_outside_table _
      (NativeUnrTableConstraintRange.cleanup_course _ _ _ _ _ Path g Ow Lead
        (NativeUnrTableConstraintRange.UnwindStorage _ _ _ Failure))) as Quiet.
    exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym Table) Quiet))).
Qed.

Lemma ordinary_before_table : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let d := (tau,Running cmd K (src own h)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTablePickedHost.at_table p = true ->
  forall left, returned_translation i init es z left -> ordinary_translation i init es z d left.
Proof.
  intros * Ready Ow Fit Earlier Table left
    (prefix & fs & mid & suffix & previous & flag & s & pi & picks & held & mem & args & k & J &
     rho & out & next' & result & Cut & Start & Body & Tail & Past & Seen & At & View & Later & Bound & Good).
  exists prefix,fs,mid,suffix,previous,flag,s,pi,picks,held,mem,args,k,J,rho,out,next',result.
  refine (conj Cut (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj _
    (conj View (conj Later (conj Bound Good)))))))))).
  exact (ordinary_exit i init es R b site u tau cmd K own h Ready Ow Fit Earlier Table
    prefix fs mid suffix previous flag s picks held mem args k J rho out next' result Cut Start Body Tail At View Good).
Qed.

Lemma matching_before : forall test i init es z l m,
  l <= m -> returned_matching test i init es z m -> returned_matching test i init es z l.
Proof.
  intros * Short (prefix & fs & mid & suffix & previous & flag & s & pi & picks & held & mem & args & k & J &
    rho & out & d & result & Cut & Start & Body & Tail & Past & Seen & At & View & Later & Bound & Good).
  exists prefix,fs,mid,suffix,previous,flag,s,pi,picks,held,mem,args,k,J,rho,out,d,result.
  exact (conj Cut (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj At (conj View
    (conj Later (conj (Nat.le_trans _ _ _ Short Bound) Good)))))))))).
Qed.

Lemma translation_before : forall i init es z l m,
  l <= m -> returned_translation i init es z m -> returned_translation i init es z l.
Proof. exact (matching_before (fun _ mid final _ => on_client mid final)). Qed.

From CppL Require NativeUnrTableSumCalls NativeUnrCheckReturns.

Definition resolved_request i init n R cmd s :=
  Origin i init n R cmd s /\
  (NativeUnrTableOrigin.mutates cmd = false \/ NativeUnrTableSumCalls.sum_receiver s cmd).

Lemma advance_during : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) -> NativeUnrTablePickedHost.at_table p = true ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  forall target : Prop,
  (resolved_request i init (List.length es) (fst R) cmd (src own h) -> target) ->
  (NativeUnrTableSorted.builder_at_request i init es z own h cmd ->
    Read.pending_during i init es z own h
      (fun size => size = List.length prefix /\
        ~ walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) prefix first) target -> target) ->
  (forall bound, bound <= List.length post -> upcoming_for i init es z
    (fun r tail => List.length tail < bound /\
      (entry_store i init es z (S (List.length post)) previous ->
       entry_store i init es z (S (List.length tail)) r)) ->
    (j = Translate.system_variant -> returned_translation i init es z bound) -> target) ->
  target.
Proof.
  intros * Ready Ow Fit PastRows Demand PriorRows Call. intros * Cut Start Rest Past Seen Safe Inputs target Known Continue Back.
  assert (Free : converting true true i j args <> true).
  { intro Convert. destruct (conversion_shape _ _ _ _ Convert) as [_ [[-> | ->] [arg_p ->]]];
    destruct Inputs as [(pc & pl & goal & ds & limits & G & Fs & P & q & f & sp & before & rest & value & t & Eq & _)|
      (ps & q & pl & sys & v & cert & L & Eq & _)];
      pose proof (f_equal (fun invoke => invoke k) Eq) as CallEq;discriminate. }
  assert (Resume : j = Translate.system_variant -> forall fs mid suffix rho out d result,
    let final := after i rho held out k J result in
    let source := (rho,ends k J (State M d) result) in
    e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> on_client mid final ->
    B.client_at i final source -> next (src held mem) < d ->
    (forall v, result = Normal v -> local_rv i v) ->
    (exists pc pl goal ds limits G Fs P,
      system_data M (Invoke j args) pc pl goal ds limits G Fs P /\ System.emitted_result ds limits G Fs P result) ->
    target).
  { intros SystemCall. intros * Split Body Tail At View Later Local TypedReturn.
    subst j.
    destruct (reply_headers i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand
      prefix e post previous flag s pi picks held mem Translate.system_variant args k J Cut Start Past Seen Safe
      fs mid suffix rho out d result Split Body Tail At View Later
      ltac:(intros v Eq;split;[exact (Local v Eq)|contradiction])) as [Short More].
    refine (Back _ Short (upcoming_map _ _ _ _ _ _ More _) _).
    { intros r tail [Small Keep]. split;[exact Small|]. intros [Clear Old].
      assert (Flat : root_headers (fst mid)).
      { intros addr slot Present. apply (Clear addr slot).
        refine (restored_headers _ _ _ Ready Ow Fit PastRows
          prefix previous flag s picks held mem Translate.system_variant args k J Start Seen fs mid rho out result Body
          _ At _ Present). rewrite Cut,Split,!length_app. lia. }
      destruct (Keep Flat) as [Public Before]. split;[exact Public|].
      intros tree Delivered.
      assert (Path : es = prefix ++ fs ++ suffix) by now rewrite Cut,Split.
      destruct (ordinary_exit i init es R b site u tau cmd K own h Ready Ow Fit PastRows Call
        prefix fs mid suffix previous flag s picks held mem args k J rho out d result
        Path Start Body Tail At View TypedReturn) as (value & arm & site' & digits & theta & events & exit_point & Normal & _).
      assert (Register : forall test : Route.store -> Route.point -> B.point -> ending rv -> Prop,
        test previous mid final result -> returned_matching test i init es z (S (List.length tail))).
      { intros test Accept. exists prefix,fs,mid,suffix,previous,flag,s,pi,picks,held,mem,args,k,J,rho,out,d,result.
        exact (conj Path (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj Accept
          (conj View (conj Later (conj Small TypedReturn)))))))))). }
      assert (Here : delivered_tree previous mid final result tree).
      { exact (conj At (conj Clear (conj Flat (conj (Before tree Delivered) (ex_intro _ value Normal))))). }
      split;[exact (Register _ Here)|]. intros Nonempty.
      assert (Next : detached (fst previous) = NativeKernelOrderedTable.Leaf ->
        clean_return i init es z (S (List.length tail))).
      { intro Empty. unfold clean_return. apply Register. split;[exact Empty|].
        split;[|exists tree;now split].
        refine (reentry_on_run i mid suffix z final source Ready Ow Fit Tail _ At eq_refl View
          (restored _ _ _ _ _ _ _ _ _ _ _ Safe View Later _)).
        - intros q [st Eq]. cbn [z A.active fst snd] in Eq. injection Eq as _ <-. exact Call.
        - intros v Eq. split;[exact (Local v Eq)|contradiction]. }
      unfold detached in Next. destruct (NativeUnrTableStorage.outgoing (fst previous)) as [prior|];
        [destruct prior|];try exact (Next eq_refl).
      refine (matching_before _ _ _ _ _ _ _ _ (proj2 (Old _ eq_refl) ltac:(discriminate))).
      lia. }
    intros _.
    exists prefix,fs,mid,suffix,previous,flag,s,pi,picks,held,mem,args,k,J,rho,out,d,result.
    split; [now rewrite Cut,Split|].
    exact (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj At (conj View
      (conj Later (conj (Nat.le_refl _) TypedReturn))))))))). }
  destruct Inputs as [(pc & pl & goal & ds & limits & G & Fs & P & Input) | Checker].
  - pose proof Input as (q & f & sp & before & rest & value & t &
      Form & Context & Limits & Locals & Typed & Window & Goal & Valid & Size & Facts).
    pose proof (f_equal (fun invoke => invoke k) Form) as Eq. unfold Translate.system_call in Eq. injection Eq as -> ->.
    destruct (Read.system_read_since i init es z Ready Ow Fit PastRows
      prefix (e::post) previous flag s (turn (actual i)) picks held mem k J pc pl goal ds limits G Fs P
      q f sp before rest value t R b site u tau cmd K own h Cut Start Rest eq_refl Call
      Context Limits Locals Typed Window Goal Valid Size Facts)
      as [Done|[BuilderAt Result]].
    2: destruct (Result PriorRows) as [Done|[Found|Active]].
    3: exact (Known (conj (proj1 Found) (or_introl (proj2 Found)))).
    3: refine (Continue BuilderAt (Read.pending_history _ _ _ _ _ _ _ _ _ _ (fun _ p => p) _ Active)).
    3: intros Done.
    all: destruct Done as (fs & mid & suffix & rho & out & d & result &
      Split & Body & Tail & At & View & Later & Good);
      exact (Resume eq_refl fs mid suffix rho out d result Split Body Tail At View Later (emitted_value _ _ _ _ _ _ _ Good)
        (ex_intro _ pc (ex_intro _ pl (ex_intro _ goal (ex_intro _ ds (ex_intro _ limits (ex_intro _ G
          (ex_intro _ Fs (ex_intro _ P (conj Input Good)))))))))).
  - destruct Checker as (ps & q & pl & sys & v & cert & L & Form & ReadSystem & Shape & Cert & Limit & Size & Valid & Good).
    pose proof (f_equal (fun invoke => invoke k) Form) as Eq. unfold CheckRoot.refutes_call in Eq. injection Eq as -> ->.
    destruct (NativeUnrCheckReturns.checker_before_request i init es R b site u tau cmd K own h
      Ready Ow Fit PastRows Demand (fun _ => PriorRows) prefix e post previous flag s picks held mem k J ps q pl sys v cert L
      Cut Start Rest Seen Safe ReadSystem Shape Cert Limit Size Valid Good) as [[_ KnownRow]|More].
    + exact (Known (conj (proj1 KnownRow) (or_intror (proj2 KnownRow)))).
    + refine (Back _ (le_n _) (upcoming_map _ _ _ _ _ _ More _) ltac:(discriminate)).
      intros r tail [Small Keep]. split;[exact Small|]. intros [Clear Old].
      destruct (Keep Clear) as [Flat Out]. split;[exact Flat|].
      intros tree Held. destruct (Old tree (Out tree Held)) as [Reply First].
      assert (Le : S (List.length tail) <= S (List.length post)) by lia.
      split;[exact (matching_before _ _ _ _ _ _ _ Le Reply)|].
      intros Many. exact (matching_before _ _ _ _ _ _ _ Le (First Many)).
Qed.

Lemma advance_until_return : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) -> NativeUnrTablePickedHost.at_table p = true ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  forall target : Prop,
  (Origin i init (List.length es) (fst R) cmd (src own h) -> target) ->
  (NativeUnrTableSorted.builder_at_request i init es z own h cmd ->
    Read.pending_at i init es z own h target -> target) ->
  (forall bound, bound <= List.length post -> upcoming i init es z bound ->
    (j = Translate.system_variant -> returned_translation i init es z bound) -> target) ->
  target.
Proof.
  intros * Ready Ow Fit PastRows Demand PriorRows Call. intros * Cut Start Rest Past Seen Safe Inputs target Known Continue Back.
  refine (advance_during i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows Call
    prefix e post previous flag s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs target (fun H => Known (proj1 H)) _
    (fun bound le more => Back bound le (upcoming_map _ _ _ _ _ _ more (fun _ _ H => proj1 H)))).
  intros BuilderAt Pending. refine (Continue BuilderAt _).
  exact (Read.pending_history _ _ _ _ _ _ _ (fun _ => True) _ _ (fun _ _ => I) (fun done => done) Pending).
Qed.

Lemma advanced_with_translation : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) -> NativeUnrTablePickedHost.at_table p = true ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd \/
  exists bound, bound <= List.length post /\ upcoming i init es z bound /\
    (j = Translate.system_variant -> returned_translation i init es z bound).
Proof.
  intros * Ready Ow Fit PastRows Demand PriorRows Call. intros * Cut Start Rest Past Seen Safe Inputs.
  refine (advance_until_return i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows Call
    prefix e post previous flag s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs _ _ _ _).
  - intros Found. now left.
  - intros At Pending. right;left. exact (conj At (Read.pending_forget _ _ _ _ _ _ _ Pending)).
  - intros bound Short Next Comes. right;right. exists bound. now split.
Qed.

Lemma advance_from_inputs : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) -> NativeUnrTablePickedHost.at_table p = true ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd \/
  upcoming i init es z (List.length post).
Proof.
  intros * Ready Ow Fit PastRows Demand PriorRows Call. intros * Cut Start Rest Past Seen Safe Inputs.
  destruct (advanced_with_translation i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows Call
    prefix e post previous flag s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs)
    as [Done|[Found|(bound & Short & Next & _)]];[now left|right;now left|].
  right;right. exact (upcoming_before _ _ _ _ _ _ Short Next).
Qed.

Lemma advance_entry : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) -> NativeUnrTablePickedHost.at_table p = true ->
  forall prefix e post previous flag s pi picks held mem j args k J,
  let c := Invoke j args k in let first := at_host i picks held mem c J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running c J (src held mem)) in
  let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init pi now -> B.observes i first now -> kept true i (snd now) ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd \/
  upcoming i init es z (List.length post) \/ completed i x (Invoke j args) k J held mem z (e :: post) (upcoming i init es z (List.length post)).
Proof.
  intros * Ready Ow Fit PastRows Demand PriorRows Call. intros * Cut Start Rest Past Seen Safe Inputs.
  destruct (advance_from_inputs i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows Call
    prefix e post previous flag s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs)
    as [Found|[Active|More]]; [now left|right;now left|right;right;now left].
Qed.

Definition guarded_entry i init es z size :=
  exists prefix entry suffix previous flag st pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let now := (picks,Running c J (src held mem)) in
    es = prefix ++ entry :: suffix /\ List.length prefix = size /\
    runs (Route.initial i init) prefix (previous,(A.outside flag st first,0)) /\
    runs (previous,(A.outside flag st first,0)) (entry :: suffix) z /\
    reached i init pi now /\ B.observes i first now /\ kept true i (snd now) /\
    boundary j /\ bound_call (memory (src held mem)) j args /\ entry_store i init es z (S (List.length suffix)) previous.

Definition resumed_after i init es z d size :=
  ordinary_translation i init es z d (List.length es - size) /\ guarded_entry i init es z size.

(* A completed call can contribute to the current request only by
   handing a result back to its public continuation. Shorten the
   actual suffix, preserving all the picks and the very same store. *)
Lemma request_during : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  forall target : Prop,
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    bound_call M j args ->
    ((j = Translate.system_variant /\ flag = false /\
      walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) prefix first) \/
     (NativeUnrTablePickedHost.at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target) -> target) ->
  (resolved_request i init (List.length es) (fst R) cmd (src own h) -> target) ->
  (NativeUnrTablePickedHost.at_table p = true ->
    NativeUnrTableSorted.builder_at_request i init es z own h cmd ->
    Read.pending_during i init es z own h
      (fun size => returned_translation i init es z (List.length es - size) /\
        guarded_entry i init es z size) target -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other Known Continue.
  assert (Go : forall left, NativeUnrTablePickedHost.at_table p = true ->
    returned_translation i init es z left ->
    upcoming_for i init es z (fun r post => List.length post < left /\ entry_store i init es z (S (List.length post)) r) -> target).
  { intros left. induction left as [left IH] using lt_wf_ind.
    intros Table EarlierCall (prefix & e & post & prev & flag & s & pi & picks & held & mem & j & args & k & J &
      Cut & Start & Rest & Past & Seen & Safe & Hit & Short & Clear).
    refine (Other _ _ _ _ _ _ pi _ _ _ _ _ _ _ Cut Start Rest Past Seen Safe Hit
      (entered_call i init pi picks held mem j args k J Ow Check Past Seen Safe Hit)
      (or_intror (conj Table (translation_before _ _ _ _ _ _ Short EarlierCall))) _).
    intros At Inputs.
    refine (advance_during i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows At
      prefix e post prev flag s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs
      target Known _ _).
    { intros BuilderAt Pending. refine (Continue At BuilderAt _).
      refine (Read.pending_history _ _ _ _ _ _ _ _ _ _ _ (fun done => done) Pending).
      intros size [-> _]. split.
      - refine (translation_before _ _ _ _ _ _ _ EarlierCall).
        rewrite Cut,length_app. cbn [List.length]. lia.
      - exists prefix,e,post,prev,flag,s,pi,picks,held,mem,j,args,k,J.
        exact (conj Cut (conj eq_refl (conj Start (conj Rest (conj Past (conj Seen (conj Safe (conj Hit
          (conj (entered_call i init pi picks held mem j args k J Ow Check Past Seen Safe Hit) Clear))))))))). }
    intros bound Tight More Return.
    assert (Lt : bound < left) by exact (Nat.le_lt_trans _ _ _ Tight Short).
    refine (IH _ Lt At _ (upcoming_map _ _ _ _ _ _ More (fun _ _ H => conj (proj1 H) (proj2 H Clear)))).
    destruct (Pos.eq_dec j Translate.system_variant) as [SystemCall|OtherCall].
    - exact (Return SystemCall).
    - exact (translation_before _ _ _ _ _ _ (Nat.lt_le_incl _ _ Lt) EarlierCall). }
  destruct (first_translation i init Ready Ow Fit Check es R b site u tau cmd K own h Run Demand)
    as (prev & s & prefix & e & post & pi & picks & j & args & k & J & held & mem &
      Cut & Start & Rest & Walk & Past & Seen & Safe & Hit & Id & Clear & Empty).
  refine (Other _ _ _ _ false _ pi _ _ _ _ _ _ _ Cut Start Rest Past Seen Safe Hit
    (entered_call i init pi picks held mem j args k J Ow Check Past Seen Safe Hit)
    (or_introl (conj Id (conj eq_refl Walk))) _).
  intros At Inputs.
  refine (advance_during i init es R b site u tau cmd K own h Ready Ow Fit PastRows Demand PriorRows At
    prefix e post prev false s pi picks held mem j args k J Cut Start Rest Past Seen Safe Inputs
    target Known _ _).
  { intros BuilderAt Pending. refine (Continue At BuilderAt _).
    refine (Read.pending_history _ _ _ _ _ _ _ _ _ _ _ (fun done => done) Pending).
    intros size [_ Old]. contradiction. }
  intros bound _ Next Returned.
  assert (Clean : entry_store i init es z (S (List.length post)) prev).
  { split;[exact Clear|]. rewrite Empty. discriminate. }
  exact (Go _ At (Returned Id)
    (upcoming_map _ _ _ _ _ _ Next (fun _ _ H => conj (proj1 H) (proj2 H Clean)))).
Qed.

Lemma request_returning : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  forall target : Prop,
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    bound_call M j args ->
    ((j = Translate.system_variant /\ flag = false /\
      walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) prefix first) \/
     (NativeUnrTablePickedHost.at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target) -> target) ->
  (Origin i init (List.length es) (fst R) cmd (src own h) -> target) ->
  (NativeUnrTablePickedHost.at_table p = true ->
    NativeUnrTableSorted.builder_at_request i init es z own h cmd ->
    Read.pending_at i init es z own h target -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other Known Continue.
  refine (request_during i init es R b site u tau cmd K own h target Ready Ow Fit Check
    Run PastRows Demand PriorRows Other (fun H => Known (proj1 H)) _).
  intros Table BuilderAt Pending. refine (Continue Table BuilderAt _).
  exact (Read.pending_history _ _ _ _ _ _ _ (fun _ => True) _ _ (fun _ _ => I) (fun done => done) Pending).
Qed.

Theorem request_with_returns : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let target := Origin i init (List.length es) (fst R) cmd (src own h) in
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    bound_call M j args ->
    ((j = Translate.system_variant /\ flag = false /\
      walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) prefix first) \/
     (NativeUnrTablePickedHost.at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target) -> target) ->
  (NativeUnrTablePickedHost.at_table p = true ->
    NativeUnrTableSorted.builder_at_request i init es z own h cmd ->
    Read.pending_at i init es z own h target -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other Continue.
  exact (request_returning i init es R b site u tau cmd K own h target Ready Ow Fit Check Run PastRows Demand
    PriorRows Other (fun found => found) Continue).
Qed.

Theorem request_from_activations : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let target := Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd in
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    bound_call M j args ->
    ((j = Translate.system_variant /\ flag = false /\
      walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) prefix first) \/
     (NativeUnrTablePickedHost.at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target) -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other.
  refine (request_returning i init es R b site u tau cmd K own h target Ready Ow Fit Check Run PastRows Demand
    PriorRows Other _ _).
  - intros Found. now left.
  - intros _ At Pending. right. exact (conj At (Read.pending_forget _ _ _ _ _ _ _ Pending)).
Qed.

Theorem request_from_inputs : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let target := Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd in
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    bound_call M j args ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target) -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other.
  refine (request_from_activations i init es R b site u tau cmd K own h Ready Ow Fit Check Run PastRows Demand PriorRows _).
  intros * Cut Start Rest Past Seen Safe Hit Bind _ Advance.
  exact (Other _ _ _ _ _ _ pi _ _ _ _ _ _ _ Cut Start Rest Past Seen Safe Hit Bind Advance).
Qed.

Theorem request_by_caller : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  let target := Origin i init (List.length es) (fst R) cmd (src own h) \/ Builder i init es z own h cmd in
  ready i -> owed i -> fit (environment i) -> checking i ->
  runs (Route.initial i init) es z -> Earlier i init (List.length es) ->
  Request i init (List.length es) (fst R) cmd (src own h) ->
  Prior i init (List.length es) ->
  (forall prefix e post previous flag s pi picks held mem j args k J,
    let c := Invoke j args k in let first := at_host i picks held mem c J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running c J (src held mem)) in
    let M := memory (src held mem) in
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init pi now -> B.observes i first now -> kept true i (snd now) -> boundary j ->
    (NativeUnrTablePickedHost.at_table p = true ->
     system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
     target \/ completed i x (Invoke j args) k J held mem z (e :: post) target) -> target) ->
  target.
Proof.
  intros * Ready Ow Fit Check Run PastRows Demand PriorRows Other.
  refine (request_from_inputs i init es R b site u tau cmd K own h Ready Ow Fit Check Run PastRows Demand PriorRows _).
  intros * Cut Start Rest Past Seen Safe Hit _ Progress.
  refine (Other _ _ _ _ _ _ pi _ _ _ _ _ _ _ Cut Start Rest Past Seen Safe Hit _).
  intros At Inputs. left. exact (Progress At Inputs).
Qed.
