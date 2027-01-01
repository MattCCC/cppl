From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCopyReceipt NativeUnrBufferJoin NativeUnrTableBufferFrame.
From CppL Require NativeUnrBufferClosures NativeUnrBufferStack NativeUnrBufferActive NativeUnrBufferUnwind
  NativeUnrBufferAgreement NativeUnrTableSorted.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).


Definition outer_frames x :=
  match x with
  | H.PRunning _ K _ _ | H.PUnwound _ K _ _ => K
  | H.PInside m _ => H.p_frames m
  | H.PStopped _ => [] end.
Definition saved_frames (v : P.point) :=
  match snd (A.active (fst v)) with
  | AtSite _ p | AtClient _ p => outer_frames (snd (snd p))
  | AtText _ wait _ _ => H.p_frames (saved_call wait)
  end.

Lemma sent_frames : forall s p wait x, dispatch_site s p = Some (wait,x) ->
  H.p_frames (saved_call wait) = outer_frames (snd (snd p)).
Proof.
  intros s [E [sigma [c K own h| | |]]] wait initial Send;try discriminate.
  destruct c;try discriminate Send. cbn [dispatch_site snd] in Send.
  unfold iterator_site,query_site,insert_site,term_site in Send.
  all: repeat lazymatch type of Send with
  | (match ?v with _ => _ end = _) => destruct v;try discriminate Send
  end.
  all: injection Send as <- _;reflexivity.
Qed.

Lemma received_frames : forall E wait final site back,
  receive E wait final = Some (site,back) ->
  outer_frames (snd (snd back)) = H.p_frames (saved_call wait).
Proof.
  intros E wait [m tau code|] site back Receive;[|discriminate].
  destruct code as [| |result];try discriminate.
  destruct result;try discriminate.
  all: cbn [receive receive_site] in Receive;unfold resume_site in Receive;
    destruct (read_end _ _ _) as [[[saved r] digits]|];[|discriminate];
    injection Receive as _ <-;destruct r;reflexivity.
Qed.

Definition accessible v :=
  match v with H.PRunning (Enter (Automatic _) _) _ _ _ => False | _ => True end.

Lemma client_push : forall E sigma raw e q a,
  B.stepP (E,(sigma,raw)) = Some (e,q) ->
  accessible raw -> In (Automatic a) (outer_frames (snd (snd q))) ->
  In (Automatic a) (outer_frames raw) \/
  exists v k K own h, raw = H.PRunning (Begin v k) K own h /\ a = next (client h).
Proof.
  intros * Step Permit Seen.
  unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd] in Step.
  destruct (H.pstep _ _ _ _ _ _ _ _) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as <- <-. cbn [snd] in Seen.
  destruct raw as [c K own h|ex K own h|m x|o];cbn [H.pstep] in Move;try discriminate.
  - destruct c;cbn [H.pperform] in Move;
      repeat match type of Move with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold H.pwrong in Move;injection Move as _ <-;cbn [outer_frames In] in Seen;
      try solve [contradiction|left;exact Seen|left;right;exact Seen|left;destruct Seen as [Bad|Ok];[discriminate|exact Ok]].
    + destruct Seen as [Eq|Old];[right|now left]. injection Eq as <-. do 5 eexists. now split.
    + destruct Seen as [Eq|Old];[subst;contradiction|now left].
  - unfold H.punwind in Move.
    repeat match type of Move with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold H.pwrong in Move;injection Move as _ <-;cbn [outer_frames In] in Seen;
      try contradiction;left;right;first [exact Seen|destruct Seen as [Bad|Ok];[discriminate|exact Ok]].
  - destruct x as [| |[| | |]];cbn [H.pleave] in Move;
      repeat match type of Move with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold H.pwrong in Move;try discriminate;injection Move as _ <-;cbn [outer_frames In] in Seen;
      try contradiction;try (left;exact Seen).
    all: match type of Seen with context [H.inside _ ?r] =>
      destruct r as [| |[| | |]];try contradiction;left;exact Seen end.
Qed.

Lemma running_permit : forall i b site E sigma raw c rs u m d,
  P.observes i (A.Point (b,AtClient site (E,(sigma,raw))) c rs u,m) d ->
  accessible raw.
Proof.
  intros * View. destruct raw as [cmd K own h| | |];try exact I.
  destruct cmd;try exact I. destruct f;try exact I.
  destruct m as [|m].
  - destruct View as [Base [Same _]]. cbn [A.client_point] in Base,Same. subst c.
    pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
    pose proof (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ Base) as Now. subst d.
    destruct Base as (_ & Ow & _ & _ & G & Run & _).
    destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) as (guard & _ & fresh & [Bad _] & _). exact Bad.
  - destruct (proj2 View) as (Ep & tau & own' & h' & cmd' & K' & bits & Eq & _). discriminate.
Qed.

Definition opens_slot a (r : NativeUnrTableRouting.store) (v : P.point) e (t : NativeUnrTableRouting.store) :=
  exists b s E sigma val k K own h,
    A.active (fst v) = (b,AtClient s (E,(sigma,H.PRunning (Begin val k) K own h))) /\
    a = next (client h) /\ e = BeginCell val /\ fst t = begin_cell (fst r) a val.

Lemma frame_transfer : forall i r v d e t w a,
  P.observes i v d -> stepP (r,v) = Some (e,(t,w)) ->
  In (Automatic a) (saved_frames w) -> In (Automatic a) (saved_frames v) \/ opens_slot a r v e t.
Proof.
  intros * View Step Live.
  destruct (picked _ _ _ _ _ Step) as (x & Pick & One).
  pose proof (loan_transition _ _ _ One) as Loan.
  destruct w as [[[b' target] y notes replies] ticks].
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    cbn [segment_step] in Loan.
    destruct (launch_site s p) as [[[j wait] ctx]|] eqn:Go;[|discriminate].
    destruct (context_at s wait);[|discriminate].
    match type of Loan with context [match ?r with _ => _ end] => destruct r end;[|discriminate].
    injection Loan as <- _ <-. subst v. left.
    unfold launch_site in Go. destruct (dispatch_site s p) as [[m z]|] eqn:Send;[|discriminate].
    destruct (tstep _ _ _) as [[ev y']|];[|discriminate]. injection Go as _ <- _.
    cbn [saved_frames fst snd A.active] in Live. now rewrite (sent_frames _ _ _ _ Send) in Live.
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs u] m];[destruct m;[exact (False_rect _ (proj2 View))|exact (False_rect _ View)]| |].
    + cbn [fst A.active loan_step] in Loan. left.
      destruct (segment_step _) as [[ev segment']|] eqn:Inner;[|discriminate].
      injection Loan as -> _ ->. cbn [segment_step] in Inner.
      destruct (table_step E ctx st) as [[j final]|];[|discriminate].
      unfold deliver in Inner. destruct (receive E wait final) as [[site back]|] eqn:Receive.
      * injection Inner as _ <-. cbn [saved_frames fst snd A.active] in Live.
        now rewrite (received_frames _ _ _ _ _ Receive) in Live.
      * injection Inner as _ <-. exact Live.
    + pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & Move).
      destruct p as [E [sigma raw]].
      pose proof (running_permit _ _ _ _ _ _ _ _ _ _ _ View) as Permit.
      destruct (client_push _ _ _ _ _ _ Move Permit Live) as [Old|(val & k & K & own & h & -> & ->)].
      * now left.
      * right. destruct r as [R mark].
        exists b,s,E,sigma,val,k,K,own,h. split;[reflexivity|]. split;[reflexivity|].
        exact (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step).
Qed.

Definition physical_birth i init es z a :=
  exists prefix r v e t w post, es = prefix ++ e :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (e,(t,w)) /\
    runs (t,w) post z /\ opens_slot a r v e t.

Lemma declared_slot : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  runs (initial i init) es z -> In (Automatic a) (saved_frames (snd z)) ->
  physical_birth i init es z a.
Proof.
  intros * Ready Ow Fit Earlier Path Live.
  assert (Go : forall x fs y, runs x fs y -> forall pre pi d,
      runs (initial i init) pre x -> es = pre ++ fs -> y = z ->
      reaches drawing reply event count (stepping i) pi (begun i init) d ->
      P.observes i (snd x) d ->
      In (Automatic a) (saved_frames (snd x)) \/ physical_birth i init es z a).
  { intros * Run. induction Run as [x|[r v] e [t w] fs y One Rest IH];
      intros pre pi d Before Cut Eq Past View.
    - subst x. now left.
    - assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
      destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One
        (Earlier pi pre r v d Lt Before Past View)) as (events & d' & Body & Seen & _).
      destruct (continued _ _ _ _ _ _ _ Ready Past Body) as [_ [rho Next]].
      destruct (IH _ _ _ (one_more _ _ _ _ _ Before One)
        ltac:(rewrite Cut,<- app_assoc;reflexivity) Eq Next Seen) as [Frame|Decl];[|now right].
      destruct (frame_transfer _ _ _ _ _ _ _ _ View One Frame) as [Old|Start];[now left|right].
      exists pre,r,v,e,t,w,fs. rewrite <- Eq. exact (conj Cut (conj Before (conj One (conj Rest Start)))). }
  destruct (Go _ _ _ Path [] (reply_at (actual i)) (begun i init) (Stay _ _ _ _) eq_refl
    eq_refl (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as [[]|Done]. exact Done.
Qed.

Definition allocated i init es (z : point) :=
  exists tau q f K own h,
    let target := ((actual i,(tau,H.PRunning (Load q f) K own h)) : B.point) in
    (exists site, snd (A.active (fst (snd z))) = AtClient site target) /\
    (next (store_at i) <= root q ->
       In (Automatic (root q)) K /\ physical_birth i init es z (root q)).

Theorem charged_slot : forall i init es R b site u tau q f K own h,
  let p := ((actual i,(tau,H.PRunning (Load q f) K own h)) : B.point) in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> NativeUnrBufferDefinitions.checking i -> owed i -> fit (environment i) ->
  earlier i init (List.length es) -> runs (initial i init) es z ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  allocated i init es z.
Proof.
  intros * Ready Check Ow Fit Earlier Run
    (v & l & term & ds & k & after & r & w & op & addr & picks & held & mem & J & Read & _).
  exists tau,q,f,K,own,h. split;[now exists site|]. intro Fresh.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) (le_n _) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  assert (Seen : B.observes i p source) by exact (proj1 View).
  pose proof (running_source i tau own h (Load q f) K source Seen) as Eq. subst source.
  destruct Seen as (_ & _ & _ & _ & G & Led & _).
  unfold fetch in Read. destruct (lookup _ _) as [cl|] eqn:Found;[|discriminate].
  pose proof (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found)) as CellAt.
  pose proof (NativeUnrBufferActive.prefix_names i G _ Ow Led) as Layout.
  cbn [NativeUnrBufferActive.active_names snd] in Layout.
  rewrite Layout in CellAt. apply in_app_or in CellAt as [Slot|Old].
  - pose proof (NativeUnrBufferActive.active_slot _ _ Slot) as Holds. split;[exact Holds|].
    exact (declared_slot _ _ _ _ _ Ready Ow Fit Earlier Run Holds).
  - exfalso. exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ Fresh
      (NativeUnrBufferActive.checking_below i Check Ow _ Old))).
Qed.
