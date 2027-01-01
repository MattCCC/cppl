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

From CppL Require NativeUnrTableConstraintRange NativeUnrBufferClient NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableStable.
From CppL Require Import NativeUnrTableFreshTerms NativeUnrTableExpressionFrame NativeUnrTableRevisit
  NativeUnrTableSecured NativeUnrTableAddressPath.
Local Abbreviation store_of := NativeUnrOpaque.store_of.

Lemma header_age : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall es r v, List.length es <= n -> runs (initial i init) es (r,v) ->
  forall p q, In (p,q) (headers (fst r)) -> root p < P.clock v.
Proof.
  intros * Ready Ow Fit Earlier.
  refine (routed_induction i init n Ready Ow Fit Earlier (fun r v =>
    forall p q, In (p,q) (headers (fst r)) -> root p < P.clock v) _ _).
  - intros p q [].
  - intros pre pi r v d e t w Lt Run Past View Old Step p q New.
    destruct (NativeUnrTableConstraintRange.header_created _ _ _ _ _ _ _ _ _ View Step New)
      as [Prior|(_ & Bound & _)];[|exact Bound].
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step
      (Earlier pi pre r v d Lt Run Past View)) as (fs & z & During & After & _).
    pose proof (proj1 (continued _ _ _ _ _ _ _ Ready Past During)) as Advance.
    rewrite (P.on_time _ _ _ View), (P.on_time _ _ _ After) in Advance.
    exact (Nat.lt_le_trans _ _ _ (Old _ _ Prior) Advance).
Qed.

Lemma opening_state : forall i r v d t w d' a val,
  P.observes i v d -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
  P.observes i w d' -> opens_slot a r v (BeginCell val) t ->
  P.clock v = a /\ a < count d' /\
  exists s, store_of (snd d') = Some s /\ lookup a (memory s) = Some (Cell 0 val).
Proof.
  intros i [R old] [[ac c rs u] n] d t w d' a val Before Step After
    (b & site & E & tau & value & k & K & own & h & Eq & Root & Same & _).
  cbn [fst A.active] in Eq. subst ac a. injection Same as <-.
  destruct n as [|n].
  2: { destruct (P.pending_tick _ _ _ _ (proj2 Before)) as (z & Tick & _). discriminate Tick. }
  destruct Before as [Base [See _]]. cbn [A.client_point] in See,Base. subst c.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  pose proof (running_source _ _ _ _ _ _ _ Base) as Now. subst d.
  destruct Base as (_ & _ & _ & [_ Raw] & _). cbn [snd] in Raw.
  assert (Clean : H.tidy (actual i) own h) by (inversion Raw;assumption).
  pose proof (proj1 (H.tidy_declared (actual i) own val h Clean)) as Free.
  split;[unfold P.clock;cbn [snd fst];rewrite Nat.add_0_r;reflexivity|].
  split;[rewrite (P.on_time _ _ _ After);exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)|].
  destruct old as [[[l r]|] mark];destruct b;injection Step as _ <-.
  all: rewrite (running_source _ _ _ _ _ _ _ (proj1 After)).
  all: eexists;split;[reflexivity|];rewrite NativeUnrBufferClient.declared_view by exact Free.
  all: cbn [memory born lookup];rewrite Nat.eqb_refl;reflexivity.
Qed.

Definition at_depth a m :=
  Place a (match m with 0 => None | S _ => Some 0 end) (List.repeat PSome m).

Lemma nested_header : forall depth a m v p clear,
  outside_at depth v = false ->
  expression (at_depth a m) v = Some (p,clear) ->
  p = terms_at (m + depth) a.
Proof.
  induction depth as [|depth IH];intros a m v p clear Bad Shape.
  - destruct v;try discriminate Bad.
    destruct fields as [|[key val] rest];[discriminate|].
    destruct val;try discriminate. cbn [expression] in Shape.
    destruct (_ && _) eqn:Ok;[|discriminate]. injection Shape as <- _.
    apply andb_true_iff in Ok as [_ Key]. apply Pos.eqb_eq in Key. subst key.
    now rewrite Nat.add_0_r.
  - assert (Next : extend 0 (at_depth a m) PSome = at_depth a (S m)).
    { unfold at_depth, NativeCxxValue.extend. cbn [is_dynamic version root NativeCxxValue.path].
      assert (Path : List.repeat PSome m ++ [PSome] = List.repeat PSome (S m)).
      { change (List.repeat PSome m ++ List.repeat PSome 1 = List.repeat PSome (S m)).
        now rewrite <- List.repeat_app,Nat.add_1_r. }
      rewrite Path. now destruct m. }
    rewrite Nat.add_succ_r. destruct v;try discriminate Bad.
    + destruct o as [v|];[|discriminate Bad].
      cbn [expression] in Shape. rewrite Next in Shape. exact (IH _ _ _ _ _ Bad Shape).
    + destruct good;[|discriminate Bad]. cbn [expression] in Shape.
      rewrite Next in Shape. exact (IH _ _ _ _ _ Bad Shape).
Qed.

Definition installation depth a v R T :=
  let p := terms_at depth a in
  match expression (at_cell a) v with
  | None => addresses T p = None
  | Some (q,clear) =>
      q = p /\ outgoing T = None /\
      match outgoing R,clear with
      | None,false => addresses T p = None
      | _,_ => addresses T p = Some (next (space R)) /\
          table_in (memory (space T)) (next (space R)) 0 (detached R)
      end
  end.

Lemma installed_payload : forall depth a v R,
  outside_at depth v = false -> addresses R (terms_at depth a) = None ->
  owned_heap R -> NativeCxxLogic.below (next (space R)) (memory (space R)) ->
  installation depth a v R (begin_cell R a v).
Proof.
  intros * Bad New Owned Low. unfold installation,begin_cell.
  destruct (expression (at_cell a) v) as [[p clear]|] eqn:Shape.
  - pose proof (nested_header depth a 0 v _ _ Bad Shape) as Eq. subst p.
    split;[reflexivity|]. unfold take_tree,detached.
    destruct (outgoing R) as [tree|] eqn:Tree.
    + split;[reflexivity|]. exact (placed_tree R _ tree Owned Low Tree).
    + destruct clear.
      * split;[exact Tree|]. split;[apply placed_at|apply installed_leaf].
      * exact (conj Tree New).
  - destruct v;try exact New.
    + destruct (Pos.eqb_spec c C_Builder) as [->|Other];[destruct depth;discriminate Bad|exact New].
    + destruct depth;discriminate Bad.
Qed.

Definition carries_depth a depth v R T U :=
  outside_at depth v = false /\ installation depth a v R T /\
  addresses U (terms_at depth a) = addresses T (terms_at depth a) /\
  (empty_terms_at depth T a -> empty_terms_at depth U a).

Lemma payload_path : forall i init es z a depth v pre R y T w post,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  es = pre ++ BeginCell v :: post -> runs (initial i init) pre (R,y) ->
  stepP (R,y) = Some (BeginCell v,(T,w)) ->
  runs (T,w) post z -> opens_slot a R y (BeginCell v) T ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists s x, store_of (snd last) = Some s /\ lookup a (memory s) = Some (Cell 0 x) /\
      outside_at depth x = false) ->
  carries_depth a depth v (fst R) (fst T) (fst (fst z)).
Proof.
  intros * Ready Ow Fit Earlier Prior Cut Prefix Step Run Open End.
  assert (Len : List.length (pre ++ [BeginCell v]) + List.length post <= List.length es)
    by (rewrite Cut,!length_app;cbn [List.length];lia).
  assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step
    (Earlier pi pre R y d Lt Prefix Past View)) as (fs & d' & During & After & _).
  destruct (continued _ _ _ _ _ _ _ Ready Past During) as [_ [rho Next]].
  destruct (opening_state _ _ _ _ _ _ _ _ _ View Step After Open) as (Clock & Old & first & Here & Slot).
  set (p := terms_at depth a).
  destruct (expression_interval depth _ _ _ Ready Ow Earlier _ _ _ Run _ _ _ a 0
    (fun x => addresses (fst (fst x)) p = addresses (fst T) p)
    Through Len Next After Old End)
    as (_ & first' & h & val & Store & Get & Bound & Same).
  - intros front r node e t tail last s L _ Short Start Tick Observed Saved Lookup
      [Clear|(b & site & E & tau & m & x & Active)] Keep.
    + transitivity (addresses (fst r) p);[exact (entry_step _ _ _ _ _ _ Tick Clear)|exact Keep].
    + destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Tick Active)
        as [Eq|[_ (out & _ & Eq)]];change (addresses (fst t) p = addresses (fst T) p);
        rewrite Eq;exact Keep.
  - rewrite Here in Store. injection Store as <-. rewrite Slot in Get. injection Get as <- <-.
    destruct (Same eq_refl) as [Bad Hold]. split;[exact Bad|]. split.
    + assert (Previous : receivers_before i init (List.length pre)).
      { intros fs' Bound'. exact (Prior fs' (Nat.lt_trans _ _ _ Bound' Lt)). }
      destruct (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache)
        i init Ready Ow Fit pre R _ Previous
        (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Prefix) as [Owned _].
      assert (Empty : addresses (fst R) p = None).
      { unfold addresses. destruct (find _ _) as [[q slot]|] eqn:Found;[|reflexivity].
        apply find_some in Found as [Member Match].
        pose proof (header_age _ _ _ Ready Ow Fit Earlier pre R y
          (Nat.lt_le_incl _ _ Lt) Prefix _ _ Member) as Small.
        cbn [snd] in Clock. rewrite Clock in Small. pose proof (same_root _ _ Match) as Eq.
        change (root q = a) in Eq. lia. }
      destruct Open as (b & site & E & tau & V & k & K & own & h & _ & _ & Eq & Phys).
      injection Eq as <-. rewrite Phys. exact (installed_payload _ _ _ _ Bad Empty Owned
        (proj2 (numbered_run _ _ _ _ _ Prefix))).
    + split;[exact (Hold eq_refl)|].
      exact (proj2 (proj2 (leaf_path depth _ _ _ Ready Ow Fit Earlier Prior _ _ _ Run
        _ _ _ _ Through Len Next After Old End))).
Qed.

Definition routed_headers i init es (z : point) :=
  exists tau q f K own h,
    let target := ((actual i,(tau,H.PRunning (Load q f) K own h)) : B.point) in
    (exists site, snd (A.active (fst (snd z))) = AtClient site target) /\
    (next (store_at i) <= root q ->
      exists prefix r v val t w post, es = prefix ++ BeginCell val :: post /\
        runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (BeginCell val,(t,w)) /\
        runs (t,w) post z /\ opens_slot (root q) r v (BeginCell val) t /\
        forall body depth, lookup (root q) (memory (src own h)) = Some (Cell 0 body) ->
          outside_at depth body = false ->
          carries_depth (root q) depth val (fst r) (fst t) (fst (fst z))).

Theorem charged_headers : forall i init es R b site u tau q f K own h,
  let p := ((actual i,(tau,H.PRunning (Load q f) K own h)) : B.point) in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> allocated i init es z ->
  routed_headers i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (rho & q' & g & F & held & saved & [old At] & Decl).
  unfold z,p in At. injection At as <- <- <- <- <- <- <-.
  exists tau,q,f,K,own,h. split;[now exists site|]. intro Fresh.
  destruct (proj2 (Decl Fresh)) as (prefix & r & node & event & t & w & post & Cut & Start & Step & End & Open).
  pose proof Open as (flag & name & E & picks & payload & k & J & owner & M & _ & _ & -> & _).
  exists prefix,r,node,payload,t,w,post.
  refine (conj Cut (conj Start (conj Step (conj End (conj Open _))))).
  intros body depth Get Bad.
  refine (payload_path i init es _ _ depth _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior
    Cut Start Step End Open _).
  intros last Observed. rewrite (running_source _ _ _ _ _ _ _ (proj1 Observed)).
  split;[|do 2 eexists;exact (conj eq_refl (conj Get Bad))].
  intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get))).
Qed.
