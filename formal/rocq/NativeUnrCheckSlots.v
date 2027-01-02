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
  NativeUnrTableCacheTag NativeUnrTableStable NativeUnrBufferEvidence NativeUnrBufferReview.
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

Lemma opening_state_with : forall i r v d t w d' a val,
  P.observes i v d -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
  P.observes i w d' -> opens_slot a r v (BeginCell val) t ->
  P.clock v = a /\ a < count d' /\
  exists s, store_of (snd d') = Some s /\ lookup a (memory s) = Some (Cell 0 val) /\
    (forall G, led i G d -> NativeUnrTableCacheTag.declared_value i a val d').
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
  all: split;[cbn [memory born lookup];rewrite Nat.eqb_refl;reflexivity|].
  all: intros G Run;exists G,tau,k,K,(src own h);split;[exact Run|];split;reflexivity.
Qed.

Lemma opening_state : forall i r v d t w d' a val,
  P.observes i v d -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
  P.observes i w d' -> opens_slot a r v (BeginCell val) t ->
  P.clock v = a /\ a < count d' /\
  exists s, store_of (snd d') = Some s /\ lookup a (memory s) = Some (Cell 0 val).
Proof.
  intros * Before Step After Open.
  destruct (opening_state_with _ _ _ _ _ _ _ _ _ Before Step After Open)
    as (Clock & Old & first & Here & Slot & _).
  split;[exact Clock|]. split;[exact Old|]. exists first. now split.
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

From CppL Require Import NativeUnrTableWriteFrame NativeUnrTableFieldFrame
  NativeUnrTableRegionUpdate NativeUnrTableReclamation NativeUnrTableCacheTag NativeUnrTableLoanGuard.
From CppL Require NativeUnrTableDonors.

Lemma nested_loan : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e w old p out q a depth, List.length pre < n ->
  runs (initial i init) pre (r,v) ->
  A.active (fst v) = (true,AtClient old p) -> writes_site v e w out ->
  addresses (fst r) (terms_at (S depth) a) = Some q ->
  slot out <> q /\ saves_except (fst r) out (slot out).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run On (back & After & How) Addr.
  rewrite On in How. destruct How as (l & val & _ & _ & _ & Put).
  assert (Prev : receivers_before i init (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit pre r v Prev
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned Guard].
  rewrite On in Guard. destruct (Guard eq_refl) as [(Got & Plain & _ & Term) Space].
  split.
  - intro Same. destruct (receiver_table _ _ _ (directory_owned _ Owned) Got) as (g & tree & Header).
    rewrite <- Space in Header.
    destruct (write_nodes _ _ _ _ _ _ Put Header) as (z & InTree & _ & _ & Eq).
    rewrite <- Same,Eq in Addr.
    pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Got) as Match.
    pose proof (NativeUnrTableDonors.place_paths _ _ Match) as Nested.
    unfold term_place in Term. rewrite Nested in Term. destruct Term;discriminate.
  - exact (proj1 (write_owned _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Run)) Got Plain Space Put)).
Qed.

Definition nested_table depth a q g t R :=
  addresses R (terms_at (S depth) a) = Some q /\ table_in (memory (space R)) q g t.

Lemma nested_step : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w depth a q tag tree,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) ->
  (leaves_entry (terms_at (S depth) a) v e \/
    exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  nested_table depth a q tag tree (fst r) -> nested_table depth a q tag tree (fst t).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step Idle [Start Table].
  destruct Idle as [Idle|(b & s & E & tau & m & x & On)].
  2: { destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Step On) as [Eq|[-> (out & Wrote & Eq)]];
         rewrite Eq;split;try exact Start;try exact Table.
       destruct (nested_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Run On Wrote Start)
         as [Apart Safe].
       exact (saved_table _ _ _ _ _ _ _ Safe Start (not_eq_sym Apart) Table). }
  assert (Kept : (forall site, writes_site v e w site ->
      slot site <> q \/ memory (node_store site) = memory (space (fst r))) ->
      nested_table depth a q tag tree (fst t)).
  { intro Other. destruct (table_step_frame launched_cache _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
      Lt Run Step Start Table (conj (or_introl Idle) Other)) as [Addr [Safe _]].
    exact (conj Addr Safe). }
  apply Kept. intros out Write.
  destruct (client_or_member _ _ _ _ _ Step) as [[_ [_ Client]]|(s & Wrote & Save & b & E & wait & ctx & st & Text)].
  { left. destruct (Client out Write) as (old & p & On).
    exact (proj1 (nested_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Run On Write Start)). }
  destruct (Nat.eq_dec (slot out) q) as [Slot|Apart];[|now left].
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
  destruct Write as (back & After & How).
  unfold in_text in Source. rewrite Text in Source,How.
  assert (Receive : exists final, table_step E ctx st = Some (e,final) /\
         receive E wait final = Some (out,back)) by (destruct b;exact How).
  destruct Receive as (final & One & Back).
  destruct Source as (prefix & u & node & site & events & Short & Head & Mem & Call & Found & Course).
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
    as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
  rewrite Caller in Call,Found,Course,Base. rewrite <- Mem in Start,Found |- *.
  destruct (mutates (Invoke id args k)) eqn:Mut.
  - destruct (write_at_generation i (fst u) tau own h K _ _ _ _ site events E wait ctx st final out back
      Base Link Mut Found Course Back) as (p & Addr & Obj & _).
    rewrite Slot in Addr. pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Start Addr) as Same.
    pose proof (NativeUnrTableDonors.place_paths _ _ Same) as Nested.
    destruct Obj as [_ Direct]. rewrite Nested in Direct.
    inversion Direct as [|? ? [f Impossible] _]. discriminate.
  - right. assert (End : segment_step (AtText E wait ctx st) = Some (e,AtClient out back)).
    { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Back. }
    pose proof (include_return _ _ _ _ _ Course End) as Path.
    pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
    destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
    exact (proj1 (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Mut Found Path)).
Qed.

Definition nested_retained depth a T U :=
  forall k, depth = S k -> forall q g t, nested_table k a q g t T ->
    nested_table k a q g t U.

Definition carries_depth a depth v R T U :=
  outside_at depth v = false /\ installation depth a v R T /\
  addresses U (terms_at depth a) = addresses T (terms_at depth a) /\
  (empty_terms_at depth T a -> empty_terms_at depth U a) /\
  nested_retained depth a T U.

Lemma opening_route_with : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix r v val t w post a, es = prefix ++ BeginCell val :: post ->
    runs (initial i init) prefix (r,v) -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
    opens_slot a r v (BeginCell val) t ->
    List.length (prefix ++ [BeginCell val]) + List.length post <= List.length es /\
    List.length prefix < List.length es /\ runs (initial i init) (prefix ++ [BeginCell val]) (t,w) /\
    exists rho d first, reaches drawing reply event count (stepping i) rho (begun i init) d /\
      P.observes i w d /\ P.clock v = a /\ a < count d /\ store_of (snd d) = Some first /\
      lookup a (memory first) = Some (Cell 0 val) /\
      NativeUnrTableCacheTag.declared_value i a val d.
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Beg Step Open.
  assert (Len : List.length (prefix ++ [BeginCell val]) + List.length post <= List.length es)
    by (rewrite Cut,!length_app;cbn [List.length];lia).
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  pose proof (one_more _ _ _ _ _ Beg Step) as Through.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step
    (Earlier pi prefix r v d Lt Beg Past View)) as (fs & d' & During & After & _).
  destruct (continued _ _ _ _ _ _ _ Ready Past During) as [_ [rho Next]].
  destruct (opening_state_with _ _ _ _ _ _ _ _ _ View Step After Open) as (Clock & Old & first & Here & Slot & Born).
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Past) as (xs & Front).
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Front _ (LedFirst i init)) as [G Led].
  refine (conj Len (conj Lt (conj Through _))). exists rho,d',first.
  exact (conj Next (conj After (conj Clock (conj Old (conj Here (conj Slot (Born G Led))))))).
Qed.

Lemma opening_route : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix r v val t w post a, es = prefix ++ BeginCell val :: post ->
    runs (initial i init) prefix (r,v) -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
    opens_slot a r v (BeginCell val) t ->
    List.length (prefix ++ [BeginCell val]) + List.length post <= List.length es /\
    List.length prefix < List.length es /\ runs (initial i init) (prefix ++ [BeginCell val]) (t,w) /\
    exists rho d first, reaches drawing reply event count (stepping i) rho (begun i init) d /\
      P.observes i w d /\ P.clock v = a /\ a < count d /\ store_of (snd d) = Some first /\
      lookup a (memory first) = Some (Cell 0 val).
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Beg Step Open.
  destruct (opening_route_with _ _ es Ready Ow Fit Earlier _ _ _ _ _ _ _ _ Cut Beg Step Open)
    as (Len & Lt & Through & rho & d & first & Next & After & Clock & Old & Here & Slot & _).
  refine (conj Len (conj Lt (conj Through _))). exists rho,d,first.
  exact (conj Next (conj After (conj Clock (conj Old (conj Here Slot))))).
Qed.

Lemma birth_installation : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a depth v pre R y T, List.length pre < n -> runs (initial i init) pre (R,y) ->
  opens_slot a R y (BeginCell v) T -> P.clock y = a -> outside_at depth v = false ->
  installation depth a v (fst R) (fst T).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Prefix Open Clock Bad.
  set (p := terms_at depth a).
  assert (Previous : receivers_before i init (List.length pre)).
  { intros fs' Bound'. exact (Prior fs' (Nat.lt_trans _ _ _ Bound' Lt)). }
  destruct (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    i init Ready Ow Fit pre R _ Previous
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Prefix) as [Owned _].
  assert (Empty : addresses (fst R) p = None).
  { unfold addresses. destruct (find _ _) as [[q slot]|] eqn:Found;[|reflexivity].
    apply find_some in Found as [Member Match].
    pose proof (header_age _ _ _ Ready Ow Fit Earlier pre R y
      (Nat.lt_le_incl _ _ Lt) Prefix _ _ Member) as Small.
    rewrite Clock in Small. pose proof (same_root _ _ Match) as Eq.
    change (root q = a) in Eq. lia. }
  destruct Open as (b & site & E & tau & V & k & K & own & h & _ & _ & Eq & Phys).
  injection Eq as <-. rewrite Phys. exact (installed_payload _ _ _ _ Bad Empty Owned
    (proj2 (numbered_run _ _ _ _ _ Prefix))).
Qed.

Definition tracked_rows i init start n a T U :=
  forall q tag tree, addresses T (terms_at 0 a) = Some q -> table_in (memory (space T)) q tag tree ->
    retained_rows i init start n a q tree U \/ NativeUnrTableFreshTerms.term_change i init start n a q tree.

Lemma retained_header : forall i init n, ready i -> owed i -> fit (environment i) ->
  earlier i init n -> receivers_before i init n ->
  forall x es z, runs x es z -> forall pre pi d first a val depth target stable,
  expression_guard i init a depth target stable -> stable d 0 ->
  runs (initial i init) pre x -> List.length pre + List.length es <= n ->
  reaches drawing reply event count (stepping i) pi (begun i init) d ->
  P.observes i (snd x) d -> a < count d ->
  store_of (snd d) = Some first -> lookup a (memory first) = Some (Cell 0 val) ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists s v, store_of (snd last) = Some s /\ lookup a (memory s) = Some (Cell target v) /\
      outside_at depth v = false) ->
  outside_at depth val = false /\
  addresses (fst (fst z)) (terms_at depth a) = addresses (fst (fst x)) (terms_at depth a) /\
  nested_retained depth a (fst (fst x)) (fst (fst z)) /\
  (depth = 0 -> tracked_rows i init (List.length pre) n a (fst (fst x)) (fst (fst z))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Run. intros * Guard Safe Through Len Next After Old Here Slot End.
  set (p := terms_at depth a).
  destruct (expression_interval_with depth _ _ _ Ready Ow Earlier _ _ _ Run _ _ _ a target stable
    (fun u => addresses (fst (fst u)) p = addresses (fst (fst x)) p)
    Guard Through Len Next After Old End)
    as (_ & first' & h & v & Store & Get & Bound & Same).
  - intros front r node e t tail last s gen body L Short Start Tick Observed Saved Lookup _
      [Clear|(b & site & E & tau & m & y & Active)] Keep.
    + transitivity (addresses (fst r) p);[exact (entry_step _ _ _ _ _ _ Tick Clear)|exact Keep].
    + destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Tick Active)
        as [Eq|[_ (out & _ & Eq)]];change (addresses (fst t) p = addresses (fst (fst x)) p);
        rewrite Eq;exact Keep.
  - rewrite Here in Store. injection Store as <-. rewrite Slot in Get. injection Get as <- <-.
    destruct (Same Safe) as [Bad Hold]. split;[exact Bad|]. split;[exact (Hold eq_refl)|].
    split.
    2: { intros Eq q tag tree Addr Table. subst depth.
         set (start := List.length pre).
         destruct (expression_interval_with 0 _ _ _ Ready Ow Earlier _ _ _ Run _ _ _ a target stable
           (fun u => retained_rows i init start n a q tree (fst (fst u)) \/
             NativeUnrTableFreshTerms.term_change i init start n a q tree)
           Guard Through Len Next After Old End)
           as (_ & st' & generation & entry & Begin & Found & Limit & Save).
         - intros front r node e t tail last s gen value L Short Start Tick Observed Saved Lookup _ Idle
             [Rows|Changed];[|now right].
           destruct (rows_progress_with _ _ _ Ready Ow Fit Earlier Prior start _ _ _ _ _ _ _ _ _ _ _ _ _
             L Short Start Tick Observed Saved Lookup Idle Rows) as [Kept|[_ Later]];[now left|now right].
         - rewrite Here in Begin. injection Begin as <-. rewrite Slot in Found. injection Found as <- <-.
           apply (proj2 (Save Safe)). left. split;[exact Addr|].
           exists tag,tree. split;[exact Table|]. split;[reflexivity|now left]. }
    intros k Eq q g tree First. subst depth.
    destruct (expression_interval_with (S k) _ _ _ Ready Ow Earlier _ _ _ Run _ _ _ a target stable
      (fun u => nested_table k a q g tree (fst (fst u)))
      Guard Through Len Next After Old End)
      as (_ & st' & generation & entry & Begin & Found & Limit & Save).
    + intros front r node e t tail last s gen value L Short Start Tick Observed Saved Lookup _ Idle.
      exact (nested_step _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ Short Start Tick Idle).
    + rewrite Here in Begin. injection Begin as <-. rewrite Slot in Found. injection Found as <- <-.
      exact (proj2 (Save Safe) First).
Qed.

Lemma payload_path : forall i init es z a depth v pre R y T w post,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  es = pre ++ BeginCell v :: post -> runs (initial i init) pre (R,y) ->
  stepP (R,y) = Some (BeginCell v,(T,w)) ->
  runs (T,w) post z -> opens_slot a R y (BeginCell v) T ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists s x, store_of (snd last) = Some s /\ lookup a (memory s) = Some (Cell 0 x) /\
      outside_at depth x = false) ->
  carries_depth a depth v (fst R) (fst T) (fst (fst z)) /\
  (depth = 0 -> direct_history i init (List.length (pre ++ [BeginCell v])) (List.length es)
    a (fst T) (fst (fst z))).
Proof.
  intros * Ready Ow Fit Earlier Prior Cut Prefix Step Run Open End.
  destruct (opening_route _ _ es Ready Ow Fit Earlier _ _ _ _ _ _ _ _ Cut Prefix Step Open)
    as (Len & Lt & Through & rho & d' & first & Next & After & Clock & Old & Here & Slot).
  destruct (retained_header _ _ _ Ready Ow Fit Earlier Prior _ _ _ Run _ _ _ _ _ _ depth 0 _
    (equal_generation_guard _ _ _ _ _) eq_refl Through Len Next After Old Here Slot End)
    as (Bad & Address & Nested & _).
  split.
  - split;[exact Bad|]. split.
    + exact (birth_installation _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ Lt Prefix Open Clock Bad).
    + split;[exact Address|]. split;[|exact Nested].
      exact (proj2 (proj2 (leaf_path depth _ _ _ Ready Ow Fit Earlier Prior _ _ _ Run
        _ _ _ _ Through Len Next After Old End))).
  - intro Eq. subst depth. exact (rows_path _ _ _ Ready Ow Fit Earlier Prior _ _ _ Run
      _ _ _ _ Through Len Next After Old End).
Qed.

From CppL Require Import NativeUnrTableStored.
From CppL Require NativeKernelOrderedTableCopy.

Definition released R p tree :=
  exists q tag, addresses R (NativeCxxValue.member p F_terms) = Some q /\
    table_in (memory (space R)) q tag tree.

Lemma vacated_source : forall R p tree,
  owned_heap R -> outgoing (vacate R (NativeCxxValue.member p F_terms)) = Some tree ->
  outgoing R = Some tree \/ released R p tree.
Proof.
  intros * Owned Out. unfold vacate in Out.
  destruct (addresses _ _) as [q|] eqn:Addr;[|now left].
  destruct (receiver_table _ _ _ (directory_owned _ Owned) Addr) as (g & old & Held).
  rewrite (read_table_exact _ _ _ _ Held) in Out. injection Out as ->.
  right. exists q,g. exact (conj Addr Held).
Qed.

Lemma moved_source : forall val R p tree, owned_heap R -> outgoing (moved R p val) = Some tree ->
  outgoing R = Some tree \/ exists l, released R l tree /\
    (forall D, moved D p val = vacate D (NativeCxxValue.member l F_terms)).
Proof.
  fix IH 1. intros val R p tree Owned Out. destruct val;try solve [left;exact Out].
  - destruct o as [body|];[exact (IH body _ _ _ Owned Out)|now left].
  - destruct good;[exact (IH val _ _ _ Owned Out)|now left].
  - destruct (vacated_source _ _ _ Owned Out) as [Before|Taken];[now left|right].
    exists p. now split.
Qed.

Lemma begin_retained : forall R a v tree,
  outgoing (begin_cell R a v) = Some tree -> outgoing R = Some tree.
Proof.
  intros * After. unfold begin_cell in After.
  destruct (expression _ _) as [[p clear]|].
  - unfold take_tree in After. destruct (outgoing R) eqn:Eq;[discriminate|].
    destruct clear;change (outgoing R = Some tree) in After;congruence.
  - destruct v;try exact After.
    + destruct (Pos.eqb _ C_Builder);exact After.
    + destruct rows;exact After.
Qed.

Definition released_local (r : NativeUnrTableRouting.store) (v : P.point) e
    (t : NativeUnrTableRouting.store) tree :=
  exists l, released (fst r) l tree /\
    ((exists site back, snd (snd r) = Some l /\ snd (A.active (fst v)) = AtClient site back /\
       e = EndCell (root l) /\ fst t = end_cell (moved (fst r) l VMoved) (root l)) \/
     (exists b site back p val, A.active (fst v) = (b,AtClient site back) /\
       e = ChangeCell false p val /\ fst t = moved (fst r) p val /\
       forall D, moved D p val = vacate D (NativeCxxValue.member l F_terms))).

Definition released_by (r : NativeUnrTableRouting.store) (v : P.point) e
    (t : NativeUnrTableRouting.store) tree :=
  (exists E src p x ds h l old rs z, copying r v = Some (E,src,p,x,ds) /\
    source_spot (fst r) src p x = Some (h,l) /\ spot_fetch h l = Some (expression_at old z) /\
    holds_terms (memory (space (fst r))) old rs /\
    NativeKernelOrderedTableCopy.copy_of old tree /\ received_terms (fst t) tree rs) \/
  released_local r v e t tree.

Lemma release_step : forall r v e t w tree, owned_heap (fst r) ->
  stepP (r,v) = Some (e,(t,w)) -> outgoing (fst t) = Some tree ->
  outgoing (fst r) = Some tree \/ released_by r v e t tree.
Proof.
  intros * Owned Step Out.
  destruct (step_edit _ _ _ _ _ Step)
    as [(E & src' & p & x & ds & Copy)|[(l & site & back & Mark & Active & Eq & End)|
      [Same|[(b & site & back & Active & Effect)|(out & _ & Save)]]]].
  - right. left. destruct (carried_header _ _ _ _ _ _ _ _ _ _ _ Copy Step Out) as (h & l & old & rs & z & Given).
    exists E,src',p,x,ds,h,l,old,rs,z. exact (conj Copy Given).
  - rewrite End in Out. destruct (vacated_source _ l _ Owned Out) as [Before|Taken];[now left|right].
    right. exists l. split;[exact Taken|left]. exists site,back. now repeat split.
  - left. now rewrite <- Same.
  - assert (Client : forall R y e tree, owned_heap R -> outgoing (client_event R y e) = Some tree ->
      outgoing R = Some tree \/ exists p val l, e = ChangeCell false p val /\
      client_event R y e = moved R p val /\ released R l tree /\
      forall D, moved D p val = vacate D (NativeCxxValue.member l F_terms)).
    { intros R [E [tau raw]] ev item Own Result. unfold client_event in *. cbn [snd] in *.
      destruct raw;try solve [left;exact Result];destruct ev;try solve [left;exact Result];
        try solve [left;exact (begin_retained _ _ _ _ Result)];destruct b0;try solve [left;exact Result];
        destruct (moved_source _ _ _ _ Own Result) as [Before|(l & Released & Place)];try solve [now left];
        right;do 3 eexists;exact (conj eq_refl (conj eq_refl (conj Released Place))). }
    rewrite Effect in Out. destruct (Client _ _ _ _ Owned Out) as [Before|(p & val & l & Event & Eq & Old & Move)];
      [now left|right].
    right. exists l. split;[exact Old|right]. exists b,site,back,p,val. rewrite Effect. now repeat split.
  - rewrite Save in Out. now left.
Qed.

Definition retained_until tree x es :=
  forall pre y post, es = pre ++ post -> runs x pre y -> outgoing (fst (fst y)) = Some tree.

Definition release_history i init es z tree :=
  exists pre r v e t w post, es = pre ++ e :: post /\
    runs (initial i init) pre (r,v) /\ stepP (r,v) = Some (e,(t,w)) /\
    runs (t,w) post z /\ released_by r v e t tree /\ retained_until tree (t,w) post.

Lemma last_source : forall i init es z (holds : point -> Prop) (source : point -> event -> point -> Prop),
  runs (initial i init) es z -> ~ holds (initial i init) -> holds z ->
  (forall pre x e y post, es = pre ++ e :: post -> runs (initial i init) pre x ->
    stepP x = Some (e,y) -> runs y post z -> holds y -> holds x \/ source x e y) ->
  exists pre x e y post, es = pre ++ e :: post /\ runs (initial i init) pre x /\
    stepP x = Some (e,y) /\ runs y post z /\ source x e y /\
    forall front q tail, post = front ++ tail -> runs y front q -> holds q.
Proof.
  intros * Run First Last Back.
  assert (Go : forall x fs, runs x fs z -> forall pre,
      runs (initial i init) pre x -> es = pre ++ fs ->
      (forall front q tail, fs = front ++ tail -> runs x front q -> holds q) \/
      exists prefix u event0 v suffix, es = prefix ++ event0 :: suffix /\
        runs (initial i init) prefix u /\ stepP u = Some (event0,v) /\
        runs v suffix z /\ source u event0 v /\
        forall front q tail, suffix = front ++ tail -> runs v front q -> holds q).
  { clear Run. intros * Path. induction Path as [x|x e y fs z0 One Rest IH];
      intros pre Before Split.
    - left. intros [|j front] q tail Cut Steps;[|discriminate].
      inversion Steps;subst. exact Last.
    - destruct (IH Last Back _ (one_more _ _ _ _ _ Before One) ltac:(now rewrite <-app_assoc))
        as [Hold|Done];[|now right].
      pose proof (Hold [] y fs eq_refl (Stay _ _ _ _)) as Now.
      destruct (Back _ _ _ _ _ Split Before One Rest Now) as [Old|Source].
      + left. intros [|j front] q tail Cut Steps.
        * inversion Steps;subst. exact Old.
        * injection Cut as <- Cut. inversion Steps as [|? ? mid ? ? Step Rest'];subst.
          rewrite One in Step. injection Step as <-. exact (Hold front q tail eq_refl Rest').
      + right. exists pre,x,e,y,fs. exact (conj Split (conj Before
          (conj One (conj Rest (conj Source Hold))))). }
  destruct (Go _ _ Run [] (Stay _ _ _ _) eq_refl) as [Bad|Done];[|exact Done].
  exact (False_rect _ (First (Bad [] (initial i init) es eq_refl (Stay _ _ _ _)))).
Qed.


Theorem prior_release : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall es z tree, List.length es <= n -> runs (initial i init) es z ->
  outgoing (fst (fst z)) = Some tree -> release_history i init es z tree.
Proof.
  intros * Ready Ow Fit Earlier Prior es z tree Len Run Out.
  enough (Back : forall pre x e y post, es = pre ++ e :: post -> runs (initial i init) pre x ->
      stepP x = Some (e,y) -> runs y post z -> outgoing (fst (fst y)) = Some tree ->
      outgoing (fst (fst x)) = Some tree \/ released_by (fst x) (snd x) e (fst y) tree).
  { destruct (last_source i init es z (fun x => outgoing (fst (fst x)) = Some tree)
      (fun x e y => released_by (fst x) (snd x) e (fst y) tree) Run ltac:(discriminate) Out Back)
      as (pre & [r v] & e & [t w] & post & Cut & Before & One & Rest & Source & Hold).
    exists pre,r,v,e,t,w,post. exact (conj Cut (conj Before (conj One (conj Rest (conj Source Hold))))). }
  intros pre [r v] e [t w] post Cut Before One Rest Now.
  assert (Size : List.length pre <= n) by (rewrite Cut,length_app in Len;lia).
  assert (Previous : receivers_before i init (List.length pre)).
  { intros earlier' Lt. exact (Prior earlier' ltac:(lia)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit pre r v Previous
    (prior_dispatch _ _ _ (List.length pre) Earlier Size) Before) as [Owner _].
  exact (release_step _ _ _ _ _ _ Owner One Now).
Qed.


Lemma last_in_run : forall x es z, runs x es z ->
  (x = z /\ es = []) \/ exists fs y e, es = fs ++ [e] /\ runs x fs y /\ stepP y = Some (e,z).
Proof.
  intros * Run. induction Run as [x|x e y es z Step Run IH];[now left|right].
  destruct IH as [[-> ->]|(fs & prior & a & -> & Prefix & Move)].
  - exists [],x,e. split;[reflexivity|]. split;[constructor|exact Step].
  - exists (e :: fs),prior,a. split;[reflexivity|]. split;[econstructor;eassumption|exact Move].
Qed.

Definition charged_release i init es (u : NativeUnrTableRouting.store) v ev
    (t : NativeUnrTableRouting.store) tree E mem l x ds :=
  exists front r w e rs h p old,
    es = front ++ [e] /\ runs (initial i init) front (r,w) /\
    stepP (r,w) = Some (e,(u,v)) /\ copying u v = Some (E,mem,l,x,ds) /\
    fetch (memory mem) l = Some (enc_expression rs x) /\
    NativeUnrTableDonors.owner (fst u) mem l rs /\ rs <> [] /\
    ds = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rs) /\
    ev = RequestAt (next mem) 0 ds /\ serve E (next mem) 0 ds = None /\
    source_spot (fst u) mem l x = Some (h,p) /\ spot_fetch h p = Some (expression_at old x) /\
    holds_terms (memory (space (fst u))) old rs /\ NativeKernelOrderedTableCopy.copy_of old tree /\
    received_terms (fst t) tree rs /\ rows tree = enc_terms rs /\ tree <> Leaf.

Lemma release_charge : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall es u v ev t y tree E mem l x ds,
  List.length es <= n -> runs (initial i init) es (u,v) ->
  copying u v = Some (E,mem,l,x,ds) -> stepP (u,v) = Some (ev,(t,y)) -> outgoing (fst t) = Some tree ->
  charged_release i init es u v ev t tree E mem l x ds.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Run Copy Step Out.
  destruct (last_in_run _ _ _ Run) as [[Start _]|(front & [r w] & e & Cut & Prefix & Move)].
  { injection Start as <- <-. discriminate. }
  destruct (NativeUnrTableCopiedRows.before_copy launched_cache _ _ _ Ready Ow Fit Earlier Prior front r w e u v E mem l x ds
    ltac:(rewrite Cut,length_app in Len;cbn [List.length] in Len;lia) Prefix Move Copy)
    as (rs & Read & Owner & Many & Bill).
  destruct (NativeUnrTableDonors.located_rows _ _ _ _ _ _
    (NativeUnrTableDonors.run_shape _ _ _ _ _ Run) (proj2 (numbered_run _ _ _ _ _ Run))
    Read Owner Many Bill) as (h & p & old & Spot & Blocks & Clock & At & Held & Low & Own & Need).
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step) as [Request [Prepared _]].
  unfold prepare in Prepared. rewrite Copy,Spot in Prepared.
  pose proof Held as Kept. rewrite <- Blocks in Held,Low.
  pose proof (placed_copy _ _ _ _ _ _ _ _ At Held Low Prepared) as Built.
  unfold NativeUnrTableSubtractText.copy_refusal in Built. rewrite Own,Clock,<- Need in Built.
  destruct (serve E (next mem) 0 ds) as [err|] eqn:Accept.
  { rewrite (proj2 Built) in Out. discriminate. }
  destruct Built as (fresh & Copied & Installed). rewrite (proj1 Installed) in Out. injection Out as <-.
  assert (Rows : rows fresh = enc_terms rs).
  { rewrite (proj1 (NativeKernelOrderedTableCopy.copy_rows _ _ Copied)).
    exact (proj1 (proj2 (proj2 (proj2 Kept)))). }
  assert (Nonempty : fresh <> Leaf).
  { intros ->. destruct rs;[contradiction|discriminate Rows]. }
  exists front,r,w,e,rs,h,p,old.
  exact (conj Cut (conj Prefix (conj Move (conj Copy (conj Read (conj Owner (conj Many (conj Bill
    (conj Request (conj Accept (conj Spot (conj At (conj Kept (conj Copied
    (conj Installed (conj Rows Nonempty)))))))))))))))).
Qed.

From CppL Require NativeUnrTableClientPath.

Definition returned_from v e l :=
  e = Action Control /\ exists site client,
    snd (A.active (fst (v : P.point))) = AtClient site client /\
    NativeUnrTableClientPath.giving client = Some l.

Lemma return_mark : forall mark v e l,
  next_return mark v e = Some l -> mark = Some l \/ returned_from v e l.
Proof.
  intros * Step. unfold next_return in Step.
  destruct (snd (A.active (fst v))) as [| |site client] eqn:Here;try discriminate.
  destruct e as [op| |a| | | | | |];try discriminate.
  - destruct op;try discriminate.
    + destruct (snd (snd client)) as [cmd K own h| | |];try discriminate.
      destruct cmd;try discriminate. destruct mark;try discriminate.
      destruct (same_place _ _);[now left|discriminate].
    + destruct (NativeUnrTableClientPath.giving client) as [p|] eqn:Given.
      * injection Step as ->. right. split;[reflexivity|]. exists site,client. now split.
      * destruct (snd (snd client)) as [cmd K own h| | |];try discriminate.
        destruct cmd;try discriminate. now left.
  - destruct mark;try discriminate. destruct (Nat.eqb _ _);[discriminate|now left].
Qed.

Lemma release_mark : forall r v e t w l,
  stepP (r,v) = Some (e,(t,w)) -> snd (snd t) = Some l ->
  snd (snd r) = Some l \/ returned_from v e l.
Proof.
  intros * Step Mark. unfold stepP in Step.
  destruct (select _ _) as [a|] eqn:Chosen;[|discriminate].
  destruct (P.stepP _) as [[ev b]|];[|discriminate].
  destruct (prepare _ _) as [heap0|];[|discriminate].
  injection Step as <- <- <-.
  destruct (return_mark (snd (snd r)) a ev l Mark) as [Old|[Control (site & client & At & Given)]];[now left|right].
  split;[exact Control|]. unfold select in Chosen.
  destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|];[|discriminate]. injection Chosen as <-.
    injection At as -> ->. destruct (called _ _ Call) as (flag & old & c & rs & u & -> & _).
    exists old,client. now split.
  - injection Chosen as <-. exists site,client. now split.
Qed.

Definition named_return i init pre z l :=
  exists prefix r v t w post, pre = prefix ++ Action Control :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (Action Control,(t,w)) /\
    runs (t,w) post z /\ returned_from v (Action Control) l /\
    forall front q tail, post = front ++ tail -> runs (t,w) front q -> snd (snd (fst q)) = Some l.

Lemma prior_return : forall i init pre z l,
  runs (initial i init) pre z -> snd (snd (fst z)) = Some l -> named_return i init pre z l.
Proof.
  intros * Run Mark.
  destruct (last_source i init pre z (fun x => snd (snd (fst x)) = Some l)
    (fun x e _ => returned_from (snd x) e l) Run ltac:(discriminate) Mark
    ltac:(intros prior [r v] e [t w] fs _ _ Step _ Held;exact (release_mark _ _ _ _ _ _ Step Held)))
    as (prefix & [r v] & e & [t w] & post & Cut & Beg & Step & End & Source & Hold).
  pose proof (proj1 Source) as ->. exists prefix,r,v,t,w,post.
  exact (conj Cut (conj Beg (conj Step (conj End (conj Source Hold))))).
Qed.

Lemma vacated_header : forall R p tree, released R p tree ->
  addresses (vacate R (NativeCxxValue.member p F_terms)) (NativeCxxValue.member p F_terms) = None.
Proof.
  intros * (q & tag & Addr & Stored).
  unfold vacate. rewrite Addr,(read_table_exact _ _ _ _ Stored).
  unfold addresses. cbn [headers].
  destruct (find _ _) as [[l slot]|] eqn:Found;[|reflexivity].
  apply find_some in Found as [Member Same]. apply filter_In in Member as [_ Keep].
  cbn [fst] in Same,Keep. rewrite Same in Keep. discriminate.
Qed.

Lemma moved_origin : forall val R p l q,
  addresses R (NativeCxxValue.member l F_terms) = Some q ->
  addresses (moved R p val) (NativeCxxValue.member l F_terms) = None ->
  exists depth, path_get (List.repeat PSome depth) val = Some VMoved /\
    root p = root l /\ NativeCxxValue.path l = NativeCxxValue.path p ++ List.repeat PSome depth.
Proof.
  fix IH 1. intros val R p l q Before Gone. destruct val;try solve [change (addresses R (NativeCxxValue.member l F_terms) = None) in Gone;congruence].
  - destruct o as [body|];[|change (addresses R (NativeCxxValue.member l F_terms) = None) in Gone;congruence].
    destruct (IH body R (extend 0 p PSome) l q Before Gone) as (n & Get & Root & Path).
    exists (S n). split;[exact Get|]. split;[exact Root|].
    cbn [extend NativeCxxValue.path] in Path. now rewrite <- app_assoc in Path.
  - destruct good;[|change (addresses R (NativeCxxValue.member l F_terms) = None) in Gone;congruence].
    destruct (IH val R (extend 0 p PSome) l q Before Gone) as (n & Get & Root & Path).
    exists (S n). split;[exact Get|]. split;[exact Root|].
    cbn [extend NativeCxxValue.path] in Path. now rewrite <- app_assoc in Path.
  - cbn [moved] in Gone.
    destruct (same_place (NativeCxxValue.member l F_terms) (NativeCxxValue.member p F_terms)) eqn:Same.
    + pose proof (NativeUnrTableDonors.place_paths _ _ Same) as Both.
      cbn [NativeCxxValue.member NativeCxxValue.path] in Both. apply app_inj_tail in Both as [Equal _].
      exists 0. split;[reflexivity|]. split;[exact (eq_sym (same_root _ _ Same))|now rewrite app_nil_r].
    + rewrite (vacate_spares _ _ _ Same),Before in Gone. discriminate.
Qed.

Lemma unarmed_change : forall r v t w b site back p val addr q,
  stepP (r,v) = Some (ChangeCell false p val,(t,w)) ->
  A.active (fst v) = (b,AtClient site back) ->
  addresses (fst r) addr = Some q -> addresses (fst t) addr = None ->
  b = false /\ calling v = None /\ at_table back = false /\
  (exists next, B.stepP back = Some (ChangeCell false p val,next)) /\
  match snd (snd back) with H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ => True | _ => False end.
Proof.
  intros * Step Active Before Gone. unfold stepP in Step.
  destruct (select _ _) as [a|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[ev y]|] eqn:Move;[|discriminate].
  destruct (prepare _ _) as [heap0|] eqn:Prep;[|discriminate].
  injection Step as -> <- <-. cbn [fst] in Gone.
  rewrite (finish_addresses _ _ _ _ _ _ Move) in Gone.
  assert (Previous : addresses heap0 addr = Some q)
    by (unfold addresses;now rewrite (NativeUnrTableDonors.prepared_headers _ _ _ Prep)).
  assert (Selected : exists flag s, A.active (fst a) = (flag,AtClient s back)).
  { unfold select in Pick. destruct (calling v) as [dest|] eqn:Call.
    - destruct (locate _ _) as [s|];[|discriminate]. injection Pick as <-.
      destruct (called _ _ Call) as (flag & old & c & rs & u & Eq & _). subst v.
      injection Active as _ _ ->. exists false,s. reflexivity.
    - injection Pick as <-. exists b,site. exact Active. }
  destruct Selected as (flag & s & Selected).
  pose proof (loan_transition _ _ _ Move) as Loan.
  unfold commit in Gone. rewrite Selected in Loan,Gone.
  destruct (A.active (fst y)) as [flag' [| |s' next]] eqn:Target;cbn [snd] in Gone;try congruence.
  destruct (off_table _ _ _ _ _ _ _ Loan) as [Off Client].
  unfold select in Pick. destruct (calling v) as [dest|] eqn:Call.
  { destruct (called _ _ Call) as (flag0 & prev & c & rs & u & Eq & On). subst v.
    injection Active as _ _ ->. congruence. }
  injection Pick as <-. rewrite Active in Selected. injection Selected as <- <-.
  destruct b;[change (addresses heap0 addr = None) in Gone;congruence|].
  split;[reflexivity|]. split;[reflexivity|]. split;[exact Off|]. split;[now exists next|].
  unfold client_event in Gone. destruct (snd (snd back));try exact I;congruence.
Qed.

Lemma local_assignment : forall back p val next,
  B.stepP back = Some (ChangeCell false p val,next) ->
  (match snd (snd back) with H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ => True | _ => False end) ->
  exists E tau own h k K, back = (E,(tau,H.PRunning (Write false p val k) K own h)).
Proof.
  intros [E [tau [cmd K own h|e K own h| |]]] p val next Step Live;[| |contradiction|contradiction];
    unfold B.stepP, B.advance,H.ppace,H.pstep in Step;cbn [fst snd] in Step.
  - match type of Step with context [H.pperform ?a ?b ?c ?d ?e ?f ?g ?j ?u ?v] =>
      destruct (H.pperform a b c d e f g j u v) as [op dest] eqn:One end.
    injection Step as -> _. destruct cmd; cbn [H.pperform] in One;
      repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold H.pwrong in One;try discriminate One.
    injection One as -> -> -> _. do 6 eexists. reflexivity.
  - match type of Step with context [H.punwind ?a ?b ?c ?d] =>
      destruct (H.punwind a b c d) as [op dest] eqn:One end.
    injection Step as -> _. destruct K as [|[] K]; cbn [H.punwind] in One;
      repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold H.pwrong in One;discriminate One.
Qed.

Lemma moved_write : forall i G tau k K s p val depth,
  owed i -> led i G (tau,Running (Write false p val k) K s) ->
  Forall (fun st => st=PSome) (NativeCxxValue.path p) ->
  path_get (List.repeat PSome depth) val = Some VMoved ->
  exists old, fetch (memory s) p = Some old /\ is_scalar old = false /\ val = moved_from old.
Proof.
  intros * Ow Run Path Get.
  destruct (NativeUnrBufferStoreSites.classified_store _ _ _ _ _ _ _
    (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
    as [[Bad _]|[(_ & (base & name & Place & _) & _)|
      [(old & Read & Op)|[(pre & last & Ends & Kind) _]]]].
  - discriminate.
  - rewrite Place in Path. cbn [NativeCxxValue.member NativeCxxValue.path] in Path.
    rewrite Forall_app in Path. destruct Path as [_ Last]. inversion Last. discriminate.
  - destruct (NativeUnrBufferStoreSites.nonstructural _ _ Op) as [[Leaf _]|Moved];[|now exists old].
    destruct depth;destruct val;try discriminate.
  - rewrite Ends,Forall_app in Path. destruct Path as [_ Last]. inversion Last;subst.
    destruct Kind as [[j H]|H];discriminate.
Qed.

Lemma moved_payload : forall depth old,
  path_get (List.repeat PSome depth) (moved_from old) = Some VMoved ->
  exists payload, path_get (List.repeat PSome depth) old = Some payload /\ moved_from payload = VMoved.
Proof.
  induction depth as [|depth IH];intros old Get.
  - exists old. split;[reflexivity|now injection Get].
  - destruct old;try discriminate Get.
    + cbn [moved_from] in Get. destruct (Pos.eqb _ _) in Get;discriminate Get.
    + destruct o as [body|];[exact (IH body Get)|discriminate Get].
    + destruct good;[exact (IH old Get)|discriminate Get].
Qed.

Definition source_move i init v b back p val l depth :=
  b = false /\ calling v = None /\ at_table back = false /\
  exists tau own h k K pi G old payload,
    let d := (tau,Running (Write false p val k) K (src own h)) in
    back = (actual i,(tau,H.PRunning (Write false p val k) K own h)) /\
    P.observes i v d /\ reaches drawing reply event count (stepping i) pi (begun i init) d /\ led i G d /\
    fetch (memory (src own h)) p = Some old /\ is_scalar old = false /\ val = moved_from old /\
    path_get (List.repeat PSome depth) old = Some payload /\ moved_from payload = VMoved /\
    fetch (memory (src own h)) (Place (root l) (version p) (NativeCxxValue.path l)) = Some payload.

From CppL Require NativeUnrRun NativeUnrMarks NativeUnrCalls.

Lemma giving_call : forall back l, NativeUnrTableClientPath.giving back = Some l ->
  exists E tau own h j k K,
    back = (E,(tau,H.PRunning (Invoke j [RMove l] k) K own h)) /\
    NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = Some NativeUnrMarks.Gives /\
    NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None.
Proof.
  intros [E [tau [cmd K own h| | |]]] l Given;try discriminate Given.
  destruct cmd;try discriminate Given. destruct args as [|[| |] [|r args]];try discriminate Given.
  unfold NativeUnrTableClientPath.giving,NativeUnrTableClientPath.gives_table in Given.
  cbn [snd] in Given. destruct (NativeUnrMarks.table_at _ _) as [use|] eqn:Mark;try discriminate.
  destruct use;try discriminate. injection Given as ->. do 7 eexists.
  split;[reflexivity|]. split;[exact Mark|]. unfold NativeUnrMarks.table_at in Mark.
  destruct (table_lookup _ _) as [tm|] eqn:Entry;[|discriminate].
  pose proof (proj1 (forallb_forall _ _) NativeUnrRun.kernel_apart _
    (NativeUnrMarks.lookup_in _ _ _ _ Entry)) as Absent.
  cbn [fst] in Absent. destruct (NativeUnrMarks.mark_at _ _);[discriminate Absent|reflexivity].
Qed.

Lemma giving_entry : forall E tau own h j l k K next,
  NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = Some NativeUnrMarks.Gives ->
  NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None ->
  B.stepP (E,(tau,H.PRunning (Invoke j [RMove l] k) K own h)) = Some (Action Control,next) ->
  next = (E,(tau,H.PRunning (Load l (fun x => Return (RVal x))) (Caller k :: K) own h)).
Proof.
  intros * Table Absent Step.
  assert (Call : NativeUnrRun.kernel_enter j [RMove l] = Load l (fun x => Return (RVal x))).
  { rewrite (NativeUnrRun.kernel_tabled _ _ _ Table). reflexivity. }
  unfold B.stepP,B.advance,H.ppace,H.pstep in Step. cbn [fst snd H.pperform] in Step.
  rewrite (NativeUnrTableClientPath.outside_number _ Absent) in Step.
  injection Step as <-. cbn [fst snd H.parranges]. rewrite NativeUnrCalls.same_entered,Call. reflexivity.
Qed.

Lemma direct_client_step : forall r v e t w site p,
  stepP (r,v) = Some (e,(t,w)) ->
  snd (A.active (fst v)) = AtClient site p -> at_table p = false ->
  exists other q, snd (A.active (fst w)) = AtClient other q /\ B.stepP p = Some (e,q).
Proof.
  intros * Step Active Off.
  destruct (picked _ _ _ _ _ Step) as (a & Pick & Move).
  unfold select in Pick. destruct (calling v) as [dest|] eqn:Call.
  { destruct (called _ _ Call) as (flag & old & c & rs & u & Eq & On). subst v.
    injection Active as _ ->. congruence. }
  injection Pick as <-. pose proof (loan_transition _ _ _ Move) as Loan.
  destruct (A.active (fst v)) as [b point]. cbn [snd] in Active. subst point.
  destruct (A.active (fst w)) as [flag target]. exact (A.outside_move _ _ _ _ _ _ Off Loan).
Qed.

Lemma running_transfer : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r v site E tau own h cmd K e back, List.length pre <= n ->
  runs (initial i init) pre (r,v) ->
  snd (A.active (fst v)) = AtClient site (E,(tau,H.PRunning cmd K own h)) ->
  B.stepP (E,(tau,H.PRunning cmd K own h)) = Some (e,back) -> e <> Tick ->
  let d := (tau,Running cmd K (src own h)) in
  E = actual i /\ P.observes i v d /\
  B.observes i (E,(tau,H.PRunning cmd K own h)) d /\
  exists pi G, reaches drawing reply event count (stepping i) pi (begun i init) d /\ led i G d.
Proof.
  intros * Ready Ow Fit Earlier pre r v site E tau own h cmd K e back Len Prefix Active Step Event d.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) Len (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  destruct v as [[[b ac] c rs u] [|n0]];cbn [fst A.active snd] in Active;subst ac.
  2: { destruct (P.pending_tick _ _ _ _ (proj2 View)) as (z & Clock & _).
       destruct (non_table_step_exact _ _ _ Clock) as [_ Impossible]. congruence. }
  destruct View as [Base [See Rest]]. cbn [A.client_point] in See,Base. subst c.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  pose proof (running_source _ _ _ _ _ _ _ Base) as Now. subst source.
  pose proof Base as (_ & _ & _ & _ & G & Led & _).
  split;[reflexivity|]. split;[exact (conj Base (conj eq_refl Rest))|]. split;[exact Base|].
  exists pi,G. now split.
Qed.

Lemma returned_read_step : forall E tau own h l k K e q,
  B.stepP (E,(tau,H.PRunning (Load l (fun x => Return (RVal x)))
      (Caller k :: K) own h)) = Some (e,q) ->
  e = Fault Access \/ exists payload, e = Action Access /\
    q = (E,(tau,H.PRunning (Return (RVal payload)) (Caller k :: K) own h)).
Proof.
  intros * Step. unfold B.stepP,B.advance,H.ppace,H.pstep in Step.
  cbn [fst snd H.pperform] in Step.
  destruct (H.whole _ _) eqn:Full;[injection Step as <- _;now left|].
  destruct (NativeUnrBufferMachine.resolve _ _ _ _) as [location|];[|injection Step as <- _;now left].
  destruct (spot_fetch _ _) as [payload|];[|injection Step as <- _;now left].
  destruct payload;injection Step as <- <-;first [now left|right; eexists;split;reflexivity].
Qed.

Lemma returned_read : forall i init pi tau own h l k K payload,
  let c := Load l (fun x => Return (RVal x)) in
  let d := (tau,Running c (Caller k :: K) (src own h)) in
  let p := (actual i,(tau,H.PRunning c (Caller k :: K) own h)) in
  ready i -> reaches drawing reply event count (stepping i) pi (begun i init) d ->
  B.observes i p d ->
  B.stepP p = Some (Action Access,(actual i,(tau,H.PRunning (Return (RVal payload))
    (Caller k :: K) own h))) ->
  fetch (memory (src own h)) l = Some payload.
Proof.
  intros * Ready Past View Step.
  destruct (client_pace _ _ _ _ _ _ _ Ready Past View eq_refl Step)
    as (G & y & _ & Pace & _ & Seen).
  unfold stepping in Pace. rewrite pace_on in Pace.
  unfold d,c in Pace. cbn [fst snd NativeUnrMachine.step NativeUnrMachine.perform] in Pace.
  destruct (fetch _ _) as [val|] eqn:Read;[|discriminate].
  destruct val;try discriminate Pace;injection Pace as <-;cbn [snd] in Seen;inversion Seen;reflexivity.
Qed.

Lemma marked_transfer : forall r v e t w l,
  stepP (r,v) = Some (e,(t,w)) -> snd (snd t) = Some l -> e <> Fault Access.
Proof.
  intros * Step Mark ->. unfold stepP in Step.
  destruct (select _ _) as [a|];[|discriminate].
  destruct (P.stepP _) as [[ev y]|];[|discriminate].
  destruct (prepare _ _) as [heap0|];[|discriminate].
  injection Step as -> <- _. unfold next_return in Mark. cbn [snd] in Mark.
  destruct (A.active (fst a)) as [flag []];discriminate.
Qed.

Definition returned_payload i init es z l :=
  exists prefix r v t w u x post site back E tau own h j k K pi G payload,
    let source := Load l (fun x => Return (RVal x)) in
    let d := (tau,Running source (Caller k :: K) (src own h)) in
    es = prefix ++ Action Control :: Action Access :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (Action Control,(t,w)) /\
    stepP (t,w) = Some (Action Access,(u,x)) /\ runs (u,x) post z /\
    snd (A.active (fst v)) = AtClient site (E,(tau,H.PRunning (Invoke j [RMove l] k) K own h)) /\
    NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = Some NativeUnrMarks.Gives /\
    E = actual i /\ snd (A.active (fst w)) =
      AtClient back (E,(tau,H.PRunning source (Caller k :: K) own h)) /\
    P.observes i w d /\ reaches drawing reply event count (stepping i) pi (begun i init) d /\
    led i G d /\ fetch (memory (src own h)) l = Some payload /\
    (exists next, snd (A.active (fst x)) =
      AtClient next (E,(tau,H.PRunning (Return (RVal payload)) (Caller k :: K) own h))) /\
    forall front q tail, post = front ++ tail -> runs (u,x) front q -> snd (snd (fst q)) = Some l.

Lemma read_at_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall es z y l, List.length es <= n -> named_return i init es z l ->
  stepP z = Some (EndCell (root l),y) -> returned_payload i init es z l.
Proof.
  intros * Ready Ow Fit Earlier es z y l Len
    (pre & r & v & t & w & post & Cut & Prefix & One & End & [_ (site & client & At & Given)] & Hold) Last.
  destruct (giving_call _ _ Given) as (E & tau & own & h & j & k & K & Eq & Table & Absent).
  subst client.
  assert (Off : at_table (E,(tau,H.PRunning (Invoke j [RMove l] k) K own h)) = false)
    by (change (table_member j = false);unfold table_member;now rewrite Table).
  destruct (direct_client_step _ _ _ _ _ _ _ One At Off) as (back & entered & Active & Move).
  rewrite (giving_entry _ _ _ _ _ _ _ _ _ Table Absent Move) in Active.
  destruct post as [|e post].
  { inversion End as [|];subst z. destruct y as [u x].
    destruct (direct_client_step _ _ _ _ _ _ _ Last Active eq_refl) as (other & q & _ & Step).
    destruct (returned_read_step _ _ _ _ _ _ _ _ _ Step) as [Bad|(_ & Bad & _)];discriminate. }
  inversion End as [|? ? [u x] ? ? Step Rest];subst.
  destruct (direct_client_step _ _ _ _ _ _ _ Step Active eq_refl) as (other & q & Target & Next).
  destruct (returned_read_step _ _ _ _ _ _ _ _ _ Next) as [Bad|(payload & -> & Eq)].
  { exfalso. refine (marked_transfer _ _ _ _ _ l Step _ Bad).
    apply (Hold [e] (u,x) post eq_refl). econstructor;[exact Step|constructor]. }
  subst q. assert (Size : List.length (pre ++ [Action Control]) <= n)
    by (rewrite length_app in Len |- *;cbn [List.length] in Len |- *;lia).
  destruct (running_transfer _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ _ Size
    (one_more _ _ _ _ _ Prefix One) Active Next ltac:(discriminate))
    as (Eq & View & Seen & pi & G & Past & Led). subst E.
  pose proof (returned_read _ _ _ _ _ _ _ _ _ _ Ready Past Seen Next) as Read.
  exists pre,r,v,t,w,u,x,post,site,back,(actual i),tau,own,h,j,k,K,pi,G,payload.
  refine (conj eq_refl (conj Prefix (conj One (conj Step (conj Rest (conj At (conj Table
    (conj eq_refl (conj Active (conj View (conj Past (conj Led (conj Read
      (conj (ex_intro _ other Target) _)))))))))))))).
  intros front node tail Split Run.
  apply (Hold (Action Access :: front) node tail);[now rewrite Split|econstructor;eassumption].
Qed.

Lemma source_change : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r v t w b site back p val addr q l depth, List.length pre <= n ->
  runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (ChangeCell false p val,(t,w)) ->
  A.active (fst v) = (b,AtClient site back) ->
  addresses (fst r) addr = Some q -> addresses (fst t) addr = None ->
  Forall (fun st => st=PSome) (NativeCxxValue.path p) ->
  path_get (List.repeat PSome depth) val = Some VMoved ->
  root p = root l -> NativeCxxValue.path l = NativeCxxValue.path p ++ List.repeat PSome depth ->
  source_move i init v b back p val l depth.
Proof.
  intros * Ready Ow Fit Earlier pre r v t w b site back p val addr q l depth Len Prefix One Active Before Gone Auto Get Root Path.
  destruct (unarmed_change _ _ _ _ _ _ _ _ _ _ _ One Active Before Gone)
    as (Off & Call & NotTable & [next Step] & Outside).
  split;[exact Off|]. split;[exact Call|]. split;[exact NotTable|].
  destruct (local_assignment _ _ _ _ Step Outside) as (E & tau & own & h & k & K & ->).
  destruct (running_transfer _ _ _ Ready Ow Fit Earlier _ _ _ site _ _ _ _ _ _ _ _ Len Prefix
    ltac:(rewrite Active;reflexivity) Step ltac:(discriminate))
    as (Eq & View & _ & pi & G & Past & Led). subst E.
  destruct (moved_write _ _ _ _ _ _ _ _ _ Ow Led Auto Get) as (old & Read & Moved).
  rewrite (proj2 Moved) in Get.
  destruct (moved_payload _ _ Get) as (payload & At & Lost).
  exists tau,own,h,k,K,pi,G,old,payload. split;[reflexivity|]. split;[exact View|].
  refine (conj Past (conj Led (conj Read (conj (proj1 Moved) (conj (proj2 Moved)
    (conj At (conj Lost _))))))).
  unfold fetch,current in Read |- *. cbn [root version NativeCxxValue.path].
  rewrite <-Root,Path.
  destruct (lookup _ _) as [c0|];[|discriminate].
  rewrite path_get_app. destruct (version p) as [g|];[destruct (Nat.eqb _ _);[|discriminate]|];now rewrite Read.
Qed.

Definition accountable_local i init pre (r : NativeUnrTableRouting.store) (v : P.point) e
    (t : NativeUnrTableRouting.store) tree :=
  exists l, released (fst r) l tree /\
    Forall (fun st => st = PSome) (NativeCxxValue.path l) /\
    ((exists site back, snd (snd r) = Some l /\ snd (A.active (fst v)) = AtClient site back /\
       e = EndCell (root l) /\ fst t = end_cell (moved (fst r) l VMoved) (root l) /\
       named_return i init pre (r,v) l /\ returned_payload i init pre (r,v) l)
     \/ (exists b site back p val depth, A.active (fst v) = (b,AtClient site back) /\
       e = ChangeCell false p val /\ fst t = moved (fst r) p val /\
       (forall D, moved D p val = vacate D (NativeCxxValue.member l F_terms)) /\
       path_get (List.repeat PSome depth) val = Some VMoved /\
       root p = root l /\ NativeCxxValue.path l = NativeCxxValue.path p ++ List.repeat PSome depth /\
       Forall (fun st => st=PSome) (NativeCxxValue.path p) /\
       addresses (fst t) (NativeCxxValue.member l F_terms) = None /\
       source_move i init v b back p val l depth)).

Lemma local_origin : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r v e t w tree, List.length pre <= n ->
  runs (initial i init) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) -> released_local r v e t tree ->
  accountable_local i init pre r v e t tree.
Proof.
  intros * Ready Ow Fit Earlier pre r v e t w tree Len Run One (l & Given & Local). pose proof Given as (q & tag & Addr & Stored).
  pose proof (NativeUnrTableDonors.header_path _ _ _ (NativeUnrTableDonors.run_shape _ _ _ _ _ Run) Addr) as Auto.
  exists l. split;[exact Given|]. split;[exact Auto|].
  destruct Local as [(site & back & Mark & Active & -> & End)|(b & site & back & p & val & Active & -> & Effect & Transfer)].
  - left. exists site,back. pose proof (prior_return _ _ _ _ _ Run Mark) as Gave.
    exact (conj Mark (conj Active (conj eq_refl (conj End (conj Gave
      (read_at_return _ _ _ Ready Ow Fit Earlier _ _ _ _ Len Gave One)))))).
  - right.
    assert (Gone : addresses (moved (fst r) p val) (NativeCxxValue.member l F_terms) = None)
      by (rewrite Transfer;exact (vacated_header _ _ _ Given)).
    destruct (moved_origin _ _ _ _ _ Addr Gone) as (depth & Get & Root & Path).
    rewrite Path,Forall_app in Auto. exists b,site,back,p,val,depth.
    assert (Lost : addresses (fst t) (NativeCxxValue.member l F_terms) = None) by now rewrite Effect.
    refine (conj Active (conj eq_refl (conj Effect (conj Transfer (conj Get
      (conj Root (conj Path (conj (proj1 Auto) (conj Lost _))))))))).
    exact (source_change _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ Len Run One Active Addr Lost (proj1 Auto) Get Root Path).
Qed.

Definition release_event i init es z tree
    (release : list event -> NativeUnrTableRouting.store -> P.point ->
      event -> NativeUnrTableRouting.store -> Prop) :=
  exists pre r v e t w post, es = pre ++ e :: post /\
    runs (initial i init) pre (r,v) /\ stepP (r,v) = Some (e,(t,w)) /\
    runs (t,w) post z /\ retained_until tree (t,w) post /\
    release pre r v e t.

Definition release_with i init es z tree
    (local_event : list event -> NativeUnrTableRouting.store -> P.point ->
      event -> NativeUnrTableRouting.store -> Prop) :=
  release_event i init es z tree (fun pre r v e t =>
    (exists E mem l x ds, charged_release i init pre r v e t tree E mem l x ds) \/
    local_event pre r v e t).

Definition physical_release i init es z tree :=
  release_with i init es z tree (fun _ r v e t => released_local r v e t tree).

Definition release_origin i init es z tree :=
  release_with i init es z tree (fun pre r v e t => accountable_local i init pre r v e t tree).

Lemma source_of_release : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall es z tree, List.length es <= n -> physical_release i init es z tree ->
  release_origin i init es z tree.
Proof.
  intros * Ready Ow Fit Earlier es z tree Len (pre & r & v & e & t & w & post & Cut & Prefix & Step & End & Held & Source).
  exists pre,r,v,e,t,w,post. refine (conj Cut (conj Prefix (conj Step (conj End (conj Held _))))).
  destruct Source as [Charge|Local];[now left|right].
  rewrite Cut,length_app in Len.
  exact (local_origin _ _ _ Ready Ow Fit Earlier pre _ _ _ _ _ _ ltac:(lia) Prefix Step Local).
Qed.

Lemma actual_release : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall es z tree, List.length es <= n -> release_history i init es z tree ->
  physical_release i init es z tree.
Proof.
  intros * Ready Ow Fit Earlier Prior es z tree Len
    (pre & r & v & e & t & w & post & Cut & Prefix & Step & End & Source & Held).
  exists pre,r,v,e,t,w,post.
  refine (conj Cut (conj Prefix (conj Step (conj End (conj Held _))))).
  destruct Source as [(E & mem & l & x & ds & h & p & old & rs & c & Copy & _)|Local];[left|now right].
  exists E,mem,l,x,ds. refine (release_charge _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _
    _ Prefix Copy Step _).
  - rewrite Cut,length_app in Len. lia.
  - exact (Held [] (t,w) post eq_refl (Stay _ _ _ _)).
Qed.

From CppL Require NativeUnrTableRowAccess.

Definition loaded_expression f (T : instance) rows g ty x :=
  VObj C_Expression [(f,map_value T rows);(g,VInt ty x)].

Lemma payload_fields : forall raw q l x,
  expression_load q raw = Some (l,x) ->
  exists depth f T rows g ty,
    let payload := loaded_expression f T rows g ty x in
    root l = root q /\
    NativeCxxValue.path l = NativeCxxValue.path q ++ List.repeat PSome depth /\
    version l = (match depth with
        | 0 => version q | S _ => match version q with None => Some 0 | gen => gen end end) /\
    path_get (List.repeat PSome depth) raw = Some payload /\
    outside_at depth raw = false /\
    NativeCxxValue.copying raw = NativeCxxValue.copying payload /\
    owns_storage raw = owns_storage payload /\ copy_needs raw = copy_needs payload.
Proof.
  fix IH 1. intros raw q l x Hit. destruct raw;try discriminate Hit.
  - destruct fields as [|[key body] fields];try discriminate Hit.
    destruct body;try discriminate Hit. destruct fields as [|[lastKey lastValue] fields];try discriminate Hit.
    destruct lastValue;try discriminate Hit. destruct fields;try discriminate Hit.
    cbn [expression_load] in Hit. destruct (Pos.eqb c C_Expression) eqn:Yes;[|discriminate].
    apply Pos.eqb_eq in Yes. subst c. injection Hit as <- <-.
    exists 0,key,(Instance k v order),rows,lastKey,k0. rewrite app_nil_r. repeat split;reflexivity.
  - destruct o as [u|];[|discriminate].
    destruct (IH u (extend 0 q PSome) _ _ Hit)
      as (d & f & T & rs & g & ty & Root & Path & Tag & Rest).
    exists (S d),f,T,rs,g,ty. split;[exact Root|]. split.
    + rewrite Path. cbn [extend NativeCxxValue.path List.repeat]. now rewrite <- app_assoc.
    + split;[rewrite Tag;destruct d;cbn [extend is_dynamic version];destruct (version q);reflexivity|exact Rest].
  - destruct good;[|discriminate].
    destruct (IH raw (extend 0 q PSome) _ _ Hit)
      as (d & f & T & rs & g & ty & Root & Path & Tag & Rest).
    exists (S d),f,T,rs,g,ty. split;[exact Root|]. split.
    + rewrite Path. cbn [extend NativeCxxValue.path List.repeat]. now rewrite <- app_assoc.
    + split;[rewrite Tag;destruct d;cbn [extend is_dynamic version];destruct (version q);reflexivity|exact Rest].
Qed.

From CppL Require NativeKernelExpressionRead.

Lemma selected_fields : forall M q raw l x,
  fetch M q = Some raw -> expression_load q raw = Some (l,x) ->
  exists h body d first T rows last ty,
    let payload := loaded_expression first T rows last ty x in
    lookup (root q) M = Some (Cell h body) /\
    path_get (NativeCxxValue.path q) body = Some raw /\
    root l = root q /\
    NativeCxxValue.path l = NativeCxxValue.path q ++ List.repeat PSome d /\
    path_get (NativeCxxValue.path l) body = Some payload /\
    (fetch M l = Some payload \/
      (fetch M l = None /\ version q = None /\ version l = Some 0 /\ h <> 0 /\ d <> 0)) /\
    (NativeKernelExpressionRead.read_expression payload = None \/
      exists rs, payload = enc_expression rs x).
Proof.
  intros * Read Hit.
  destruct (payload_fields _ _ _ _ Hit)
    as (d & first & T & rows & last & ty & Root & Path & Tag & Get & _).
  unfold fetch in Read. destruct (lookup (root q) M) as [[h v]|] eqn:Here;[|discriminate].
  destruct (current q _) eqn:Fresh;[|discriminate].
  exists h,v,d,first,T,rows,last,ty.
  assert (Selected : path_get (NativeCxxValue.path l) v = Some (loaded_expression first T rows last ty x))
    by (rewrite Path,path_get_app;cbn [contents] in Read;now rewrite Read).
  refine (conj eq_refl (conj Read (conj Root (conj Path (conj Selected (conj _ _)))))).
  - unfold fetch. rewrite Root,Here. unfold current in Fresh |- *. rewrite Tag.
    destruct d;[rewrite Fresh;now left|].
    destruct (version q);[rewrite Fresh;now left|].
    destruct h;[now left|]. right. repeat split;discriminate.
  - destruct (NativeKernelExpressionRead.read_expression (loaded_expression first T rows last ty x)) as [[rs y]|] eqn:Decode;[|now left].
    apply NativeKernelExpressionRead.read_expression_exact in Decode.
    assert (y = x) by (injection Decode;auto). subst y. right. now exists rs.
Qed.

Lemma payload_projection : forall path v u p l t,
  Forall (fun st => st = PSome) path -> path_get path v = Some u ->
  expression_load p u = Some (l,t) ->
  exists depth, outside_at depth v = false /\
    (path = NativeCxxValue.path p -> NativeCxxValue.path l = List.repeat PSome depth).
Proof.
  intros path v u p l t Parts Get Hit.
  destruct (payload_fields _ _ _ _ Hit) as (d & f & T & rs & g & ty & _ & Trail & _ & _ & Bad & _).
  assert (All : path = List.repeat PSome (List.length path)).
  { clear Get. induction Parts as [|st tail -> Rest IH];[reflexivity|]. cbn. now f_equal. }
  exists (List.length path + d). split.
  - clear All. revert v Get. induction Parts as [|st tail -> Rest IH];intros v Get.
    + injection Get as ->. exact Bad.
    + cbn [path_get] in Get. destruct (step_get PSome v) as [y|] eqn:Step;[|discriminate].
      change (outside_at (S (List.length tail + d)) v = false). cbn [outside_at].
      rewrite Step. exact (IH y Get).
  - intro Eq. rewrite Trail,<- Eq,List.repeat_app. now f_equal.
Qed.

Lemma physical_copy : forall R s l rs q g tree,
  addresses R (NativeCxxValue.member l F_terms) = Some q ->
  table_in (memory (space R)) q g tree ->
  rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
  NativeUnrTableDonors.owner R s l rs.
Proof.
  intros * Addr Live Rows Fit Inc. left. exists q,g,tree. split;[exact Addr|]. split;[exact Live|].
  destruct Live as (_ & Nodes & _ & Height & Balanced).
  exact (conj Nodes (conj Height (conj Balanced (conj Rows (conj Fit Inc))))).
Qed.

Lemma nested_owner : forall d a v R T U p clear tree s l rs,
  carries_depth a (S d) v R T U ->
  root l = a -> NativeCxxValue.path l = List.repeat PSome (S d) ->
  expression (at_cell a) v = Some (p,clear) -> outgoing R = Some tree ->
  rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
  NativeUnrTableDonors.owner U s l rs.
Proof.
  intros * (_ & Installed & _ & _ & Kept) Root Path Shape Tree Rows Fit Inc.
  unfold installation in Installed. rewrite Shape,Tree in Installed.
  unfold detached in Installed. rewrite Tree in Installed.
  destruct Installed as (_ & _ & Addr & Table).
  destruct (Kept d eq_refl (next (space R)) 0 tree (conj Addr Table)) as [Here Live].
  assert (Equal : addresses U (NativeCxxValue.member l F_terms) = Some (next (space R))).
  { destruct l as [b g steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Here. }
  exact (physical_copy _ _ _ _ _ _ _ Equal Live Rows Fit Inc).
Qed.

Lemma direct_owner : forall i init start n a v R T U p clear tree s l rs,
  carries_depth a 0 v R T U -> direct_history i init start n a T U ->
  root l = a -> NativeCxxValue.path l = [] ->
  expression (at_cell a) v = Some (p,clear) -> outgoing R = Some tree ->
  rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
  NativeUnrTableDonors.owner U s l rs \/
  term_assignment i init start n a (next (space R)) tree.
Proof.
  intros * (_ & Installed & _) Kept Root Path Shape Tree Rows Fit Inc.
  unfold installation in Installed. rewrite Shape,Tree in Installed.
  unfold detached in Installed. rewrite Tree in Installed.
  destruct Installed as (_ & _ & Addr & Table).
  destruct (Kept (next (space R)) 0 tree Addr Table)
    as [Here (tag & current & Live & _ & [Same|Write])];[left|now right].
  assert (Equal : addresses U (NativeCxxValue.member l F_terms) = Some (next (space R))).
  { destruct l as [b g steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Here. }
  left. exists (next (space R)),tag,current. split;[exact Equal|]. split;[exact Live|].
  destruct Live as (_ & Nodes & _ & Height & Balanced).
  exact (conj Nodes (conj Height (conj Balanced (conj (eq_trans Same Rows) (conj Fit Inc))))).
Qed.

From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableSubtractCalls NativeUnrTableNaturalInsert.
From CppL Require NativeUnrTableSubtractLoop NativeUnrTableRangeSteps.
Local Abbreviation result_terms := NativeUnrTableSubtractLoop.result_terms.
Local Abbreviation coefficient_field := NativeUnrTableSubtractLoop.variable_field.
Local Abbreviation difference_cont := NativeUnrTableSubtractLoop.after_subscript.
Local Abbreviation charged_at i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).

Lemma difference_selection : forall R M d D p key k a,
  linked R M d D (Invoke 138 [RLoc p;RLoc key] k) ->
  same_place p (result_terms a) = true ->
  p = result_terms a /\
  exists env donor kind cur ret v y, key = coefficient_field donor /\
    k = difference_cont a env donor kind cur ret /\ root donor <> a /\
    fetch M donor = Some (VPair (V_index v) (V_wide y)) /\ fits_index v /\ fits_wide y.
Proof.
  intros * Link Match.
  inversion Link;subst.
  - match goal with H : insert_arguments _ _ 138 _ _ _ |- _ => inversion H end.
  - pose proof (NativeUnrTableDonors.place_paths _ _ Match) as Bad. discriminate.
  - pose proof (same_root _ _ Match) as Eq. cbn [result_terms NativeCxxValue.member at_cell root] in Eq.
    subst. split;[reflexivity|]. do 7 eexists.
    split;[reflexivity|]. split;[reflexivity|]. split;[eassumption|].
    split;[eassumption|]. split;eassumption.
Qed.

Definition difference_receipt i init n a slot_id returned back :=
  receiver returned = result_terms a /\ slot returned = slot_id /\
  delivered true (AtClient returned back) = true /\
  exists pre u node site fs tau own h K env donor kind cur ret ix y,
    let cmd := Invoke 138 [RLoc (result_terms a);RLoc (coefficient_field donor)]
      (difference_cont a env donor kind cur ret) in
    let caller := charged_at i tau own h cmd K in
    List.length pre < n /\ runs (initial i init) pre (u,node) /\
    calling node = Some caller /\ locate (fst u) caller = Some site /\
    walk segment event segment_step (AtSite site caller) fs (AtClient returned back) /\
    root donor <> a /\ fetch (memory (src own h)) donor = Some (VPair (V_index ix) (V_wide y)) /\
    fits_index ix /\ fits_wide y.

Lemma difference_issued : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall R entry returned back a q,
  launched_by i init n R entry (AtClient returned back) ->
  NativeUnrTableRangeSteps.subscript entry = true ->
  delivered true (AtClient returned back) = true ->
  same_place (receiver returned) (result_terms a) = true -> slot returned = q ->
  difference_receipt i init n a q returned back.
Proof.
  intros * Ready Ow Fit Earlier Prior R entry returned back a q
    (pre & u & node & site & fs & Lt & Run & <- & Call & Located & Body) Sub Flag Same Slot.
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Lt Run Call)
    as (pi & tau & own & h & K & id & args & k & Entry & Past & View & Owned & Link).
  subst entry. pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src own h) as [M d] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (subscript_origin i (fst u) tau own h K M d D m (Invoke id args k) site fs returned back
    View Heap Small Link Sub Located Body Flag) as [_ (key & ix & cont & Shape & Read)].
  injection Shape as -> -> ->.
  destruct (difference_selection _ _ _ _ _ _ _ _ Link Same)
    as [Source (env & donor & kind & cur & ret & v & y & -> & -> & Different & Get & Fits & Wide)].
  rewrite Source in Call,Located,Body.
  split;[exact Source|]. split;[exact Slot|]. split;[exact Flag|].
  exists pre,u,node,site,fs,tau,own,h,K,env,donor,kind,cur,ret,v,y. rewrite Client.
  exact (conj Lt (conj Run (conj Call (conj Located (conj Body
    (conj Different (conj Get (conj Fits Wide)))))))).
Qed.

Definition paid_difference i init start n a q base :=
  exists front r v e t w tag before g after returned p back recorded x gap,
    start <= List.length front < n /\ runs (initial i init) front (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\
    addresses (fst r) (result_terms a) = Some q /\ table_in (memory (space (fst r))) q tag before /\
    rows before = rows base /\ loan_write q before v e w after /\
    addresses (fst t) (result_terms a) = Some q /\ table_in (memory (space (fst t))) q g after /\
    A.active (fst v) = (true,AtClient returned p) /\
    difference_receipt i init n a q returned back /\
    front = recorded ++ gap /\ runs (initial i init) recorded x /\
    snd x = (A.outside true returned back,0) /\ runs x gap (r,v) /\
    forall l val, ~ In (ChangeCell false l val) gap.

Lemma assigned_difference : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall start a q tree, term_assignment i init start n a q tree -> paid_difference i init start n a q tree.
Proof.
  intros * Ready Ow Fit Earlier Prior start a q tree
    (front & r & v & e & t & w & tag & before & g & after & Bounds & Run & Step &
      Addr & Table & Rows & Write & End & Live).
  pose proof Write as (site & p & out & z & l & val & On & Wrote & Slot & Used & Eq & Put & Changed).
  pose proof (Nat.lt_le_incl _ _ (proj2 Bounds)) as Len.
  assert (Previous : receivers_before i init (List.length front)).
  { intros fs Lt. exact (Prior fs (Nat.lt_le_trans _ _ _ Lt Len)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit front r v Previous
    (prior_dispatch _ _ _ _ Earlier Len) Run) as [Owned Guard].
  rewrite On in Guard. destruct (Guard eq_refl) as [(Got & _) Space].
  destruct (receiver_table _ _ _ (directory_owned _ Owned) Got) as (g0 & old & PriorTable).
  rewrite <- Space in PriorTable.
  destruct (write_nodes _ _ _ _ _ _ Put PriorTable) as (j & _ & _ & _ & Match).
  rewrite Match in Slot. rewrite Slot in Got.
  pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Got) as Same.
  pose proof (loan_prefix i init n Ready Ow Fit Earlier front (r,v) Len Run) as Origin.
  unfold origin_of_loan in Origin. cbn [snd] in Origin. rewrite On in Origin.
  destruct Origin as (R & entry & back & recorded & x & gap & By & Sub & Flag & Cut & Prefix & At & Saved & Walk & No).
  pose proof (difference_issued _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ By Sub Flag Same Slot) as Receipt.
  exists front,r,v,e,t,w,tag,before,g,after,site,p,back,recorded,x,gap.
  exact (conj Bounds (conj Run (conj Step (conj Addr (conj Table (conj Rows (conj Write
    (conj End (conj Live (conj On (conj Receipt (conj Cut (conj Prefix (conj At (conj Walk No))))))))))))))).
Qed.

From CppL Require Import NativeUnrTableRequests NativeUnrTableSumRequest.

Lemma difference_due : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a q returned back, difference_receipt i init n a q returned back ->
  guarded back /\ payment_due i returned back.
Proof.
  intros * Ready Ow Fit Earlier Prior a q returned back
    (_ & _ & Flag & pre & u & node & site & fs & tau & own & h & K & env & donor & kind & cur & ret & ix & y &
      Lt & Run & Call & Located & Body & _).
  refine (loan_due _ _ _ Ready Ow Fit Earlier Prior (fst u)
    (charged_at i tau own h (Invoke 138 [RLoc (result_terms a);RLoc (coefficient_field donor)]
      (difference_cont a env donor kind cur ret)) K) _ _ _ eq_refl Flag).
  exists pre,u,node,site,fs. exact (conj Lt (conj Run (conj eq_refl (conj Call (conj Located Body))))).
Qed.

Lemma due_write : forall i returned p q l val,
  payment_due i returned p -> B.stepP p = Some (ChangeCell false l val,q) ->
  exists tau own h K k g j,
    p = charged_at i tau own h (Write false (referenced_term (receiver returned) g j) val k) K /\
    l = referenced_term (receiver returned) g j.
Proof.
  intros * ([|e gap] & tau & own & h & K & k & g & j & v & z & Run & Idle & Move) Step.
  - inversion Run;subst. destruct (non_table_step_exact _ _ _ Move) as [_ Wrote].
    rewrite Wrote in Step. injection Step as <- <- <-.
    exists tau,own,h,K,k,g,j. now split.
  - inversion Run as [|? ? mid ? ? One Rest];subst.
    destruct (non_table_step_exact _ _ _ One) as [_ Wrote].
    rewrite Wrote in Step. injection Step as -> _. inversion Idle;subst. contradiction.
Qed.

Lemma strict_prefix : forall x es y, runs x es y ->
  forall fs z, runs x fs z -> List.length es < List.length fs ->
  exists e t post, fs = es ++ e :: post /\ stepP y = Some (e,t) /\ runs t post z.
Proof.
  intros x es y Run. induction Run as [x|x j mid es y One More IH];intros fs z Trace Lt.
  - inversion Trace as [|? e u post ? Next Tail];subst;[inversion Lt|].
    exists e,u,post. exact (conj eq_refl (conj Next Tail)).
  - inversion Trace as [|? ? u tail ? Next Rest];subst;[inversion Lt|].
    rewrite One in Next. injection Next as <- <-.
    destruct (IH tail z Rest (le_S_n _ _ Lt)) as (e & t & post & -> & End). exists e,t,post. now split.
Qed.

Lemma later_run : forall x es y, runs x es y ->
  forall e t fs z, stepP y = Some (e,t) -> runs x fs z ->
  List.length es < List.length fs -> exists post, fs = es ++ e :: post /\ runs t post z.
Proof.
  intros * Run e t fs z Step Trace Lt.
  destruct (strict_prefix _ _ _ Run _ _ Trace Lt) as (j & u & tail & Eq & One & More).
  rewrite Step in One. injection One as <- <-. now exists tail.
Qed.

Definition post_change p x post z :=
  existsb (NativeUnrTableBuilder.affects p) post = true \/
  exists pre y request e w tail, post = pre ++ e :: tail /\ runs x pre y /\
    calling (snd y) = Some request /\ stepP y = Some (e,w) /\ runs w tail z /\ before_dispatch w tail.

Definition changed_difference i init start es z a slot_id tree :=
  paid_difference i init start (List.length es) a slot_id tree /\
  exists front r returned back tau own h K k g j value x post,
    let dest := referenced_term (receiver returned) g j in
    let before := charged_at i tau own h (Write false dest value k) K in
    let y := (r,(A.outside true returned before,0)) in
    start <= List.length front /\ es = front ++ ChangeCell false dest value :: post /\
    runs (initial i init) front y /\ stepP y = Some (ChangeCell false dest value,x) /\
    runs x post z /\ difference_receipt i init (List.length es) a slot_id returned back /\
    post_change (receiver returned) x post z.

Lemma difference_owner : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (initial i init) es z ->
  forall start a slot_id tree s l rs x,
    (exists b active policy now held mem cmd stack,
      s = src held mem /\ snd z = (A.Point (b,AtClient active (charged_at i now held mem cmd stack))
        (charged_at i now held mem cmd stack) [] policy,0)) ->
    root l = a -> NativeCxxValue.path l = [] -> rows_fit rs ->
    fetch (memory s) l = Some (enc_expression rs x) ->
    paid_difference i init start (List.length es) a slot_id tree ->
    NativeUnrTableDonors.owner (fst (fst z)) s l rs \/
    changed_difference i init start es z a slot_id tree.
Proof.
  intros * Ready Ow Fit Earlier Prior Trace start a slot_id tree s l rs coef End Root Path Rows Read Paid.
  pose proof Paid as
    (front & r & v & e & t & w & tag & before & gen & after & returned & p & back & recorded & previous & gap &
      Bounds & Run & Step & Addr & Stored & Eq & Write & Here & Live & On & Receipt & Cut & Prefix & At & Walk & No).
  destruct (difference_due _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Receipt) as [Safe Pending].
  destruct (pending_prefix _ _ _ Walk _ _ At Safe No) as (now & V & _ & _ & Route).
  cbn [snd] in V. subst v. change ((true,AtClient returned now) = (true,AtClient returned p)) in On.
  injection On as ->.
  destruct Write as (site & q & out & loc & l' & val & Active & (reply & _ & Saved) & _ & _ & -> & _).
  change ((true,AtClient returned p) = (true,AtClient site q)) in Active. injection Active as <- <-.
  cbn [A.active A.outside] in Saved. destruct Saved as (d & a' & _ & _ & Move & _).
  destruct (due_write _ _ _ _ _ _ (due_walk _ _ _ _ _ Route Pending No) Move)
    as (tau & own & h & K & k & g & j & -> & ->).
  destruct (later_run _ _ _ Run _ _ _ _ Step Trace (proj2 Bounds)) as (post & Split & Rest).
  enough (Cases : NativeUnrTableDonors.owner (fst (fst z)) s l rs \/
      post_change (receiver returned) (t,w) post z).
  { destruct Cases as [Done|Later];[now left|right]. split;[exact Paid|].
    exists front,r,returned,back,tau,own,h,K,k,g,j,val,(t,w),post.
    exact (conj (proj1 Bounds) (conj Split (conj Run (conj Step (conj Rest (conj Receipt Later)))))). }
  destruct (last_request _ _ _ Rest) as [Quiet|More];[|right;now right].
  destruct (existsb (NativeUnrTableBuilder.affects (receiver returned)) post) eqn:Clear;[right;now left|left].
  destruct (disarmed_write i _ _ _ _ _ _ _ _ _ _ Step) as (out' & next & Place & Same).
  pose proof (proj1 Receipt) as Source.
  assert (Client : client_return i (t,w) post z s (receiver returned) (client_memory next)).
  { split.
    { rewrite Source. unfold outside_vector. reflexivity. }
    split.
    { destruct (unarmed_prefix _ _ _ Rest _ _ Place Quiet) as (last & Passed & _).
      exists out',next,last. exact (conj Place (conj Passed Clear)). }
    split;[|exact End]. exists out',next. split;[|exact Same].
    exact (f_equal (fun v => snd (A.active (fst v))) Place). }
  pose proof (paid_rows launched_cache _ _ _ Ready Ow Fit Earlier Prior
    front r returned tau own h K k g j val (t,w) out' next post z s T_terms (enc_terms rs) ltac:(rewrite Split,length_app;cbn [List.length];lia) Run Step Place Rest Client)
    as History.
  rewrite Source in History.
  assert (Get : fetch (memory s) (at_cell a) = Some (enc_expression rs coef)).
  { destruct l as [b u steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps.
    unfold fetch in Read |- *. cbn [root version NativeCxxValue.path at_cell] in Read |- *.
    destruct (lookup a (memory s)) as [[g' body]|];[|discriminate].
    destruct (current _ _) eqn:Good in Read;[exact Read|discriminate]. }
  destruct (NativeUnrTableRowAccess.expression_table launched_cache _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ (conj Get (conj Rows (NativeUnrTableRowAccess.IndexedHere _ _ _ _ _ _ _ _ History))))
    as (slot & stamp & current & Installed & Table & Holds).
  left. exists slot,stamp,current. split;[|now split].
  destruct l as [b u steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Installed.
Qed.

From CppL Require Import NativeUnrTableChangedStep.

(* A payment is the actual Write through the reference returned by
   operator[]. Recover both the physical rows and the matching source map
   immediately after the payment, before following any later operation. *)
Definition term_payment i init a (pre : list event) (x : point) :=
  exists front r returned tau own h K k g j value,
    let dest := referenced_term (receiver returned) g j in
    let before := charged_at i tau own h (Write false dest value k) K in
    let y := (r,(A.outside true returned before,0)) in
    let e := ChangeCell false dest value in
    receiver returned = result_terms a /\ pre = front ++ [e] /\
    runs (initial i init) front y /\ stepP y = Some (e,x).

From CppL Require NativeUnrTableSumCalls.

Definition paid_subscript i init a pre (x : point) :=
  exists prefix data node e t rest rho held mem K key k ix slot tag tree keys g,
    let p := result_terms a in let source := src held mem in
    let cmd := Invoke 138 [RLoc p;RLoc key] k in
    pre = prefix ++ e :: rest /\ runs (initial i init) prefix (data,node) /\
    stepP (data,node) = Some (e,t) /\ runs t rest x /\
    calling node = Some (charged_at i rho held mem cmd K) /\
    writes_at (memory source) cmd p /\ fetch (memory source) key = Some (V_index ix) /\
    addresses (fst data) p = Some slot /\ table_in (memory (space (fst data))) slot tag tree /\
    keyed_by tree keys /\ map_at T_terms (rows tree) g source p.

Lemma paid_map_with : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a pre x, List.length pre <= n -> term_payment i init a pre x ->
  paid_subscript i init a pre x /\
  exists slot tag t keys T out after,
    addresses (fst (fst x)) (result_terms a) = Some slot /\
    table_in (memory (space (fst (fst x)))) slot tag t /\ keyed_by t keys /\
    snd x = (A.outside false out after,0) /\
    fetch (response_memory after) (result_terms a) = Some (map_value T (rows t)).
Proof.
  intros * Ready Ow Fit Earlier Prior a pre x Bound
    (front & r & returned & tau & own & h & K & k & g & j & value & Eq & -> & Beg & Step).
  pose proof Bound as Limit.
  rewrite length_app in Bound. cbn [List.length] in Bound.
  set (dest := referenced_term (receiver returned) g j) in *.
  set (before := charged_at i tau own h (Write false dest value k) K) in *.
  set (y := (r,(A.outside true returned before,0))) in *.
  destruct (disarmed_write i _ _ _ _ _ _ _ _ _ _ Step) as (out & after & At & Same).
  destruct (loan_prefix i init _ Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Limit)
    front y ltac:(rewrite length_app;cbn [List.length];lia) Beg)
    as (R & entry & back & recorded & previous & gap & By & Sub & Flag & Cut & Prefix & End & Saved & Walk & No).
  destruct By as (prefix & data & node & site & events & Lt & Run & <- & Call & Located & Body).
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ (Nat.lt_le_trans _ _ _ Lt Limit) Run Call) as (pi & rho & held & mem & stack & id & args & cont & Point & Past & View & Owned & Link).
  subst entry.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src held mem) as [M c] eqn:Source.
  unfold store in Link. destruct (space (fst data)) as [D m] eqn:Space.
  pose proof (subscript_origin i (fst data) rho held mem stack M c D m
    (Invoke id args cont) site events returned back View Space Small Link Sub Located Body Flag)
    as [_ (key & ix & k0 & Shape & Read)].
  injection Shape as -> -> ->.
  split.
  { destruct (NativeUnrTableSumCalls.subscript_table _ _ _ _ _ _ _ Link)
      as (slot & tag & tree & keys & stamp & Address & Stored & Indexed & AtMap).
    destruct (strict_prefix _ _ _ Run _ _ (one_more _ _ _ _ _ Beg Step) Lt)
      as (e & t & rest & Parts & One & Suffix).
    exists prefix,data,node,e,t,rest,rho,held,mem,stack,key,k0,ix,slot,tag,tree,keys,stamp.
    rewrite Source,Space,<-Eq.
    refine (conj Parts (conj Run (conj One (conj Suffix (conj Call (conj _
      (conj Read (conj Address (conj Stored (conj Indexed AtMap)))))))))).
    left. split.
    - intros rs Bad. pose proof (map_fetch _ _ _ _ _ AtMap) as Got.
      cbn [memory] in Got,Bad. rewrite Got in Bad. discriminate.
    - left. exists 138%positive,key,[],k0,ix. exact (conj eq_refl Read). }
  assert (Delivered : delivered_rows i init n (fst data) 138 (receiver returned)
        returned back out (client_memory after) x).
  { right. split;[reflexivity|].
    exists recorded,previous,gap,r,g,j,value,tau,own,h,K,k,after.
    split;[rewrite Cut,length_app in Bound;lia|].
    exact (conj Prefix (conj Saved (conj End (conj Walk (conj No (conj Step (conj At eq_refl))))))). }
  destruct (delivered_finish launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ Delivered)
    as [Done Save].
  destruct (NativeUnrTableRowAccess.indexed_reply i (fst data) rho held mem stack M c D m 138
    (receiver returned) key [] k0 ix site events returned back out (client_memory after)
    Owned Space Small View ltac:(discriminate) Link eq_refl Read Located Body Done)
    as (slot & tag & t & keys & T & Addr & Stored & Keys & Returned).
  exists slot,tag,t,keys,T,out,after. rewrite Save,<- Eq,<- Same.
  exact (conj Addr (conj Stored (conj Keys (conj At Returned)))).
Qed.

Lemma paid_map : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a pre x, List.length pre <= n -> term_payment i init a pre x ->
  exists slot tag t keys T out after,
    addresses (fst (fst x)) (result_terms a) = Some slot /\
    table_in (memory (space (fst (fst x)))) slot tag t /\ keyed_by t keys /\
    snd x = (A.outside false out after,0) /\
    fetch (response_memory after) (result_terms a) = Some (map_value T (rows t)).
Proof.
  intros * Ready Ow Fit Earlier Prior a pre x Bound Paid.
  exact (proj2 (paid_map_with i init n Ready Ow Fit Earlier Prior a pre x Bound Paid)).
Qed.


Lemma changed_zero : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a T rs value,
  let p := A.client_point (fst v) in
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  changed_step i init T rs (result_terms a) (r,v) e (t,w) ->
  changed_client i init v e w (result_terms a) T rs ->
  lookup a (client_memory (A.client_point (fst w))) = Some (Cell 0 value) ->
  exists b start back, A.active (fst v) = (b,AtClient start p) /\
    B.stepP p = Some (e,back) /\ direct_change i init p (result_terms a) T rs e.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Begin Step Changed Fresh.
  pose proof Changed as (flag & site & back & End & Now & Was & Lost & Count & [Text|Client]).
  2: { destruct Client as (b & start & pi & d & On & Past & View & Off & Move).
       exists b,start,back. split;[exact On|]. split;[exact Move|].
       exact (proj2 (client_assignment i init n Ready Ow Fit Earlier pre (r,v) e (t,w) a F_terms
         T rs (Nat.lt_le_incl _ _ Len) Begin Step Changed b start On)). }
  exfalso. apply Lost.
  destruct Text as (b & E & wait & ctx & st & final & On & Advance & Receive &
    rho & own & h & K & cmd & At & Mut).
  rewrite Now in Fresh. rewrite At in Was.
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Len) Begin) as Origin.
  unfold in_text in Origin. rewrite On,At in Origin.
  destruct Origin as (prefix & data & node & from & events & Lt & Run & Mem & Call & Located & Body).
  rewrite <- Mem in Located.
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ Lt Run Call) as (pi & tau & held & mem & J & id & args & k & Entry & Past & Base & Owned & Link).
  injection Entry as -> -> -> -> ->.
  destruct (write_at_generation i (fst data) _ _ _ _ _ _ _ _ from events E wait ctx st final site back
      Base Link Mut Located Body Receive) as (q & _ & _ & Match & _ & Keep).
  destruct (NativeKernelObjectMatch.place_dec q (result_terms a)) as [Eq|Apart].
  - rewrite (proj1 (Match a value Eq Fresh)). exact Was.
  - exact (Keep a F_terms T Apart rs Was).
Qed.


Lemma routed_term_target : forall R M d D p key k a g j,
  linked R M d D (Invoke 138 [RLoc p;RLoc key] k) ->
  root (result_terms a) = root (referenced_term p g j) ->
  NativeKernelProjectionApart.divergent (NativeCxxValue.path (referenced_term p g j))
    (NativeCxxValue.path (result_terms a)) = false -> p = result_terms a.
Proof.
  intros * Link Root Hit. inversion Link;subst.
  - match goal with H : insert_arguments _ _ 138 _ _ _ |- _ => inversion H end.
  - discriminate Hit.
  - exact (f_equal result_terms (eq_sym Root)).
Qed.

Lemma armed_payment : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e x a T rs returned past,
    let p := A.client_point (fst v) in
    List.length pre < n -> runs (initial i init) pre (r,v) ->
    stepP (r,v) = Some (e,x) -> A.active (fst v) = (true,AtClient returned p) ->
    B.stepP p = Some (e,past) -> direct_change i init p (result_terms a) T rs e ->
    term_payment i init a (pre ++ [e]) x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Begin Step On Move
    (pi & G & picks & J & s & b & q & val & f & N & stamp & -> & _ & _ & _ & _ & _ & _ & Root & Hit).
  pose proof (loan_prefix i init n Ready Ow Fit Earlier pre (r,v) (Nat.lt_le_incl _ _ Len) Begin) as Origin.
  unfold origin_of_loan in Origin. cbn [snd] in Origin. rewrite On in Origin.
  destruct Origin as (R & entry & back & recorded & previous & gap & By & Sub & Flag & Cut & Prefix & End & Saved & Walk & No).
  destruct (loan_due _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ By Sub Flag) as [Safe Pending].
  destruct (pending_prefix _ _ _ Walk _ _ End Safe No) as (now & V & Guard & _ & Route').
  cbn [snd] in V. subst v. change (guarded p) in Guard.
  destruct (guard_move _ _ _ Guard Move) as [(l & value & Eq)|[Bad _]];[|contradiction].
  injection Eq as -> <- <-.
  destruct (due_write _ _ _ _ _ _ (due_walk _ _ _ _ _ Route' Pending No) Move)
    as (tau & own & h & K & k & g & j & Write & ->).
  unfold p in Write. cbn [A.outside A.client_point] in Write. subst now.
  destruct By as (prefix & data & node & site & events & Lt & Run & <- & Call & Located & Body).
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ Lt Run Call) as (psi & rho & held & mem & stack & id & args & cont & Point & Past & View & Owned & Link).
  subst entry.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src held mem) as [M c] eqn:Source.
  unfold store in Link. destruct (space (fst data)) as [D m] eqn:Space.
  pose proof (subscript_origin i (fst data) rho held mem stack M c D m
    (Invoke id args cont) site events returned back View Space Small Link Sub Located Body Flag)
    as [_ (key & ix & k0 & Shape & Read)].
  injection Shape as -> -> ->.
  exists pre,r,returned,tau,own,h,K,k,g,j,val.
  exact (conj (routed_term_target _ _ _ _ _ _ _ _ _ _ Link Root Hit) (conj eq_refl (conj Begin Step))).
Qed.


Definition direct_end i (z : point) a s :=
  forall last, P.observes i (snd z) last -> store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last) /\
    exists value, lookup a (memory s) = Some (Cell 0 value) /\ outside_at 0 value = false.

Lemma at_zero_after_change : forall i init n,
  ready i -> owed i -> earlier i init n ->
  forall prefix r v e t w post z a T rs s,
  runs (initial i init) prefix (r,v) ->
  changed_step i init T rs (result_terms a) (r,v) e (t,w) ->
  runs (t,w) post z -> List.length prefix + S (List.length post) <= n ->
  direct_end i z a s ->
  exists val, lookup a (client_memory (A.client_point (fst w))) = Some (Cell 0 val) /\ outside_at 0 val = false.
Proof.
  intros * Ready Ow Earlier. intros * Beg
    (pi & d & fs & last & old & gen & now & Past & View & Step & _ & Follow & After & _ & _ & Low & Seen & _)
    Tail Bound Final.
  destruct (continued _ _ _ _ _ _ _ Ready Past Follow) as [Le [theta Moved]].
  assert (Present : forall d, P.observes i (snd (z : point)) d ->
      ~ NativeUnrTableStable.retired a (snd d) /\
      exists state val, store_of (snd d) = Some state /\ lookup a (memory state) = Some (Cell 0 val) /\
        outside_at 0 val = false).
  { intros q End. destruct (Final _ End) as (Store & Alive & obj & Get & Expr).
    split;[exact Alive|]. exists s,obj. exact (conj Store (conj Get Expr)). }
  destruct (expression_interval 0 _ _ _ Ready Ow Earlier _ _ _ Tail (prefix ++ [e]) theta last a 0
    (fun _ => True) (one_more _ _ _ _ _ Beg Step) ltac:(rewrite length_app;cbn [List.length];lia)
    Moved After (Nat.lt_le_trans _ _ _ Low Le) Present ltac:(intros;exact I))
    as (_ & st & g & val & At & Here & Small & Keep).
  assert (g = 0) by lia. subst g. exists val.
  rewrite (observed_memory _ _ _ _ After At) in Here. exact (conj Here (proj1 (Keep eq_refl))).
Qed.

Lemma zero_after_change : forall i init n,
  ready i -> owed i -> earlier i init n ->
  forall prefix r v e t w post z a T rs s,
  runs (initial i init) prefix (r,v) ->
  changed_step i init T rs (result_terms a) (r,v) e (t,w) ->
  runs (t,w) post z -> List.length prefix + S (List.length post) <= n ->
  direct_end i z a s ->
  exists val, lookup a (client_memory (A.client_point (fst w))) = Some (Cell 0 val).
Proof.
  intros * Ready Ow Earlier. intros * Beg Change Tail Bound Final.
  destruct (at_zero_after_change _ _ _ Ready Ow Earlier _ _ _ _ _ _ _ _ _ _ _ _ Beg Change Tail Bound Final)
    as [val [Fresh _]]. now exists val.
Qed.

From CppL Require NativeCxxOperands NativeKernelPathReplacement NativeKernelProjectionApart
  NativeKernelSelectorReplacement NativeUnrBufferStoreSites NativeUnrBufferStack.

Definition map_effect N a f T rs b q w :=
  (NativeCxxValue.path q = [PField f] /\
    fetch N (NativeCxxValue.member (at_cell a) f) = Some w /\ w <> map_value T rs /\
    ((b = true /\ NativeUnrBufferStack.container_value w) \/
     (b = false /\ ((exists base, q = NativeCxxValue.member base f /\
       NativeUnrBufferStack.range_field f = false /\ NativeUnrBufferStack.member_initialized f w) \/ w = map_value T [])))) \/
  (exists j tail key val tag first left second right updated,
    NativeCxxValue.path q = PField f :: PRow j :: tail /\ j < List.length rs /\
    nth_error rs j = Some (key,val) /\
    path_set tail w (VPair key val) = Some (VObj tag [(first,left);(second,right)]) /\
    list_set j (left,right) rs = Some updated /\ updated <> rs /\
    fetch N (NativeCxxValue.member (at_cell a) f) = Some (map_value T updated)).

Lemma map_effect_at : forall i G tau F s b q w k N a f T rs g tail,
  owed i -> led i G (tau,Running (Write b q w k) F s) ->
  map_at T rs g s (NativeCxxValue.member (at_cell a) f) ->
  assign b (memory s) q w = Some N ->
  root q = a -> f <> s_second -> NativeCxxValue.path q = PField f :: tail ->
  fetch N (NativeCxxValue.member (at_cell a) f) <> Some (map_value T rs) ->
  map_effect N a f T rs b q w.
Proof.
  intros * Ow Run (v & CellAt & _ & Field) Write Root Distinct Path Lost.
  change (lookup a (memory s) = Some (Cell g v)) in CellAt.
  change (path_get [PField f] v = Some (map_value T rs)) in Field.
  unfold assign in Write. rewrite Root,CellAt,Path in Write.
  destruct (current _ _) eqn:Now;[|discriminate]. cbn [contents] in Write.
  destruct (path_set _ _ _) as [after|] eqn:SetAt;[|discriminate]. injection Write as Eq.
  pose proof SetAt as Initial.
  apply NativeKernelPathReplacement.path_write_parts in SetAt as (m & m' & Get & Inner & _).
  assert (Found : m = map_value T rs) by (cbn [path_get] in Field;rewrite Get in Field;now injection Field).
  subst m.
  assert (Changed : fetch N (NativeCxxValue.member (at_cell a) f) = Some m').
  { destruct (members_written w tail m' [PField f] v _ ltac:(constructor;[eexists;reflexivity|constructor]) Field Inner)
      as (v' & Put & At).
    cbn [app] in Put. unfold fetch. change (root (NativeCxxValue.member (at_cell a) f)) with a.
    rewrite <- Eq,(NativeCxxHeapLogic.lookup_update_same _ _ _ _ CellAt).
    change (path_get [PField f] after = Some m').
    assert (Match : v' = after).
    { rewrite Put in Initial. now injection Initial. }
    now rewrite <- Match. }
  destruct tail as [|st tail].
  - injection Inner as <-. left. split;[exact Path|]. split;[exact Changed|].
    split;[intros ->;contradiction|].
    assert (Read : fetch (memory s) q = Some (map_value T rs)).
    { unfold fetch. rewrite Root,CellAt,Now,Path. exact Field. }
    destruct (NativeUnrBufferStoreSites.classified_store _ _ _ _ _ _ _
      (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
      as [Container|[[-> [(base & name & Place & Range & _ & Init) _]]|
        [(old & Fetch & Op)|[(pre & last & Ends & Kind) _]]]].
    + now left.
    + right. split;[reflexivity|]. left. exists base. rewrite Place in Path.
      change (NativeCxxValue.path base ++ [PField name] = [] ++ [PField f]) in Path.
      apply app_inj_tail in Path as [_ Same]. injection Same as ->. exact (conj Place (conj Range Init)).
    + rewrite Read in Fetch. injection Fetch as <-.
      destruct b.
      * left. split;[reflexivity|]. inversion Op;subst;try discriminate.
        match goal with Eq : adapt _ _ ?val = Some _ |- _ =>
          destruct val;try discriminate Eq;injection Eq as <-;exact I end.
      * right. split;[reflexivity|]. right.
        destruct (NativeUnrBufferStoreSites.nonstructural _ _ Op) as [[_ [Impossible _]]|[_ Moved]];
          [discriminate|exact Moved].
    + rewrite Path in Ends. change ([] ++ [PField f] = pre ++ [last]) in Ends.
      apply app_inj_tail in Ends as [_ <-]. destruct Kind as [[j H]|H];[discriminate|injection H as EqF;contradiction].
  - right. apply NativeKernelPathReplacement.path_write_parts in Inner as (value & new & Row & Sub & Put).
    destruct st;try discriminate Row.
    cbn [step_get map_value] in Row.
    match type of Row with context[nth_error rs ?j] =>
      destruct (nth_error rs j) as [[key val]|] eqn:Entry;[|discriminate];
      injection Row as <-;exists j,tail,key,val
    end.
    destruct (NativeKernelSelectorReplacement.row_replacement _ _ _ _ _ _ _ Put)
      as (tag & first & lhs & second & rhs & updated & Pair & -> & New).
    exists tag,first,lhs,second,rhs,updated. split;[exact Path|].
    split;[apply (proj1 (nth_error_Some _ _));rewrite Entry;discriminate|].
    split;[exact Entry|]. split;[rewrite <-Pair;exact Sub|].
    split;[exact New|]. split;[intro Same;subst updated;apply Lost;exact Changed|exact Changed].
Qed.

(* Member initialization is at a whole object and exchange is at a
   subscript result. Neither can replace a pair or its key here. *)
Lemma nested_object : forall i G tau F s replace dest w k pre last,
  owed i -> NativeUnrBufferJoin.led i G (tau,Running (Write replace dest w k) F s) ->
  NativeCxxValue.path dest = pre ++ [last] -> pre <> [] ->
  ((exists j, last = PRow j) \/ last = PField s_first) ->
  forall c fs, w = VObj c fs ->
    replace = false /\ exists old, fetch (memory s) dest = Some old /\ w = moved_from old.
Proof.
  intros * Ow Run Path Nested Last.
  assert (NoIndex : ~ NativeUnrBufferStack.subscript_place dest).
  { intros (head & st & Eq & Kind). rewrite Path in Eq. apply app_inj_tail in Eq as [_ <-].
    destruct Last as [[u ->]| ->];destruct Kind as [[j Eq]|Eq];discriminate. }
  intros c fs Eq. destruct replace.
  { destruct (NativeUnrTableCacheTag.structural_write _ _ _ _ _ _ _ _ Ow Run)
      as [[Bad _]|[[_ Site]|Sub]];[subst w;contradiction| |contradiction].
    destruct (proj1 (Site ltac:(rewrite Eq;exact I))) as [Whole|(head & name & Tail & Allowed)].
    - rewrite Path in Whole. apply app_eq_nil in Whole as [_ Bad]. discriminate.
    - rewrite Path in Tail. apply app_inj_tail in Tail as [_ Same].
      destruct Last as [[j ->]| ->];[discriminate|injection Same as <-;discriminate]. }
  split;[reflexivity|].
  destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) as (_ & _ & fresh & Code & _ & _ & Read & _).
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  2: { now exfalso;apply NoIndex;exact (proj1 (Index eq_refl)). }
  remember false as b eqn:Flag in Site.
  destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op _|q x Seen Index].
  - discriminate.
  - change (NativeCxxValue.path p ++ [PField f] = pre ++ [last]) in Path.
    apply app_inj_tail in Path as [<- _]. contradiction (Nested (proj2 Born)).
  - exists old. split;[exact (Read _ _ Seen)|].
    subst b. destruct (NativeUnrBufferStoreSites.nonstructural _ _ Op) as [[Bad _]|[_ Move]];
      [rewrite Eq in Bad;discriminate|exact Move].
  - exfalso. exact (NoIndex (proj1 (Index eq_refl))).
Qed.

Lemma pair_write : forall i G tau F s replace dest w k N a f T rs g,
  owed i -> NativeUnrBufferJoin.led i G (tau,Running (Write replace dest w k) F s) ->
  map_at T rs g s (NativeCxxValue.member (at_cell a) f) -> assign replace (memory s) dest w = Some N ->
  root dest = a -> map_effect N a f T rs replace dest w ->
  forall j, NativeCxxValue.path dest = [PField f;PRow j] ->
    replace = false /\ exists key item, nth_error rs j = Some (key,item) /\
      w = moved_from (VPair key item).
Proof.
  intros * Ow Run (v & Lookup & _ & Field) Put Root Effect.
  change (lookup a (memory s) = Some (Cell g v)) in Lookup.
  change (path_get [PField f] v = Some (map_value T rs)) in Field.
  unfold assign in Put. rewrite Root,Lookup in Put.
  destruct (current dest _) eqn:Now;[|discriminate].
  assert (Read : fetch (memory s) dest = path_get (NativeCxxValue.path dest) v).
  { unfold fetch. now rewrite Root,Lookup,Now. }
  intros j Path.
  destruct Effect as [(Full & _)|(u & tail & key & item & c & first & lhs & second & rhs & now &
    At & _ & Index & Write & _)].
  { rewrite Path in Full. discriminate. }
  rewrite Path in At. injection At as <- <-.
  destruct (nested_object _ _ _ _ _ _ _ _ _ [PField f] (PRow j)
    Ow Run Path ltac:(discriminate) (or_introl (ex_intro _ j eq_refl)) c [(first,lhs);(second,rhs)]
    ltac:(injection Write;trivial)) as [Flag (old & Get & Move)].
  split;[exact Flag|]. exists key,item. split;[exact Index|].
  rewrite Read,Path in Get.
  change (path_get ([PField f] ++ [PRow j]) v = Some old) in Get.
  rewrite NativeCxxLogic.path_get_app,Field in Get. cbn [map_value path_get step_get] in Get.
  rewrite Index in Get. injection Get as <-. exact Move.
Qed.

Definition term_mutation i init client a T rs e :=
  exists pi G tau F s q val k N before after,
    let d := (tau,Running (Write false q val k) F s) in
    e = ChangeCell false q val /\ reaches drawing reply event count (stepping i) pi (begun i init) d /\ led i G d /\ B.observes i client d /\
    map_at T rs 0 s (result_terms a) /\ assign false (memory s) q val = Some N /\
    lookup a (memory s) = Some (Cell 0 before) /\ lookup a N = Some (Cell 0 after) /\
    outside_at 0 before = false /\ outside_at 0 after = false /\
    root q = a /\ fetch N (result_terms a) <> Some (map_value T rs) /\
    (forall out, B.stepP client = Some (e,out) -> N = client_memory out) /\
    map_effect N a F_terms T rs false q val.

Lemma term_write_at_zero : forall i init client a T rs e back after,
  ready i -> owed i -> H.outside join (snd (snd client)) = true ->
  B.stepP client = Some (e,back) ->
  lookup a (client_memory back) = Some (Cell 0 after) -> outside_at 0 after = false ->
  direct_change i init client (result_terms a) T rs e ->
  term_mutation i init client a T rs e.
Proof.
  intros * Ready Ow Out Move Fresh Here
    (pi & G & tau & F & s & b & q & val & k & N & g & -> & Past & Led & View &
     Map & Put & Lost & Root & Same).
  change (a = root q) in Root.
  change (NativeKernelProjectionApart.divergent (NativeCxxValue.path q) [PField F_terms] = false) in Same.
  destruct (client_pace _ _ _ _ _ _ _ Ready Past View Out Move)
    as (active & last & _ & Run & Image).
  unfold on,stepping,pace in Run. cbn [snd fst NativeUnrMachine.step NativeUnrMachine.perform rest_of] in Run.
  rewrite Put in Run. injection Run as <-.
  assert (End : N = client_memory back).
  { destruct back as [E [rho code]],Image as [_ At]. cbn [snd] in At.
    inversion At;subst;reflexivity. }
  rewrite <-End in Fresh.
  pose proof Put as Write.
  pose proof Map as (before & Old & _ & Get).
  change (lookup a (memory s) = Some (Cell g before)) in Old.
  unfold assign in Write. rewrite <-Root,Old in Write.
  destruct (current _ _) eqn:Now;[|discriminate]. cbn [contents generation] in Write.
  destruct (path_set _ _ _) as [body|] eqn:SetAt;[|discriminate].
  injection Write as Eq. rewrite <- Eq,(NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old) in Fresh.
  destruct b;[discriminate|]. injection Fresh as -> ->.
  assert (Act : NativeUnrMachine.step (environment i) (fun _ _ => k) (fun _ _ => k) 0
    (Running (Write false q val k) F s) =
      Some (ChangeCell false q val,Running k F (State N (next s)))).
  { cbn [NativeUnrMachine.step NativeUnrMachine.perform rest_of]. now rewrite Put. }
  assert (Was : outside_at 0 before = false).
  { exact (proj1 (expression_below_write _ _ _ _ _ SetAt
      (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Led Act) Here)). }
  exists pi,G,tau,F,s,q,val,k,N,before,after.
  refine (conj eq_refl (conj Past (conj Led (conj View (conj Map (conj Put
    (conj Old (conj _ (conj Was (conj Here (conj (eq_sym Root) (conj Lost _)))))))))))).
  { rewrite <- Eq. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old). }
  split.
  { intros out Step. rewrite Move in Step. injection Step as <-. exact End. }
  pose proof (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Led Act) as Whole.
  destruct (NativeCxxValue.path q) as [|st tail] eqn:Path.
  { injection SetAt as ->. specialize (Whole 0 0 eq_refl). congruence. }
  cbn [NativeKernelProjectionApart.divergent] in Same.
  destruct (NativeCxxOperands.step_same st (PField F_terms)) eqn:Match;[|discriminate].
  apply NativeCxxOperands.step_same_iff in Match. subst st.
  exact (map_effect_at i G tau F s false q val k N a F_terms T rs 0 tail Ow Led Map Put
    (eq_sym Root) ltac:(discriminate) Path Lost).
Qed.

Lemma term_edit_at_zero : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix r v e t w a T rs value b label back,
  let p := A.client_point (fst v) in
  List.length prefix <= n -> runs (initial i init) prefix (r,v) ->
  changed_step i init T rs (result_terms a) (r,v) e (t,w) ->
  changed_client i init v e w (result_terms a) T rs ->
  A.active (fst v) = (b,AtClient label p) -> B.stepP p = Some (e,back) ->
  direct_change i init p (result_terms a) T rs e ->
  lookup a (client_memory (A.client_point (fst w))) = Some (Cell 0 value) ->
  outside_at 0 value = false ->
  term_mutation i init p a T rs e /\ rs <> [].
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Start Change Client On Move DirectWrite Fresh Current.
  pose proof (proj1 (client_assignment i init n Ready Ow Fit Earlier prefix (r,v) e (t,w)
    a F_terms T rs Len Start Change Client b label On)) as Outside.
  destruct Client as (flag & id & now & _ & Eq & _ & _ & _ & [Text|Visible]).
  { destruct Text as (mark & E & wait & ctx & st & final & At & _). cbn [snd] in At. rewrite On in At. discriminate. }
  destruct Visible as (id' & out0 & rho & src' & _ & _ & _ & _ & Last).
  cbn [snd] in Last,Eq. unfold p in Move. rewrite Move in Last. injection Last as <-. rewrite Eq in Fresh.
  pose proof (term_write_at_zero _ _ _ a T rs _ _ _ Ready Ow Outside Move Fresh Current DirectWrite) as Edit.
  split;[exact Edit|]. intros ->.
  destruct Edit as (phi & G & tau & F & m & q & item & k & N & initial' & final &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Effect).
  destruct Effect as [(_ & _ & Diff & [[False _]|[_ [(base & _ & Bad & _)|Reset]]])|
    (j & suffix & key & val & tag & first & lhs & second & rhs & updated & _ & Less & _)].
  - discriminate.
  - discriminate Bad.
  - exact (Diff Reset).
  - inversion Less.
Qed.

Lemma changed_empty : forall i init (es : list event) z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> direct_end i z a s ->
  forall pre x post T, List.length pre + List.length post <= List.length es ->
    runs (initial i init) pre x -> changed_on i init T [] (result_terms a) x post z -> False.
Proof.
  intros * Ready Ow Fit Earlier Prior End pre x post T Len Through
    (front & [r' node] & e & [t' out] & rest & Part & Head & Change & Client & Rest).
  set (base := pre ++ front).
  pose proof (routed_join _ _ _ _ _ Through Head) as Start.
  assert (Size : List.length base + S (List.length rest) <= List.length es).
  { unfold base. rewrite length_app. rewrite Part,(length_app front (e :: rest)) in Len. cbn [List.length] in Len. lia. }
  destruct (at_zero_after_change _ _ _ Ready Ow Earlier base r' node e t' out rest z a T []
    s Start Change Rest Size End) as (value & Fresh & Current).
  destruct (changed_zero _ _ _ Ready Ow Fit Earlier Prior base r' node e t' out a T []
    value ltac:(lia) Start Change Client Fresh) as (b & label & back & On & Move & DirectWrite).
  exact (proj2 (term_edit_at_zero i init (List.length es) Ready Ow Fit Earlier
    base r' node e t' out a T [] value b label back ltac:(lia) Start Change Client On Move DirectWrite Fresh Current) eq_refl).
Qed.

Lemma empty_terms_unchanged : forall i init es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> direct_end i z a s ->
  forall prefix r v val t w post T, es = prefix ++ BeginCell val :: post ->
    runs (initial i init) prefix (r,v) -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
    runs (t,w) post z -> opens_slot a r v (BeginCell val) t ->
    path_get [PField F_terms] val = Some (map_value T []) ->
    fetch (memory s) (result_terms a) = Some (map_value T []).
Proof.
  intros * Ready Ow Fit Earlier Prior End. intros * Cut Beg Step Tail Open Empty.
  destruct (NativeUnrTableStable.current_map T [] s (result_terms a) eq_refl)
    as [[gen Same]|Lost];[exact (map_fetch _ _ _ _ _ Same)|].
  exfalso.
  destruct (opening_route _ _ es Ready Ow Fit Earlier _ _ _ _ _ _ _ _ Cut Beg Step Open)
    as (Len & Lt & Through & rho & d' & first & Next & After & Clock & Old & Here & Slot).
  assert (Map : map_at T [] 0 first (result_terms a)).
  { exists val. exact (conj Slot (conj (or_introl eq_refl) Empty)). }
  exact (changed_empty i init es z a s Ready Ow Fit Earlier Prior End _ _ _ _ Len Through
    (first_changed_step launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ Tail
      _ _ _ _ _ _ _ _ _ Through Len Next After Here Map eq_refl Old
      (fun d Seen => conj (proj1 (End _ Seen)) (proj1 (proj2 (End _ Seen)))) Lost)).
Qed.

Definition unarmed_terms i init start es z a :=
  exists prefix r v e x post T rs client,
    let p := A.client_point (fst v) in
    start <= List.length prefix /\ es = prefix ++ e :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (e,x) /\ runs x post z /\
    A.active (fst v) = (false,AtClient client p) /\
    changed_step i init T rs (result_terms a) (r,v) e x /\
    changed_client i init v e (snd x) (result_terms a) T rs /\
    direct_change i init p (result_terms a) T rs e /\ term_mutation i init p a T rs e /\ rs <> [] /\
    exists pre y rest slot tag t keys out after,
      start <= List.length pre /\ prefix = pre ++ rest /\
      runs (initial i init) pre y /\ runs y rest (r,v) /\
      term_payment i init a pre y /\ paid_subscript i init a pre y /\
      addresses (fst (fst y)) (result_terms a) = Some slot /\
      table_in (memory (space (fst (fst y)))) slot tag t /\ keyed_by t keys /\
      snd y = (A.outside false out after,0) /\ rs = rows t /\
      fetch (response_memory after) (result_terms a) = Some (map_value T rs).

Definition term_row a (rs : list (value * value)) e :=
  exists q w j tail, e = ChangeCell false q w /\ root q = a /\
    NativeCxxValue.path q = PField F_terms :: PRow j :: tail /\ j < List.length rs.

Lemma changed_client_memory : forall i init v e w p T rs client d t N,
  A.active (fst v) = (false,AtClient client (A.client_point (fst v))) ->
  changed_client i init v e w p T rs ->
  P.observes i w d -> store_of (snd d) = Some t ->
  (forall out, B.stepP (A.client_point (fst v)) = Some (e,out) -> N = client_memory out) ->
  N = memory t.
Proof.
  intros * On (flag & id & now & _ & Eq & _ & _ & _ & [Text|Visible]) Final Now Back.
  { destruct Text as (mark & E & wait & ctx & st & finish & At & _). rewrite On in At. discriminate. }
  destruct Visible as (id' & out0 & rho & src' & _ & _ & _ & _ & Last).
  pose proof (NativeUnrTableChangedStep.observed_memory _ _ _ _ Final Now) as Store.
  rewrite Eq in Store. now rewrite (Back _ Last),Store.
Qed.

Lemma term_row_after : forall i init es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> direct_end i z a s ->
  (forall T, fetch (memory s) (result_terms a) <> Some (map_value T [])) ->
  forall prefix r v e x post T rs client,
    es = prefix ++ e :: post -> runs (initial i init) prefix (r,v) ->
    stepP (r,v) = Some (e,x) -> runs x post z ->
    A.active (fst v) = (false,AtClient client (A.client_point (fst v))) ->
    changed_step i init T rs (result_terms a) (r,v) e x ->
    changed_client i init v e (snd x) (result_terms a) T rs ->
    term_mutation i init (A.client_point (fst v)) a T rs e ->
    term_row a rs e.
Proof.
  intros * Ready Ow Fit Earlier Prior End Nonempty. intros * Cut Begin One Tail On Change Client
    (phi & G & tau & F & m & q & item & k & N & initial' & final &
      -> & _ & _ & _ & _ & _ & _ & _ & _ & _ & Root & _ & Back & Effect).
  destruct Effect as [(_ & After & _ & [[False _]|[_ [(base & _ & Bad & _)|Reset]]])|
    (j & suffix & key & val & tag & first & lhs & second & rhs & updated & Path & InRange & _)].
  - discriminate.
  - discriminate Bad.
  - exfalso.
    destruct Change as (hist & start' & events & last & old & stamp & current &
      Was & _ & _ & _ & Follow & Final & _ & _ & Low & Now & _).
    destruct (continued _ _ _ _ _ _ _ Ready Was Follow) as (More & theta & Moved).
    rewrite (changed_client_memory _ _ _ _ _ _ _ _ _ _ _ _ On Client Final Now Back),Reset in After.
    destruct (NativeUnrTableStable.current_map T [] current (result_terms a) eq_refl)
      as [[g' Clear]|Impossible];[|contradiction].
    assert (Size : List.length (prefix ++ [ChangeCell false q item]) + List.length post <= List.length es).
    { rewrite Cut,!length_app. cbn [List.length]. lia. }
    pose proof (one_more _ _ _ _ _ Begin One) as Trace.
    exact (changed_empty i init es z a s Ready Ow Fit Earlier Prior End _ _ _ T Size Trace
      (first_changed_step launched_cache i init (List.length es)
        Ready Ow Fit Earlier Prior _ _ _ Tail _ _ _ _ _ _ _ _ _
        Trace Size Moved Final Now Clear eq_refl (Nat.lt_le_trans _ _ _ Low More)
        (fun d Seen => conj (proj1 (End _ Seen)) (proj1 (proj2 (End _ Seen)))) (Nonempty T))).
  - exists q,item,j,suffix. exact (conj eq_refl (conj Root (conj Path InRange))).
Qed.

From CppL Require NativeKernelComparison.

Definition term_pair_edit (rs : list (value * value)) e :=
  forall dest w j, e = ChangeCell false dest w ->
    NativeCxxValue.path dest = [PField F_terms;PRow j] ->
    exists n item, nth_error rs j = Some (V_index n,item) /\
      w = VPair (V_index n) (moved_from item) /\ moved_from item <> item.

Lemma term_pair_write : forall i init client a T rs e keys, owed i ->
  map fst rs = map (fun n => V_index n) keys ->
  term_mutation i init client a T rs e -> term_pair_edit rs e.
Proof.
  intros * Ow Keys (pi & G & tau & F & s & q & val & k & N & before & after &
    -> & _ & Run & _ & Map & Put & _ & _ & _ & _ & Root & _ & _ & Effect) dest w j Eq Path.
  injection Eq as <- <-.
  destruct (pair_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Map Put Root Effect j Path)
    as [_ (key & item & Index & Move)].
  pose proof (in_map fst _ _ (nth_error_In _ _ Index)) as InKeys.
  rewrite Keys in InKeys. apply in_map_iff in InKeys as (n & Name & _).
  change (V_index n = key) in Name. subst key.
  change (val = VPair (V_index n) (moved_from item)) in Move.
  exists n,item. split;[exact Index|]. split;[exact Move|].
  destruct Effect as [(Full & _)|(u & tail & key & old & c & first & lhs & second & rhs & now &
    At & _ & Entry & Write & Update & Changed & _)].
  { rewrite Path in Full. discriminate. }
  rewrite Path in At. injection At as <- <-. rewrite Index in Entry. injection Entry as <- <-.
  rewrite Move in Write.
  change (Some (VPair (V_index n) (moved_from item)) = Some (VObj c [(first,lhs);(second,rhs)])) in Write.
  injection Write as _ _ <- _ <-.
  intro Same. rewrite Same,(list_set_at _ _ _ _ _ Index) in Update.
  rewrite <- (NativeKernelComparison.skipn_nth _ _ _ _ Index),firstn_skipn in Update.
  injection Update as ->. contradiction.
Qed.

Definition indexed_as (edit : list (value * value) -> event -> Prop) i init start es z a :=
  exists pre paid middle r v label e x post T rs,
    start <= List.length pre /\ es = (pre ++ middle) ++ e :: post /\
    runs (initial i init) pre paid /\ runs paid middle (r,v) /\
    term_payment i init a pre paid /\ paid_subscript i init a pre paid /\
    stepP (r,v) = Some (e,x) /\ runs x post z /\
    A.active (fst v) = (false,AtClient label (A.client_point (fst v))) /\
    term_mutation i init (A.client_point (fst v)) a T rs e /\ term_row a rs e /\ edit rs e.

Definition indexed_edit := indexed_as term_pair_edit.

Lemma unarmed_index_with : forall (edit : list (value * value) -> event -> Prop) i init start es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> direct_end i z a s ->
  (forall T, fetch (memory s) (result_terms a) <> Some (map_value T [])) ->
  (forall prefix r v e x post T rs keys client,
    es = prefix ++ e :: post -> runs (initial i init) prefix (r,v) ->
    stepP (r,v) = Some (e,x) -> runs x post z ->
    A.active (fst v) = (false,AtClient client (A.client_point (fst v))) ->
    changed_client i init v e (snd x) (result_terms a) T rs ->
    changed_step i init T rs (result_terms a) (r,v) e x ->
    map fst rs = map (fun n => V_index n) keys ->
    term_mutation i init (A.client_point (fst v)) a T rs e ->
    term_row a rs e -> term_pair_edit rs e -> edit rs e) ->
  unarmed_terms i init start es z a -> indexed_as edit i init start es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior End Nonempty Allow
    (prefix & r & v & e & x & post & T & rs & client &
      Age & Cut & Begin & One & Tail & On & Change & Client & _ & Edit & _ &
      pre & paid & middle & slot & tag & t & keys & out & after &
      Age' & -> & Beg & Rest & Pay & Called & _ & _ & Sorted & _ & Rows & _).
  exists pre,paid,middle,r,v,client,e,x,post,T,rs.
  refine (conj Age' (conj Cut (conj Beg (conj Rest (conj Pay (conj Called (conj One
    (conj Tail (conj On (conj Edit _)))))))))).
  pose proof (term_row_after i init es z a s Ready Ow Fit Earlier Prior End Nonempty
        _ _ _ _ _ _ _ _ _ Cut Begin One Tail On Change Client Edit) as Row.
  split;[exact Row|]. refine (Allow _ _ _ _ _ _ _ _ keys client Cut Begin One Tail On Client Change _ Edit Row _).
  - rewrite Rows. exact (proj1 Sorted).
  - exact (term_pair_write _ _ _ _ T rs e keys Ow ltac:(rewrite Rows;exact (proj1 Sorted)) Edit).
Qed.

Lemma unarmed_index : forall i init start es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> direct_end i z a s ->
  (forall T, fetch (memory s) (result_terms a) <> Some (map_value T [])) ->
  unarmed_terms i init start es z a -> indexed_edit i init start es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior End Nonempty.
  exact (unarmed_index_with term_pair_edit i init start es z a s Ready Ow Fit Earlier Prior End Nonempty
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair => Pair)).
Qed.

Lemma payment_in_run : forall i init start es z a slot_id tree,
  changed_difference i init start es z a slot_id tree ->
  exists pre x post, start < List.length pre /\ es = pre ++ post /\
    runs (initial i init) pre x /\ runs x post z /\ term_payment i init a pre x.
Proof.
  intros * (_ & front & r & returned & back & tau & own & h & K & k & g & j & value & x & post &
    Size & Split & Prefix & Step & Rest & Receipt & _).
  set (e := ChangeCell false (referenced_term (receiver returned) g j) value) in *.
  exists (front ++ [e]),x,post. split;[rewrite length_app;cbn [List.length];lia|].
  split;[now rewrite <- app_assoc|]. split;[exact (one_more _ _ _ _ _ Prefix Step)|].
  split;[exact Rest|]. exists front,r,returned,tau,own,h,K,k,g,j,value.
  exact (conj (proj1 Receipt) (conj eq_refl (conj Prefix Step))).
Qed.



Lemma payment_owner : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (initial i init) es z ->
  forall start a s l rs x,
    (exists b active policy now held mem cmd stack,
      s = src held mem /\ snd z = (A.Point (b,AtClient active (charged_at i now held mem cmd stack))
        (charged_at i now held mem cmd stack) [] policy,0)) ->
    direct_end i z a s ->
    root l = a -> NativeCxxValue.path l = [] -> rows_fit rs ->
    fetch (memory s) l = Some (enc_expression rs x) ->
    forall pre y post, start <= List.length pre -> es = pre ++ post ->
      runs (initial i init) pre y -> runs y post z -> term_payment i init a pre y ->
      NativeUnrTableDonors.owner (fst (fst z)) s l rs \/ unarmed_terms i init start es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior Trace start a s l rs x End Direct Root Path Rows Read.
  assert (Get : fetch (memory s) (at_cell a) = Some (enc_expression rs x)).
  { destruct l as [b u steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps.
    unfold fetch in Read |- *. cbn [root version NativeCxxValue.path at_cell] in Read |- *.
    destruct (lookup a (memory s)) as [[g' body]|];[|discriminate].
    destruct (current _ _) eqn:Good in Read;[exact Read|discriminate]. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms rs)) Get eq_refl) as Entries.
  change (fetch (memory s) (result_terms a) = Some (map_value T_terms (enc_terms rs))) in Entries.
  assert (Final : forall d, P.observes i (snd z) d -> ~ NativeUnrTableStable.retired a (snd d) /\
    exists s' body,store_of (snd d) = Some s' /\ lookup a (memory s') = Some (Cell 0 body) /\ outside_at 0 body = false).
  { intros d Seen. destruct (Direct _ Seen) as (At & Live & body & Found & Valid).
    split;[exact Live|exists s,body;auto]. }
  enough (Go : forall bound pre y post, List.length post < bound -> start <= List.length pre ->
      es = pre ++ post -> runs (initial i init) pre y -> runs y post z -> term_payment i init a pre y ->
      NativeUnrTableDonors.owner (fst (fst z)) s l rs \/ unarmed_terms i init start es z a).
  { intros pre y post. exact (Go (S (List.length post)) pre y post (Nat.lt_succ_diag_r _)). }
  induction bound as [|bound IH]; intros pre y post Small Age Cut Prefix Tail Pay;[lia|].
  assert (Total : List.length pre + List.length post <= List.length es) by now rewrite Cut,length_app.
  destruct (paid_map_with _ _ _ Ready Ow Fit Earlier Prior a pre y ltac:(lia) Pay)
    as [Called (slot & tag & t & keys & T & out & after & Addr & Stored & Sorted & At & Fetch)].
  assert (Now : snd (A.active (fst (snd y))) = AtClient out after) by now rewrite At.
  destruct (NativeUnrTableStable.current_map T (rows t) s (result_terms a) eq_refl) as [[g Same]|Lost].
  - assert (Eq : rows t = enc_terms rs).
    { pose proof (map_fetch _ _ _ _ _ Same) as Match. rewrite Entries in Match.
      unfold map_value in Match. now injection Match. }
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
      as (pi & d & Past & View & _).
    destruct (response_at _ _ _ _ _ _ _ View Now Fetch) as (source & Source & Map & Low).
    rewrite <- Map in Fetch.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Fetch Low) as Below.
    destruct (rows_path _ _ _ Ready Ow Fit Earlier Prior y post z Tail pre pi d a Prefix Total Past View Below Final
               slot tag t Addr Stored)
      as (Found & stamp & current' & Here & _ & [SameRows|Write]).
    + left;left. exists slot,stamp,current'. split.
      * destruct l as [b u steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Found.
      * split;[exact Here|]. destruct Here as (_ & Nodes & _ & H & Balance).
        exact (conj Nodes (conj H (conj Balance (conj (eq_trans SameRows Eq)
          (conj Rows (NativeUnrTableRowAccess.indexed_order _ _ _ Sorted Eq)))))).
    + pose proof (assigned_difference _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Write) as Paid.
      destruct (difference_owner _ _ _ _ Ready Ow Fit Earlier Prior Trace _ _ _ _ _ _ _ _
           End Root Path Rows Read Paid) as [Owner|Changed];[now left|].
      destruct (payment_in_run _ _ _ _ _ _ _ _ Changed) as (pre' & y' & post' & Lt & Split & Beg & Rest & Pay').
      assert (Len : List.length pre + List.length post = List.length pre' + List.length post')
        by now rewrite <-!length_app,<-Cut,<-Split.
      exact (IH pre' y' post' ltac:(lia) ltac:(lia) Split Beg Rest Pay').
  - destruct (response_change launched_cache _ _ _ Ready Ow Fit Earlier Prior pre y post z out after (result_terms a) T (rows t) s
      Prefix Tail Total Now eq_refl Fetch (fun d Seen => conj (proj1 (Direct _ Seen)) (proj1 (proj2 (Direct _ Seen)))) Lost)
      as (front & [r v] & e & [t' w] & rest & Part & Head & Change & Client & Rest).
    set (first := pre ++ front).
    assert (Whole : es = first ++ e :: rest) by (unfold first; now rewrite Cut,Part,app_assoc).
    pose proof (routed_join _ _ _ _ _ Prefix Head) as Start.
    assert (Size : List.length first + S (List.length rest) <= List.length es) by now rewrite Whole,length_app.
    destruct (at_zero_after_change _ _ _ Ready Ow Earlier first r v e t' w rest z a T (rows t) s Start Change Rest Size Direct)
      as (value & Fresh & Current).
    pose proof Change as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Step & _).
    destruct (changed_zero _ _ _ Ready Ow Fit Earlier Prior first r v e t' w a T (rows t) value ltac:(lia) Start Change Client Fresh)
      as ([|] & label & back & On & Move & DirectWrite).
    + pose proof (armed_payment _ _ _ Ready Ow Fit Earlier Prior first r v e (t',w) a T (rows t) label back
        ltac:(lia) Start Step On Move DirectWrite) as Again.
      assert (Small' : List.length rest < bound) by (rewrite Part,length_app in Small;cbn [List.length] in Small;lia).
      assert (Age' : start <= List.length (first ++ [e])) by (unfold first;rewrite !length_app;lia).
      exact (IH (first ++ [e]) (t',w) rest Small' Age' ltac:(rewrite Whole,<-app_assoc;reflexivity)
        (one_more _ _ _ _ _ Start Step) Rest Again).
    + right. exists first,r,v,e,(t',w),rest,T,(rows t),label. split;[unfold first;rewrite length_app;lia|].
      refine (conj Whole (conj Start (conj Step (conj Rest (conj On (conj Change (conj Client (conj DirectWrite _)))))))).
      destruct (term_edit_at_zero i init (List.length es) Ready Ow Fit Earlier
        first r v e t' w a T (rows t) value false label back ltac:(lia)
        Start Change Client On Move DirectWrite Fresh Current) as [Edit Many].
      split;[exact Edit|]. split;[exact Many|].
      exists pre,y,front,slot,tag,t,keys,out,after.
      exact (conj Age (conj eq_refl (conj Prefix (conj Head (conj Pay (conj Called (conj Addr
        (conj Stored (conj Sorted (conj At (conj eq_refl Fetch))))))))))).
Qed.

(* Looking through an optional or a successful expected chooses exactly
   the value whose copy is charged. Keep the actual source path. *)
Lemma payload_demands : forall raw q l x,
  expression_load q raw = Some (l,x) ->
  exists payload steps, root l = root q /\
    NativeCxxValue.path l = NativeCxxValue.path q ++ steps /\
    path_get steps raw = Some payload /\
    NativeCxxValue.copying raw = NativeCxxValue.copying payload /\
    owns_storage raw = owns_storage payload /\ copy_needs raw = copy_needs payload.
Proof.
  intros * Hit. destruct (payload_fields _ _ _ _ Hit) as (d & f & T & rs & g & ty & Root & Path & _ & Get & _ & Rest).
  exists (loaded_expression f T rs g ty x),(List.repeat PSome d).
  exact (conj Root (conj Path (conj Get Rest))).
Qed.

Lemma payload_bill : forall M q raw l x rs,
  fetch M q = Some raw -> expression_load q raw = Some (l,x) ->
  fetch M l = Some (enc_expression rs x) -> rs <> [] ->
  forall cont, NativeUnrLibrary.copy raw cont =
    Acquire (List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rs)) (cont raw).
Proof.
  intros * Read Hit Selected Nonempty cont.
  destruct (payload_demands _ _ _ _ Hit) as (payload & steps & Root & Path & Get & Copy & Own & Need).
  unfold fetch in Read,Selected. rewrite Root in Selected.
  destruct (lookup _ M) as [cell0|];[|discriminate].
  destruct (current q cell0), (current l cell0);try discriminate.
  rewrite Path,path_get_app,Read,Get in Selected. injection Selected as ->.
  unfold NativeUnrLibrary.copy. rewrite Copy,Own,Need,expression_copies,expression_owns,expression_needs.
  destruct rs;[contradiction|reflexivity].
Qed.

Definition projected_copy i init start es (z : point) q f s v R :=
  let U := fst (fst z) in let n := List.length es in
  forall raw l x ds k body,
    Forall (fun st => st = PSome) (NativeCxxValue.path q) ->
    lookup (root q) (memory s) = Some (Cell 0 body) ->
    fetch (memory s) q = Some raw -> expression_load q raw = Some (l,x) -> f raw = Acquire ds k ->
    exists depth, outside_at depth body = false /\ NativeCxxValue.path l = List.repeat PSome depth /\
      (forall p clear tree rs,
       expression (at_cell (root q)) v = Some (p,clear) -> outgoing R = Some tree ->
       rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
       fetch (memory s) l = Some (enc_expression rs x) -> rs <> [] ->
       ds = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rs) ->
       (NativeUnrTableDonors.own_copy U s l x ds /\
         NativeUnrTableRowAccess.row_origin i init n U (Load q f) s) \/
       (depth = 0 /\ changed_difference i init start es z (root q) (next (space R)) tree /\
         unarmed_terms i init start es z (root q) /\ indexed_edit i init start es z (root q))).

Lemma projected_owner : forall i init start es (z : point) q f s v R T,
  let U := fst (fst z) in let n := List.length es in
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  runs (initial i init) es z ->
  (exists b active policy now held mem cmd stack,
    s = src held mem /\ snd z = (A.Point (b,AtClient active (charged_at i now held mem cmd stack))
      (charged_at i now held mem cmd stack) [] policy,0)) ->
  (forall body depth, lookup (root q) (memory s) = Some (Cell 0 body) ->
     outside_at depth body = false -> carries_depth (root q) depth v R T U /\
     (depth = 0 -> direct_history i init start n (root q) T U)) ->
  projected_copy i init start es z q f s v R.
Proof.
  intros * Ready Ow Suitable Earlier Prior Trace End Kept raw l x ds k body Auto Found Read Hit Fee.
  pose proof Read as Get. unfold fetch in Get. rewrite Found in Get.
  destruct (current _ _);[|discriminate]. cbn [contents] in Get.
  destruct (payload_projection _ _ _ _ _ _ Auto Get Hit) as (depth & Bad & Steps).
  specialize (Steps eq_refl). exists depth. split;[exact Bad|]. split;[exact Steps|].
  intros p clear tree rs Shape Out Rows Fit Inc Receipt Nonempty Bill.
  destruct (Kept _ _ Found Bad) as [Carry History].
  assert (Cases : NativeUnrTableDonors.owner U s l rs \/
    (depth = 0 /\ changed_difference i init start es z (root q) (next (space R)) tree /\
         unarmed_terms i init start es z (root q) /\ indexed_edit i init start es z (root q))).
  { destruct depth as [|d].
    - destruct (direct_owner _ _ _ _ _ _ _ _ _ _ _ _ s _ _ Carry (History eq_refl)
        (load_root _ _ _ _ Hit) Steps Shape Out Rows Fit Inc) as [Owner|Write];[now left|].
      pose proof (assigned_difference _ _ _ Ready Ow Suitable Earlier Prior _ _ _ _ Write) as Paid.
      destruct (difference_owner _ _ _ _ Ready Ow Suitable Earlier Prior Trace _ _ _ _ _ _ _ _
        End (load_root _ _ _ _ Hit) Steps Fit Receipt Paid) as [Owner|Changed];[now left|].
      assert (Direct : direct_end i z (root q) s).
      { destruct End as (b & active & policy & now & held & mem & cmd & stack & -> & Eq).
        intros last Observed. rewrite Eq in Observed.
        rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Observed)).
        split;[reflexivity|]. split.
        - intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found))).
        - exists body. now split. }
      destruct (payment_in_run _ _ _ _ _ _ _ _ Changed) as (pre & y & post & Age & Cut & Begin & Rest & Pay).
      destruct (payment_owner _ _ _ _ Ready Ow Suitable Earlier Prior Trace start _ _ _ _ _
        End Direct (load_root _ _ _ _ Hit) Steps Fit Receipt pre y post (Nat.lt_le_incl _ _ Age) Cut Begin Rest Pay)
        as [Owner|Mismatch];[now left|right].
      refine (conj eq_refl (conj Changed (conj Mismatch _))).
      refine (unarmed_index i init start es z (root q) s Ready Ow Suitable Earlier Prior Direct _ Mismatch).
      intros T0 Empty.
      assert (Base : fetch (memory s) (at_cell (root q)) = Some (enc_expression rs x)).
      { unfold fetch in Receipt |- *. rewrite (load_root _ _ _ _ Hit),Found in Receipt.
        destruct (current _ _) eqn:OK in Receipt;[|discriminate].
        rewrite Steps in Receipt. cbn [root at_cell version] in *. rewrite Found. exact Receipt. }
      pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms rs)) Base eq_refl) as Entries.
      change (fetch (memory s) (result_terms (root q)) = Some (map_value T_terms (enc_terms rs))) in Entries.
      rewrite Empty in Entries. destruct rs;[contradiction|discriminate].
    - left. exact (nested_owner _ _ _ _ _ _ _ _ _ s _ _ Carry
        (load_root _ _ _ _ Hit) Steps Shape Out Rows Fit Inc). }
  destruct Cases as [Owner|Changed];[left|now right].
  split.
  { exists rs. exact (conj Receipt (conj Owner (conj Nonempty Bill))). }
  left. left. intros raw' l' x' ds' k' Read' Hit' Fee' _.
  rewrite Read in Read'. injection Read' as <-. rewrite Hit in Hit'. injection Hit' as <- <-.
  rewrite Fee in Fee'. injection Fee' as <- _.
  exists rs. exact (conj Receipt (conj Owner (conj Nonempty Bill))).
Qed.

(* The charge that supplied the detached tree also supplied the row
   encoding and order. The new read may unwrap the expression. *)
Definition released_copy i init prefix before start es (z : point) q f s val tree :=
  let U := fst (fst z) in let n := List.length es in
  exists pre r v e t w post, prefix = pre ++ e :: post /\
    runs (initial i init) pre (r,v) /\ stepP (r,v) = Some (e,(t,w)) /\
    runs (t,w) post before /\ retained_until tree (t,w) post /\
    (released_local r v e t tree \/
     exists E mem source y bill rs,
      charged_release i init pre r v e t tree E mem source y bill /\
      rows tree = enc_terms rs /\ fetch (memory mem) source = Some (enc_expression rs y) /\
      forall raw l x cont body p clear,
       Forall (fun st => st = PSome) (NativeCxxValue.path q) ->
       lookup (root q) (memory s) = Some (Cell 0 body) ->
       fetch (memory s) q = Some raw -> expression_load q raw = Some (l,x) ->
       f raw = NativeUnrLibrary.copy raw cont ->
       expression (at_cell (root q)) val = Some (p,clear) ->
       fetch (memory s) l = Some (enc_expression rs x) ->
       (NativeUnrTableDonors.own_copy U s l x bill /\
        f raw = Acquire bill (cont raw) /\
        NativeUnrTableRowAccess.row_origin i init n U (Load q f) s) \/
       (NativeCxxValue.path l = [] /\ unarmed_terms i init start es z (root q) /\ indexed_edit i init start es z (root q))).

Lemma released_projection : forall i init prefix before start es z q f s val tree,
  projected_copy i init start es z q f s val (fst (fst before)) ->
  outgoing (fst (fst before)) = Some tree -> physical_release i init prefix before tree ->
  released_copy i init prefix before start es z q f s val tree.
Proof.
  intros * Projection Out (pre & r & v & e & t & w & post & Cut & Begin & Step & End & Keep & Path).
  exists pre,r,v,e,t,w,post. refine (conj Cut (conj Begin (conj Step (conj End (conj Keep _))))).
  destruct Path as [(E & mem & source & y & bill & Paid)|Local];[right|now left].
  pose proof Paid as
    (front & u & node & event0 & rs & h & place0 & old & _ & _ & _ & _ & Read & _ & Many & Bill &
     _ & _ & _ & _ & (_ & _ & _ & _ & Fit & Inc) & _ & _ & Rows & _).
  exists E,mem,source,y,bill,rs. refine (conj Paid (conj Rows (conj Read _))).
  intros raw l x cont body p clear Auto Fresh Loaded Hit Copy Shape Selected.
  rewrite (payload_bill _ _ _ _ _ _ Loaded Hit Selected Many cont),<-Bill in Copy.
  destruct (Projection _ _ _ _ _ _ Auto Fresh Loaded Hit Copy)
    as (depth & _ & Steps & Access).
  destruct (Access _ _ _ _ Shape Out Rows Fit Inc Selected Many Bill)
    as [[Owned Origin]|[-> [_ Changed]]].
  - left. exact (conj Owned (conj Copy Origin)).
  - right. exact (conj Steps Changed).
Qed.

From CppL Require NativeUnrTableCacheOrigin NativeUnrTableBuilder.

Definition generation_write i (permit : drawing -> Prop) (relation : value -> value -> Prop) pi d es z a g v :=
  exists prefix sigma K s p w k u h old N after tail,
    let start := (sigma,Running (Write true p w k) K s) in
    let finish := (u,Running k K (State N (next s))) in
    es = prefix ++ ChangeCell true p w :: tail /\
    course drawing reply event count (stepping i) pi d prefix start /\
    stepping i (pi (count start)) start = Some (ChangeCell true p w,finish) /\
    course drawing reply event count (stepping i) pi finish tail z /\
    permit start /\ root p = a /\ g = S h /\
    lookup a (memory s) = Some (Cell h old) /\
    assign true (memory s) p w = Some N /\
    path_set (NativeCxxValue.path p) w old = Some after /\
    relation after v.

Lemma generation_write_before : forall i permit relation pi d e y es z a g v,
  stepping i (pi (count d)) d = Some (e,y) ->
  generation_write i permit relation pi y es z a g v ->
  generation_write i permit relation pi d (e::es) z a g v.
Proof.
  intros * One (prefix & sigma & K & s & p & w & k & u & h & old & N & after & tail & -> & Beg & Rest).
  exists (e::prefix),sigma,K,s,p,w,k,u,h,old,N,after,tail.
  split;[reflexivity|]. split;[econstructor;eassumption|exact Rest].
Qed.

Lemma fixed_course_with : forall n i (permit : drawing -> Prop) (relation : value -> value -> Prop),
  (forall v, relation v v) ->
  (forall w u v, relation w u -> relation u v -> relation w v) ->
  (forall d ev y pick, permit d -> n <= count d -> stepping i pick d = Some (ev,y) -> permit y) ->
  (forall sigma K s p w k g v N after,
    permit (sigma,Running (Write false p w k) K s) -> root p < n ->
    lookup (root p) (memory s) = Some (Cell g v) -> assign false (memory s) p w = Some N ->
    path_set (NativeCxxValue.path p) w v = Some after -> relation v after) ->
  forall pi d es z, course drawing reply event count (stepping i) pi d es z ->
  forall s t a g v, permit d -> n <= count d ->
  store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  a < n -> ~ In (EndCell a) es -> lookup a (memory t) = Some (Cell g v) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> relation w v) /\
    (h < g -> generation_write i permit relation pi d es z a g v).
Proof.
  intros * Self Chain Progress WriteAt. intros * Steps. induction Steps as [d|[sigma x] ev y es z One Steps IH];
    intros s t a g v Frames Clock Before After Old Live Found.
  - rewrite Before in After. injection After as <-.
    exists g,v. split;[exact Found|]. split;[lia|]. split;[auto|intros;lia].
  - pose proof One as NextStep. pose proof (Progress _ _ _ _ Frames Clock One) as Next.
    unfold on, stepping, pace in One. cbn [snd fst] in One.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[e u]|] eqn:Step; [|discriminate].
    injection One as <- <-.
    assert (Good : ~ spoiled u).
    { intros [Bad|Bad]; subst u; inversion Steps; subst; discriminate. }
    assert (Ready : exists w, store_of u = Some w).
    { destruct u as [| |[| | |]]; try (eexists; reflexivity); exfalso; apply Good;
        [left|right]; reflexivity. }
    destruct Ready as [w Kept].
    cbn [snd] in Before. change (n <= clock_of x) in Clock.
    assert (Small : n <= clock_of u).
    { destruct (NativeUnrPlatforms.step_clock _ _ _ _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]];
        [lia|contradiction|rewrite Eq; exact Clock]. }
    destruct (IH _ _ _ _ _ Next Small Kept After Old (fun InTail => Live (or_intror InTail)) Found)
      as (k & value & Read & Le & Later & Grew).
    assert (Earlier : k < g -> generation_write i permit relation pi (sigma,x) (e::es) z a g v).
    { intro Lt. exact (generation_write_before _ _ _ _ _ _ _ _ _ _ _ _ NextStep (Grew Lt)). }
    assert (Cases : NativeUnrBufferEvidence.spares a e \/
       exists b q r, e = ChangeCell b q r /\ a = root q).
    { destruct e;try (left;exact I).
      - left. intro Eq. subst. exact (Live (or_introl eq_refl)).
      - destruct (Nat.eq_dec a (root p)) as [Same|Apart].
        + right. do 3 eexists. exact (conj eq_refl Same).
        + left. exact Apart. }
    destruct Cases as [Safe|(b & q & r & -> & ->)].
    + assert (At : NativeUnrBufferEvidence.cell_at a (memory s) x).
      { unfold NativeUnrBufferEvidence.cell_at. rewrite Before. reflexivity. }
      pose proof (NativeUnrBufferEvidence.cell_step _ _ _ _ _ _ _ _ _ At ltac:(lia) Step Safe) as Same.
      unfold NativeUnrBufferEvidence.cell_at in Same. rewrite Kept in Same. rewrite Same in Read.
      exists k,value. exact (conj Read (conj Le (conj Later Earlier))).
    + pose proof (NativeUnrTableBuilder.changed_image _ _ _ _ _ _ _ _ _ _ _ Step Before Kept) as Put.
      pose proof Put as Typed. unfold assign in Put.
      destruct (lookup (root q) (memory s)) as [[h old]|] eqn:Prior;[|discriminate].
      destruct (current _ _);[|discriminate].
      destruct (path_set _ _ _) as [after|] eqn:Write;[|discriminate].
      injection Put as Eq. rewrite <- Eq,(NativeCxxHeapLogic.lookup_update_same _ _ _ _ Prior) in Read.
      injection Read as <- <-. exists h,old. split;[reflexivity|]. cbn [contents generation] in *.
      destruct b.
      * split;[lia|]. split;[intros;lia|]. intro More.
        destruct (Nat.eq_dec (S h) g) as [Same|Less];[|apply Earlier;lia].
        destruct (NativeUnrTableStable.change_command _ _ _ _ _ _ _ _ _ Step Before Kept)
          as (j & K & Eqx & Equ & Tick). subst x u.
        destruct w as [N clock]. cbn [memory next] in Typed,Tick. subst clock.
        eexists [],sigma,K,s,q,r,j,_,h,old,N,after,es.
        split;[reflexivity|]. split;[constructor|]. split;[exact NextStep|].
        split;[exact Steps|]. split;[exact Frames|]. split;[reflexivity|]. split;[lia|].
        split;[exact Prior|]. split;[exact Typed|]. split;[exact Write|now apply Later].
      * split;[lia|]. split;[|exact Earlier]. intros Same.
        destruct (NativeUnrTableStable.change_command _ _ _ _ _ _ _ _ _ Step Before Kept)
          as (j & K & Eqx & _). subst x.
        exact (Chain old after v (WriteAt _ _ _ _ _ _ _ _ _ _ Frames Old Prior Typed Write)
          (Later ltac:(lia))).
Qed.

Lemma fixed_course : forall n i (permit : drawing -> Prop) (relation : value -> value -> Prop),
  (forall v, relation v v) ->
  (forall w u v, relation w u -> relation u v -> relation w v) ->
  (forall d ev y pick, permit d -> n <= count d -> stepping i pick d = Some (ev,y) -> permit y) ->
  (forall sigma K s p w k g v N after,
    permit (sigma,Running (Write false p w k) K s) -> root p < n ->
    lookup (root p) (memory s) = Some (Cell g v) -> assign false (memory s) p w = Some N ->
    path_set (NativeCxxValue.path p) w v = Some after -> relation v after) ->
  forall pi d es z, course drawing reply event count (stepping i) pi d es z ->
  forall s t a g v, permit d -> n <= count d ->
  store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  a < n -> ~ In (EndCell a) es -> lookup a (memory t) = Some (Cell g v) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> relation w v).
Proof.
  intros * Self Chain Progress WriteAt. intros * Run. intros * Permit Bound Before After Low Live Found.
  destruct (fixed_course_with _ _ _ _ Self Chain Progress WriteAt _ _ _ _ Run _ _ _ _ _
    Permit Bound Before After Low Live Found) as (h & old & Prior & Le & Same & _).
  exists h,old. exact (conj Prior (conj Le Same)).
Qed.

Definition terms_width depth T n v :=
  exists rs tail, path_get (List.repeat PSome depth) v =
    Some (VObj C_Expression ((F_terms,map_value T rs)::tail)) /\ List.length rs = n.

Lemma width_shape : forall depth T n v, terms_width depth T n v ->
  outside_at depth v = false /\
  (0 < n -> forall p, exists q, NativeUnrTableStorage.expression p v = Some (q,false)).
Proof.
  induction depth as [|depth IH];intros T n v (rs & tail & Here & Size).
  - injection Here as ->. split;[reflexivity|]. intros Positive p.
    destruct rs;[cbn in Size;lia|]. eexists;reflexivity.
  - cbn [List.repeat path_get] in Here. destruct (step_get PSome v) as [child|] eqn:Read;[|discriminate].
    destruct (IH T n child (ex_intro _ rs (ex_intro _ tail (conj Here Size)))) as [Bad Shape].
    split;[cbn [outside_at];now rewrite Read|]. intros Good p.
    destruct v;try discriminate Read;first [destruct o|destruct good];try discriminate Read;
      injection Read as <-;exact (Shape Good (extend 0 p PSome)).
Qed.

Lemma no_terms_reset_to_rows : forall i G sigma K s p w k,
  owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  forall depth, NativeCxxValue.path p = List.repeat PSome depth ++ [PField F_terms] ->
  forall T rs, w = map_value T rs -> rs = [].
Proof.
  intros * Ow Run depth Path T rs ->.
  destruct (NativeUnrBufferStoreSites.classified_store _ _ _ _ _ _ _
    (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
    as [[Bad _]|[(_ & (base & name & Place & Range & _) & _)|
      [(old & _ & Op)|[(pre & last & Ends & Kind) _]]]].
  - discriminate.
  - rewrite Place in Path. change (NativeCxxValue.path base ++ [PField name] = List.repeat PSome depth ++ [PField F_terms]) in Path.
    apply app_inj_tail in Path as [_ Same]. injection Same as ->. discriminate Range.
  - destruct (NativeUnrBufferStoreSites.nonstructural _ _ Op) as [[Leaf _]|[_ Moved]];
      [discriminate|].
    destruct old;try discriminate Moved;[cbn [moved_from] in Moved;destruct (Pos.eqb _ _) in Moved;discriminate|now injection Moved].
  - rewrite Path in Ends. apply app_inj_tail in Ends as [_ <-].
    destruct Kind as [[j H]|H];discriminate.
Qed.

Lemma same_map_size : forall st w v T rs, step_set st w v = Some (map_value T rs) ->
  exists old, v = map_value T old /\ List.length old = List.length rs.
Proof.
  intros * Put. destruct st,v;try discriminate Put.
  - cbn [step_set] in Put. destruct (field_set _ _ _);discriminate.
  - cbn [step_set] in Put. destruct (Nat.eqb _ _);discriminate.
  - cbn [step_set] in Put. destruct (list_set _ _ _);discriminate.
  - destruct o;discriminate.
  - destruct good;discriminate.
  - destruct good;discriminate.
  - destruct o;discriminate.
  - destruct (NativeKernelSelectorReplacement.row_replacement _ _ _ _ _ _ _ Put)
      as (tag & first & key & second & val & updated & _ & Same & Placed).
    unfold map_value in Same. injection Same as <- <- <- <-. eexists. split;[reflexivity|].
    symmetry. exact (NativeCxxHeapLogic.list_set_length _ _ _ _ _ Placed).
Qed.

Lemma direct_width_update : forall st T n v old w after,
  step_get st v = Some old -> step_set st w v = Some after ->
  terms_width 0 T n after ->
  (st = PField F_terms -> forall rs, w = map_value T rs -> List.length rs = n ->
    exists prev, old = map_value T prev /\ List.length prev = n) ->
  terms_width 0 T n v.
Proof.
  intros * Read Put (rs & tail & Here & Size) Same.
  injection Here as ->. destruct st,v;try discriminate Read;try discriminate Put.
  - destruct fields as [|[key first] rest];[discriminate|].
    cbn [step_get step_set field_set field_get] in Read,Put.
    destruct (Pos.eqb f key) eqn:Eq.
    + apply Pos.eqb_eq in Eq. subst f. injection Read as <-.
      injection Put as -> -> -> ->.
      destruct (Same eq_refl rs eq_refl Size) as (prev & -> & Count).
      exists prev,tail. now split.
    + destruct (field_set _ _ _) as [fields|];[|discriminate].
      injection Put as -> -> -> ->. exists rs,rest. now split.
  - cbn [step_set] in Put. destruct (Nat.eqb _ _);discriminate.
  - cbn [step_set] in Put. destruct (list_set _ _ _);discriminate.
  - destruct o;discriminate.
  - destruct good;discriminate.
  - destruct good;discriminate.
  - destruct o;discriminate.
  - destruct (NativeKernelSelectorReplacement.row_replacement _ _ _ _ _ _ _ Put)
      as (? & ? & ? & ? & ? & ? & _ & Bad & _). discriminate.
Qed.

Definition placed_width depth T n tail w :=
  (exists j k, tail = List.repeat PSome j /\ j + k = depth /\ terms_width k T n w) \/
  (tail = List.repeat PSome depth ++ [PField F_terms] /\
    exists rs, w = map_value T rs /\ List.length rs = n).

Lemma width_source : forall depth T n tail w v u,
  path_set tail w v = Some u -> terms_width depth T n u ->
  terms_width depth T n v \/ placed_width depth T n tail w.
Proof.
  induction depth as [|depth IH];intros T n [|st tail] w v u Put Width.
  1,3: injection Put as <-;right;left;eexists 0,_;split;[reflexivity|split;[reflexivity|exact Width]].
  - destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
      as (old & new & Read & Sub & Outer).
    destruct tail as [|part tail].
    + destruct (NativeCxxOperands.step_same st (PField F_terms)) eqn:Match.
      * apply NativeCxxOperands.step_same_iff in Match. subst st. injection Sub as <-.
        destruct Width as (rs & fs & Here & Size). injection Here as ->.
        pose proof (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Outer) as Get.
        cbn [step_get field_get] in Get. rewrite Pos.eqb_refl in Get.
        right. right. split;[reflexivity|]. exists rs. split;[now injection Get|exact Size].
      * left. refine (direct_width_update st T n v old new u Read Outer Width _).
        intro Eq. rewrite (proj2 (NativeCxxOperands.step_same_iff _ _) Eq) in Match. discriminate.
    + left. refine (direct_width_update st T n v old new u Read Outer Width _).
      intros -> rs -> Size. destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Sub)
        as (cell & value0 & _ & _ & At).
      destruct (same_map_size _ _ _ _ _ At) as (prev & -> & Count).
      exists prev. split;[reflexivity|lia].
  - destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
      as (old & new & Read & Sub & Outer).
    destruct Width as (rs & fs & Here & Size). cbn [List.repeat path_get] in Here.
    destruct (NativeCxxOperands.step_same PSome st) eqn:Match.
    + apply NativeCxxOperands.step_same_iff in Match. subst st.
      rewrite (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Outer) in Here.
      destruct (IH T n tail w old new Sub (ex_intro _ rs (ex_intro _ fs (conj Here Size))))
        as [(prior & rest & Start & Count)|[(j & k & -> & Sum & Loaded)|[-> Found]]].
      * left. exists prior,rest. split;[cbn [List.repeat path_get];now rewrite Read|exact Count].
      * right. left. exists (S j),k. split;[reflexivity|split;[lia|exact Loaded]].
      * right. right. split;[reflexivity|exact Found].
    + assert (Distinct : PSome <> st).
      { intros Eq. rewrite (proj2 (NativeCxxOperands.step_same_iff _ _) Eq) in Match. discriminate. }
      rewrite (NativeKernelSelectorReplacement.selector_sibling _ _ _ _ Outer _ Distinct) in Here.
      left. exists rs,fs. exact (conj Here Size).
Qed.

Lemma width_after_update : forall depth T n tail w v u,
  0 < n -> path_set tail w v = Some u ->
  (forall j k, tail = List.repeat PSome j -> outside_at k w = true) ->
  (forall j, tail = List.repeat PSome j ++ [PField F_terms] -> forall T rs, w = map_value T rs -> rs = []) ->
  terms_width depth T n u -> terms_width depth T n v.
Proof.
  intros * Nonempty Put Whole Reset Width.
  destruct (width_source _ _ _ _ _ _ _ Put Width) as [Prior|[(j & k & Path & _ & Placed)|[Path [rs [Val Size]]]]].
  - exact Prior.
  - pose proof (proj1 (width_shape _ _ _ _ Placed)) as Bad. rewrite (Whole j k Path) in Bad. discriminate.
  - pose proof (Reset _ Path _ _ Val) as ->. cbn in Size. lia.
Qed.

Lemma rewritten_payload : forall depth tail v w u,
  path_set tail w v = Some u -> outside_at depth u = false ->
  (exists n k, tail = List.repeat PSome n /\ n + k = depth /\ outside_at k w = false) \/
  (exists field suffix, tail = List.repeat PSome depth ++ PField field :: suffix).
Proof.
  induction depth as [|depth IH];intros [|st tail] v w u Write Loaded.
  1,3: injection Write as ->;left;eexists 0,_;split;[reflexivity|split;[reflexivity|exact Loaded]].
  all: destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Write)
      as (old & new & Read & Sub & Outer);
    pose proof (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Outer) as Get.
  - right. destruct u;try discriminate Loaded. destruct st;try discriminate Get. eexists _,tail;reflexivity.
  - cbn [outside_at] in Loaded. destruct (step_get PSome u) as [child|] eqn:Step;[|discriminate].
    assert (Only : st = PSome).
    { destruct st,u;try discriminate Get;try discriminate Step;try reflexivity.
      destruct good;discriminate. }
    subst st. rewrite Get in Step. injection Step as <-.
    destruct (IH _ _ _ _ Sub Loaded) as [(n & k & -> & Eq & Bad)|(f & rest & ->)].
    + left. exists (S n),k. split;[reflexivity|now split;[lia|]].
    + right. exists f,rest. reflexivity.
Qed.

Definition stamp_source i d :=
  (exists G, led i G d) /\
  forall sigma K s p w k, d = (sigma,Running (Write true p w k) K s) ->
  forall depth v after, path_set (NativeCxxValue.path p) w v = Some after ->
  outside_at depth after = false ->
  (exists n k layout old item, NativeCxxValue.path p = List.repeat PSome n /\
    n + k = depth /\ outside_at k w = false /\
    fetch (memory s) p = Some old /\ adapt layout old item = Some w) \/
  (exists field suffix, NativeCxxValue.path p = List.repeat PSome depth ++ PField field :: suffix).

Lemma stamped_at : forall i G d, owed i -> led i G d -> stamp_source i d.
Proof.
  intros * Ow Run. split;[now exists G|]. intros * Eq. subst d. intros * Put Loaded.
  destruct (rewritten_payload _ _ _ _ _ Put Loaded) as [(n & width & Path & Sum & Bad)|Under];[left|now right].
  destruct (NativeUnrBufferStoreSites.reviewed_store _ _ _ _ _ _ _
    (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
    as [[_ Container]|[[Flag _]|[(old & Here & Op)|[(pre & last & Ends & Kind) _]]]].
  - destruct width,w;try contradiction;discriminate.
  - discriminate.
  - inversion Op;subst.
    + eexists n,width,_,old,_. split;[exact Path|]. split;[reflexivity|]. split;[exact Bad|].
      split;[exact Here|eassumption].
    + destruct width;discriminate.
  - assert (InLast : In last (List.repeat PSome n)).
    { rewrite <- Path,Ends. apply in_or_app. right. now left. }
    apply repeat_spec in InLast. subst last. destruct Kind as [[j Eq]|Eq];discriminate.
Qed.

Definition retained_payload before after :=
  (forall depth, outside_at depth after = false -> outside_at depth before = false) /\
  forall depth T size, 0 < size -> terms_width depth T size after -> terms_width depth T size before.

Lemma payload_history_with : forall i G pi d es z,
  owed i -> led i G d ->
  course drawing reply event count (stepping i) pi d es z ->
  forall s t a g u,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ In (EndCell a) es ->
    lookup a (memory t) = Some (Cell g u) ->
    exists h v, lookup a (memory s) = Some (Cell h v) /\ h <= g /\
      (h = g -> retained_payload v u) /\
      (h < g -> generation_write i (stamp_source i) retained_payload pi d es z a g u).
Proof.
  intros * Ow Led Run. intros * Start Last Old Fresh End.
  refine (fixed_course_with (S a) i (stamp_source i) retained_payload
    _ _ _ _ pi d es z Run s t a g u (stamped_at _ _ _ Ow Led) Old Start Last (Nat.lt_succ_diag_r _) Fresh End).
  - intros v. split;intros;assumption.
  - intros w v r [First A] [Second B]. split.
    + intros depth H. exact (First _ (Second _ H)).
    + intros depth T size Positive H. exact (A _ _ _ Positive (B _ _ _ Positive H)).
  - intros * [[h Led'] _] _ One. exact (stamped_at _ _ _ Ow (LedNext _ _ _ _ _ _ Led' One)).
  - intros * [[G0 Reached] _] _ Lookup Assign SetAt.
    assert (Act : NativeUnrMachine.step (environment i) (fun _ _ => k) (fun _ _ => k) 0
      (Running (Write false p w k) K s0) =
        Some (ChangeCell false p w,Running k K (State N (next s0)))).
    { cbn [NativeUnrMachine.step NativeUnrMachine.perform rest_of]. now rewrite Assign. }
    pose proof (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Reached Act) as Whole.
    split.
    + intros depth Bad. exact (proj1 (expression_below_write _ _ _ _ _ SetAt Whole Bad)).
    + intros depth T size Positive. exact (width_after_update depth T size _ _ _ _ Positive SetAt Whole
        (no_terms_reset_to_rows _ _ _ _ _ _ _ _ Ow Reached)).
Qed.

Lemma payload_history : forall i init pi d es z,
  owed i -> reaches drawing reply event count (stepping i) pi (begun i init) d ->
  course drawing reply event count (stepping i) pi d es z ->
  forall s t a g u,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ NativeUnrTableStable.retired a (snd z) ->
    lookup a (memory t) = Some (Cell g u) ->
    exists h v, lookup a (memory s) = Some (Cell h v) /\ h <= g /\
      (h = g -> retained_payload v u) /\
      (h < g -> generation_write i (stamp_source i) retained_payload pi d es z a g u).
Proof.
  intros * Ow Past Run. intros * Start Last Old Live End.
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Past) as (xs & Front).
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Front _ (LedFirst i init)) as [G Led].
  assert (Fresh : ~ In (EndCell a) es).
  { intro Done. exact (Live (NativeUnrTableStable.retired_along _ _ _ _ _ Run _ a Ow Led (or_introl Done))). }
  exact (payload_history_with _ _ _ _ _ _ Ow Led Run _ _ _ _ _ Start Last Old Fresh End).
Qed.

Lemma expression_assignment : forall depth v, outside_at depth v = false ->
  NativeUnrBufferStack.structure v /\ ~ NativeUnrBufferStack.container_value v /\
  ~ NativeUnrBufferStack.assignment_birth v.
Proof.
  induction depth as [|depth IH];intros v Expression;destruct v;try discriminate Expression.
  - cbn [outside_at outside_expression NativeUnrTableBuilderFrame.object_test] in Expression.
    apply negb_false_iff in Expression. apply Pos.eqb_eq in Expression. subst c.
    split;[exact I|]. split;[exact (fun H => H)|discriminate].
  - destruct o as [u|];[|discriminate Expression]. split;[exact (proj1 (IH _ Expression))|].
    split;exact (fun H => H).
  - destruct good;[|discriminate Expression]. split;[exact (proj1 (IH _ Expression))|].
    split;exact (fun H => H).
Qed.

Definition fixed_assignment a d :=
  @NativeUnrBufferClosures.in_frames
    (NativeUnrBufferReview.Reading NativeUnrTableCacheTag.ignore_read)
    (NativeUnrTableCacheTag.excludes_slot a) (snd (d : drawing)).

Lemma assigned_prefix : forall p j, NativeCxxValue.path p = List.repeat PSome j ->
  ~ NativeUnrBufferStack.subscript_place p /\
  (NativeUnrBufferStack.writable_assignment p -> NativeCxxValue.path p = []).
Proof.
  intros * Path. split.
  - intros (pre & st & Ends & Kind). assert (Member : In st (List.repeat PSome j)).
    { rewrite <- Path,Ends. apply in_or_app. right. now left. }
    apply repeat_spec in Member. subst st. destruct Kind as [[u Eq]|Eq];discriminate.
  - intros [Whole|(pre & f & Ends & _)];[exact Whole|].
    assert (InField : In (PField f) (List.repeat PSome j)).
    { rewrite <- Path,Ends. apply in_or_app. right. now left. }
    apply repeat_spec in InField. discriminate.
Qed.

Lemma fixed_update : forall a sigma K s p w k,
  fixed_assignment a (sigma,Running (Write true p w k) K s) -> root p = a ->
  forall j depth, NativeCxxValue.path p = List.repeat PSome j -> outside_at depth w = true.
Proof.
  intros * Closed Address j depth Path. destruct (outside_at depth w) eqn:Outside;[reflexivity|exfalso].
  destruct (expression_assignment _ _ Outside) as [Large [NoMap _]].
  destruct (assigned_prefix _ _ Path) as [NoIndex Full].
  destruct (NativeUnrTableCacheTag.inspected_write (NativeUnrTableCacheTag.other_sites a)
    NativeUnrTableCacheTag.ignore_read K s p w k Closed) as [[Container _]|[[_ Allowed]|Sub]];
    [contradiction| |contradiction].
  destruct (Allowed Large) as [Field Own]. exact (Own (Full Field) Address).
Qed.

Definition placed_source i d depth T n sigma K s p w k :=
  let start := (sigma,Running (Write true p w k) K s) in
  (NativeCxxValue.path p = [] /\ terms_width depth T n w /\
    forall val, NativeUnrBufferDefinitions.checking i ->
      NativeUnrTableCacheTag.declared_value i (root p) val d ->
      forall h, outside_at h val = true) \/
  (NativeCxxValue.path p = List.repeat PSome depth ++ [PField F_terms] /\
    (exists rs, w = map_value T rs /\ List.length rs = n) /\
    exists G, led i G start /\ @NativeUnrBufferStack.same_container
      (NativeUnrBufferReview.Reading (NativeUnrTableCacheTag.earlier_read i (G,start))) p w).

Lemma placed_at_source : forall i pi d prefix depth T n sigma K s p w k,
  let start := (sigma,Running (Write true p w k) K s) in
  owed i -> course drawing reply event count (stepping i) pi d prefix start ->
  stamp_source i start -> placed_width depth T n (NativeCxxValue.path p) w ->
  placed_source i d depth T n sigma K s p w k.
Proof.
  intros * Ow Run [[G Led] _] [(j & h & Path & Sum & Loaded)|[Path (rs & Eq & Size)]].
  - destruct (expression_assignment _ _ (proj1 (width_shape _ _ _ _ Loaded))) as [Large [NoMap _]].
    destruct (assigned_prefix _ _ Path) as [NoIndex Full].
    destruct (NativeUnrTableCacheTag.structural_write _ _ _ _ _ _ _ _ Ow Led) as [[Container _]|[[_ Site]|Sub]];
      [contradiction| |contradiction].
    pose proof (Full (proj1 (Site Large))) as Whole.
    destruct j;[|rewrite Whole in Path;discriminate]. cbn in Sum. subst h.
    left. split;[exact Whole|]. split;[exact Loaded|].
    intros val Check Declared depth'. destruct (outside_at depth' val) eqn:Outside;[reflexivity|].
    exfalso. pose proof (proj2 (proj2 (expression_assignment _ _ Outside))) as Absent.
    pose proof (NativeUnrTableCacheTag.excludes_declared _ _ _ _ Check Ow Declared Absent _ _ _ Run) as Closed.
    pose proof (proj1 (width_shape _ _ _ _ Loaded)) as Present.
    rewrite (fixed_update _ _ _ _ _ _ _ Closed eq_refl 0 depth Whole) in Present. discriminate.
  - right. split;[exact Path|]. split;[exists rs;now split|]. exists G. split;[exact Led|].
    refine (proj2 (NativeUnrTableCacheTag.protected_container _ _ _ _ _ _ _ _ _ _ Ow Led Path eq_refl _)).
    left. subst w. exact I.
Qed.

Lemma fixed_expression : forall i G pi d a depth s,
  NativeUnrBufferDefinitions.checking i -> owed i -> led i G d ->
  store_of (snd d) = Some s -> a < count d -> fixed_assignment a d ->
  forall g events last t v,
  course drawing reply event count (stepping i) pi d events last ->
  store_of (snd last) = Some t -> ~ In (EndCell a) events ->
  lookup a (memory t) = Some (Cell g v) -> outside_at depth v = false ->
  exists h old, lookup a (memory s) = Some (Cell h old) /\
    outside_at depth old = false /\ Forall (leaves_at depth a) events.
Proof.
  intros * Check Ow Led Here Old Closed g.
  induction g as [|g IH];intros events last t v Walk Store Live Read Bad;
    destruct (expression_course depth _ _ _ _ _ Walk G s t a _ v Ow Led Here Store Old Live Read)
      as (h & old & Prior & Bound & Same).
  { exists h,old. split;[exact Prior|apply Same;[lia|exact Bad]]. }
  destruct (Nat.eq_dec h (S g)) as [Equal|Changed].
  { exists h,old. split;[exact Prior|exact (Same Equal Bad)]. }
  destruct (payload_history_with _ _ _ _ _ _ Ow Led Walk _ _ _ _ _ Here Store Old Live Read)
    as (h' & from & Found & _ & _ & Grew).
  rewrite Prior in Found. injection Found as <- <-.
  destruct (Grew ltac:(lia)) as (prefix & sigma & K & c & p & w & k & y & j & before & N & after & tail &
    Cut & Before & One & Next & [[H Reached] _] & Place & Gen & CellAt & Assign & Put & _).
  injection Gen as <-.
  assert (Wrote : lookup a N = Some (Cell (S g) after)).
  { unfold assign in Assign. rewrite Place,CellAt in Assign.
    destruct (current _ _);[|discriminate]. cbn [contents generation] in Assign.
    rewrite Put in Assign. injection Assign as <-. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ CellAt). }
  rewrite Cut in Live.
  assert (Earlier : ~ In (EndCell a) prefix) by (intro H0;apply Live;apply in_or_app;now left).
  assert (Fresh : ~ In (EndCell a) tail) by (intro H0;apply Live;apply in_or_app;right;now right).
  assert (Low : a < next c).
  { exact (Nat.lt_le_trans _ _ _ Old (proj1 (proj2 (NativeUnrTablePickedHost.course_interval _ _ _ _ _ Before
      ltac:(intros [Lost|Lost];discriminate))))). }
  destruct (expression_course depth _ _ _ _ _ Next (ghosted H (Running (Write true p w k) K c))
    (State N (next c)) t a _ v Ow (LedNext _ _ _ _ _ _ Reached One) eq_refl Store Low Fresh Read)
    as (stamp & b & Found' & _ & Keep).
  change (lookup a N = Some (Cell stamp b)) in Found'. rewrite Wrote in Found'. injection Found' as <- <-.
  destruct (Keep eq_refl Bad) as [Written Rest].
  pose proof (NativeUnrTableCacheTag.continue_exclusion _ _ _ _ _ _ Check Ow Before _ Led Old Closed) as Allowed.
  pose proof (proj1 (expression_below_write _ _ _ _ _ Put
    (fixed_update _ _ _ _ _ _ _ Allowed Place) Written)) as EarlierValue.
  destruct (IH _ _ _ _ Before eq_refl Earlier CellAt EarlierValue) as (h0 & val & Start & Head & Front).
  exists h0,val. split;[exact Start|]. split;[exact Head|].
  rewrite Cut. apply Forall_app. split;[exact Front|]. constructor;[exact I|exact Rest].
Qed.

Lemma fixed_guard : forall i init a depth target, NativeUnrBufferDefinitions.checking i -> owed i ->
  expression_guard i init a depth target (fun d _ => fixed_assignment a d).
Proof.
  intros * Check Ow. unfold expression_guard. intros pi d route events last G s post g val k v.
  intros _ Lead Walk Low Alive Before After Found Read _ _ Safe.
  split;[exact (NativeUnrTableCacheTag.continue_exclusion _ _ _ _ _ _ Check Ow Walk _ Lead Low Safe)|].
  intros _ Here. assert (Live : ~ In (EndCell a) events).
  { intro Done. exact (Alive (NativeUnrTableStable.retired_along _ _ _ _ _ Walk _ a Ow Lead (or_introl Done))). }
  destruct (fixed_expression _ _ _ _ _ _ _ Check Ow Lead Before Low Safe _ _ _ _ _ Walk After Live Read Here)
    as (h & old & Start & Earlier & Idle).
  rewrite Found in Start. injection Start as <- <-. exact (conj Earlier Idle).
Qed.

Definition width_write i pi d es z a g depth T n :=
  exists prefix sigma K s p w k u h old N after tail,
    let start := (sigma,Running (Write true p w k) K s) in
    let finish := (u,Running k K (State N (next s))) in
    es = prefix ++ ChangeCell true p w :: tail /\
    course drawing reply event count (stepping i) pi d prefix start /\
    stepping i (pi (count start)) start = Some (ChangeCell true p w,finish) /\
    course drawing reply event count (stepping i) pi finish tail z /\
    stamp_source i start /\ root p = a /\ h < g /\
    lookup a (memory s) = Some (Cell h old) /\
    assign true (memory s) p w = Some N /\
    path_set (NativeCxxValue.path p) w old = Some after /\
    terms_width depth T n after /\ placed_source i d depth T n sigma K s p w k.

Lemma width_at_source : forall i init pi d es z,
  owed i -> reaches drawing reply event count (stepping i) pi (begun i init) d ->
  course drawing reply event count (stepping i) pi d es z ->
  forall s t a g u depth T n,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ NativeUnrTableStable.retired a (snd z) ->
    lookup a (memory t) = Some (Cell g u) -> 0 < n ->
    terms_width depth T n u ->
    (exists h v, h <= g /\ lookup a (memory s) = Some (Cell h v) /\ terms_width depth T n v) \/
    (0 < g /\ width_write i pi d es z a g depth T n).
Proof.
  intros * Ow Past Run s t a g u depth T n. revert es z Run t u.
  induction g as [|g IH];intros es z Run t body Start Last Old Live End Positive Width;
    destruct (payload_history _ _ _ _ _ _ Ow Past Run _ _ _ _ _ Start Last Old Live End)
      as (h & v & Read & Le & Same & Later).
  { assert (h = 0) by lia. subst h. left. exists 0,v.
    exact (conj Le (conj Read (proj2 (Same eq_refl) _ _ _ Positive Width))). }
  destruct (Nat.eq_dec h (S g)) as [Eq|New].
  { left. exists h,v. exact (conj Le (conj Read (proj2 (Same Eq) _ _ _ Positive Width))). }
  destruct (Later ltac:(lia)) as (prefix & sigma & K & c & p & w & k & y & j & old & N & after & tail &
    Cut & Before & One & Next & Issued & Place & Gen & Found & Assign & Put & Retained).
  injection Gen as <-.
  pose proof (proj2 Retained _ _ _ Positive Width) as After.
  destruct (width_source _ _ _ _ _ _ _ Put After) as [Prior|Placed].
  2: { pose proof (placed_at_source _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Before Issued Placed) as Source.
       right. split;[lia|]. exists prefix,sigma,K,c,p,w,k,y,g,old,N,after,tail.
       exact (conj Cut (conj Before (conj One (conj Next (conj Issued (conj Place
         (conj (Nat.lt_succ_diag_r _) (conj Found (conj Assign (conj Put (conj After Source))))))))))). }
  assert (Kept : ~ NativeUnrTableStable.retired a (Running (Write true p w k) K c)).
  { intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found))). }
  destruct (IH _ _ Before c old Start eq_refl Old Kept Found Positive Prior)
    as [(j & x & Low & Seen & Typed)|(_ & pre & picks & J & e & q & val & f & rho & j & prev & M & v0 & post &
      Part & Lead & Step & Rest & Actual & Address & Early & Saved)].
  - left. exists j,x. split;[lia|now split].
  - right. split;[lia|]. exists pre,picks,J,e,q,val,f,rho,j,prev,M,v0,(post ++ ChangeCell true p w :: tail).
    split;[now rewrite Cut,Part,<- app_assoc|]. split;[exact Lead|]. split;[exact Step|].
    split;[eapply course_app;[exact Rest|econstructor;eassumption]|].
    split;[exact Actual|]. split;[exact Address|]. split;[lia|exact Saved].
Qed.

Lemma earlier_width : forall i init pi d es z,
  owed i -> reaches drawing reply event count (stepping i) pi (begun i init) d -> course drawing reply event count (stepping i) pi d es z ->
  forall s t a u depth T n,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ NativeUnrTableStable.retired a (snd z) ->
    lookup a (memory t) = Some (Cell 0 u) -> 0 < n ->
    terms_width depth T n u ->
    exists v, lookup a (memory s) = Some (Cell 0 v) /\ terms_width depth T n v.
Proof.
  intros * Ow Past Run. intros * Start Last Old Live End Positive Width.
  destruct (width_at_source _ _ _ _ _ _ Ow Past Run _ _ _ _ _ _ _ _ Start Last Old Live End Positive Width)
    as [(h & v & Le & Read & Have)|[Bad _]];[|lia].
  assert (h = 0) by lia. subst h. exists v. now split.
Qed.

Lemma width_in_course : forall i init pi d es z,
  owed i -> reaches drawing reply event count (stepping i) pi (begun i init) d -> course drawing reply event count (stepping i) pi d es z ->
  forall s t a v u depth T n,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ NativeUnrTableStable.retired a (snd z) -> lookup a (memory s) = Some (Cell 0 v) ->
    lookup a (memory t) = Some (Cell 0 u) -> 0 < n ->
    terms_width depth T n u -> terms_width depth T n v.
Proof.
  intros * Ow Past Run. intros * Start Last Old Live Before End Positive Width.
  destruct (earlier_width i init pi d es z Ow Past Run s t a u depth T n Start Last Old Live End Positive Width)
    as (w & Found & At).
  rewrite Before in Found. injection Found as <-. exact At.
Qed.

Definition opening_rows a val s :=
  forall l body depth rs x,
    lookup a (memory s) = Some (Cell 0 body) -> root l = a ->
    NativeCxxValue.path l = List.repeat PSome depth ->
    fetch (memory s) l = Some (enc_expression rs x) -> rs <> [] ->
    terms_width depth T_terms (List.length rs) val /\
    exists p, expression (at_cell a) val = Some (p,false).

Definition selected_generation i init es z a g body s val :=
  exists prefix r v t w post pi d events last first,
    es = prefix ++ BeginCell val :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (BeginCell val,(t,w)) /\
    runs (t,w) post z /\ opens_slot a r v (BeginCell val) t /\
    reaches drawing reply event count (stepping i) pi (begun i init) d /\
    P.observes i w d /\ store_of (snd d) = Some first /\
    lookup a (memory first) = Some (Cell 0 val) /\
    course drawing reply event count (stepping i) pi d events last /\
    P.observes i (snd z) last /\ store_of (snd last) = Some s /\
    P.clock v = a /\ a < count d /\ ~ NativeUnrTableStable.retired a (snd last) /\
    NativeUnrTableCacheTag.declared_value i a val d /\
    ((g = 0 /\ retained_payload val body) \/
     (0 < g /\ generation_write i (stamp_source i) retained_payload pi d events last a g body)).

Lemma selected_since_opening : forall i init es z a s g body,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  lookup a (memory s) = Some (Cell g body) ->
  (forall last, P.observes i (snd (z : point)) last -> store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last)) ->
  forall prefix r v val t w post, es = prefix ++ BeginCell val :: post ->
    runs (initial i init) prefix (r,v) -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
    runs (t,w) post z -> opens_slot a r v (BeginCell val) t ->
    selected_generation i init es z a g body s val.
Proof.
  intros * Ready Ow Fit Earlier End Final. intros * Cut Beg Step Tail Open.
  destruct (opening_route_with _ _ es Ready Ow Fit Earlier _ _ _ _ _ _ _ _ Cut Beg Step Open)
    as (Len & Lt & Through & rho & d & first & Next & After & Clock & Old & Here & Slot & Declared).
  destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ Tail
    _ _ _ Through Len Next After) as (theta & events & last & Prior & Course & Seen).
  destruct (Final _ Seen) as [Store Live].
  destruct (payload_history _ _ _ _ _ _ Ow Prior Course _ _ _ _ _ Here Store Old Live End)
    as (h & old & Get & _ & Stayed & Changed).
  rewrite Slot in Get. injection Get as <- <-.
  exists prefix,r,v,t,w,post,theta,d,events,last,first.
  refine (conj Cut (conj Beg (conj Step (conj Tail (conj Open (conj Prior
    (conj After (conj Here (conj Slot (conj Course (conj Seen (conj Store _)))))))))))).
  split;[exact Clock|]. split;[exact Old|]. split;[exact Live|]. split;[exact Declared|].
  destruct g;[left;split;[reflexivity|now apply Stayed]|right;split;[lia|apply Changed;lia]].
Qed.

From CppL Require NativeCxxUnitRules NativeKernelSelectorReplacement NativeUnrBufferDirect
  NativeUnrBufferDamage NativeUnrBufferRepairShape NativeUnrBufferStoreSites.

Section ExpectedSlots.
Import NativeKernelSelectorReplacement NativeUnrBufferDefinitions NativeUnrBufferStoreSites
  NativeUnrBufferDamage NativeUnrBufferDirect NativeUnrBufferRepairShape.

Definition expected_type test v :=
  match v with VExp t e _ _ => test t e | _ => true end.

Lemma changed_expected : forall test old b w,
  NativeUnrBufferStack.changed old b w ->
  expected_type test old = true -> expected_type test w = true.
Proof.
  intros * Change. destruct Change;try reflexivity.
  - intros Before. destruct w;try reflexivity.
    unfold adapt in H. revert H. generalize conversion_depth. intros n H. destruct old.
    all: try match type of H with coerce _ _ _ _ = _ =>
      destruct n;[discriminate H|];
      pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ H 0) as Fixed;
      clear H;rename Fixed into H end.
    all: repeat match type of H with context[if ?b then _ else _] => destruct b end.
    all: try discriminate H;try solve [destruct good;injection H as <- <-;exact Before].
    all: destruct v;try discriminate H.
    all: repeat match type of H with context[if ?b then _ else _] => destruct b;try discriminate H end.
  - intros Before. destruct old;try reflexivity;try exact Before.
    cbn [moved_from]. destruct (Pos.eqb _ _);reflexivity.
Qed.

Lemma nested_expected : forall test st tail v w u,
  path_set (st :: tail) w v = Some u -> expected_type test v = expected_type test u.
Proof.
  intros * Put. apply NativeKernelPathReplacement.path_write_parts in Put as (old & y & Read & Sub & Write).
  destruct st,v;try discriminate Read;try discriminate Write.
  1: { cbn [step_set] in Write. destruct (field_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (Nat.eqb _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (list_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1-4: first [destruct o | destruct good];try discriminate Read;injection Write as <-;reflexivity.
  apply row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _). reflexivity.
Qed.

Lemma expected_store : forall i G sigma K s b p w k M test,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some M ->
  qualifies (expected_type test) (fetch (memory s) (at_cell (root p))) = true ->
  qualifies (expected_type test) (fetch M (at_cell (root p))) = true.
Proof.
  intros * Ow Run Put Before. unfold assign in Put.
  destruct (lookup (root p) (memory s)) as [old|] eqn:Read;[|discriminate].
  destruct (current _ _) eqn:Cur;[|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:SetAt;[|discriminate]. injection Put as <-.
  unfold fetch in Before |- *. cbn [root at_cell] in Before |- *.
  rewrite Read in Before. rewrite (lookup_update_same _ _ _ _ Read).
  change (expected_type test u = true).
  change (expected_type test (contents old) = true) in Before.
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Route.
  2: { now rewrite <- (nested_expected test _ _ _ _ _ SetAt). }
  injection SetAt as <-.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Route)
    as [[_ Container]|(v & Get & Op)].
  - destruct w;try reflexivity;contradiction.
  - unfold fetch in Get. rewrite Read,Cur,Route in Get. injection Get as <-.
    exact (changed_expected _ _ _ _ Op Before).
Qed.

Lemma expected_suffix : forall i a start z test, checking i -> owed i ->
  prefix_at i start -> a < O.bound (world_at start) -> NativeUnrBufferOrigins.follows i start z ->
  holds_at (at_cell a) (expected_type test) start = true ->
  holds_at (at_cell a) (expected_type test) z = true.
Proof.
  intros * Check Ow Run Bound Walk Good.
  destruct (holds_at (at_cell a) (expected_type test) z) eqn:Final;[reflexivity|].
  destruct (NativeUnrBufferDamage.first_loss _ (NativeUnrBufferOrigins.advances i) (holds_at (at_cell a) (expected_type test)) _ _ Walk Good Final)
    as (u & v & Prefix & Before & Edge & After & Rest).
  pose proof (followed_before _ _ _ _ _ Prefix) as To.
  destruct (suffix_later _ _ _ Check Ow To Run) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (at_cell a) (expected_type test) _ _ Check Ow Now Below Edge Before After)
    as (G & sigma & b & p & w & h & J & s & M & -> & -> & Root & Put).
  change (root p = a) in Root. subst a. rewrite <- After.
  exact (expected_store _ _ _ _ _ _ _ _ _ _ test Ow Now Put Before).
Qed.

Lemma expected_since : forall i a val start pi events last s g body test,
  checking i -> owed i -> NativeUnrTableCacheTag.declared_value i a val start ->
  course drawing reply event count (stepping i) pi start events last ->
  store_of (snd last) = Some s -> lookup a (memory s) = Some (Cell g body) ->
  expected_type test val = true -> expected_type test body = true.
Proof.
  intros * Check Ow (G & sigma & k & K & init & BeginAt & -> & ->) Walk End Read Typed.
  set (d := (sigma,Running (k (at_cell (next init))) (Automatic (next init)::K) (born val init))) in *.
  set (u := (ghosted G (Running (Begin val k) K init),d)).
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell val) d BeginAt eq_refl). }
  destruct (NativeUnrTableCacheTag.course_follows _ _ _ _ _ Walk (fst u)) as (H & Chain).
  assert (Good : holds_at (at_cell (next init)) (expected_type test) u = true).
  { change (qualifies (expected_type test) (fetch (memory (born val init)) (at_cell (next init))) = true).
    unfold fetch. cbn [born memory at_cell root lookup]. rewrite Nat.eqb_refl. exact Typed. }
  pose proof (expected_suffix i (next init) u (H,last) test Check Ow Start (Nat.lt_succ_diag_r _) Chain Good) as Kept.
  unfold holds_at in Kept. cbn [snd] in Kept. rewrite End in Kept.
  unfold fetch in Kept. cbn [at_cell root] in Kept. rewrite Read in Kept. exact Kept.
Qed.

Lemma expected_origin : forall i a val start pi events last s g t e good payload,
  checking i -> owed i -> NativeUnrTableCacheTag.declared_value i a val start ->
  course drawing reply event count (stepping i) pi start events last ->
  store_of (snd last) = Some s -> lookup a (memory s) = Some (Cell g (VExp t e good payload)) ->
  exists before old, val = VExp t e before old.
Proof.
  intros * Check Ow Declared Walk End Read.
  set (test := fun x y => negb (NativeCxxOperands.type_same x t && NativeCxxOperands.type_same y e)).
  destruct (expected_type test val) eqn:Tag.
  { pose proof (expected_since _ _ _ _ _ _ _ _ _ _ _ Check Ow Declared Walk End Read Tag) as Bad.
    change (negb (NativeCxxOperands.type_same t t && NativeCxxOperands.type_same e e) = true) in Bad.
    rewrite (proj2 (NativeCxxOperands.type_same_iff _ _) (eq_refl t)),
      (proj2 (NativeCxxOperands.type_same_iff _ _) (eq_refl e)) in Bad. discriminate. }
  destruct val;try discriminate Tag. cbn [expected_type test] in Tag.
  apply negb_false_iff in Tag. apply andb_prop in Tag as [One Two].
  apply NativeCxxOperands.type_same_iff in One,Two. subst. now eexists _,_.
Qed.
End ExpectedSlots.

Definition resident_header i init es (z : point) a depth val :=
  exists prefix r v t w post,
    es = prefix ++ BeginCell val :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (BeginCell val,(t,w)) /\
    runs (t,w) post z /\ opens_slot a r v (BeginCell val) t /\
    outside_at depth val = false /\
    installation depth a val (fst r) (fst t) /\
    addresses (fst (fst z)) (terms_at depth a) = addresses (fst t) (terms_at depth a) /\
    nested_retained depth a (fst t) (fst (fst z)) /\
    (depth = 0 -> tracked_rows i init (List.length (prefix ++ [BeginCell val])) (List.length es)
      a (fst t) (fst (fst z))).

Definition selected_residence i init es (z : point) a g depth val :=
  (0 < g /\ NativeUnrBufferStack.assignment_birth val /\
    forall j, outside_at j val = true) \/
  resident_header i init es z a depth val.

Definition selected_body i init es z a g depth body val :=
  match body with
  | VExp t e _ _ =>
      (exists old, val = VExp t e true old) /\ resident_header i init es z a depth val
  | _ => selected_residence i init es z a g depth val
  end.

Lemma selected_body_at : forall i init es z a g body s val depth,
  NativeUnrBufferDefinitions.checking i -> owed i -> lookup a (memory s) = Some (Cell g body) ->
  selected_generation i init es z a g body s val ->
  selected_residence i init es z a g depth val ->
  selected_body i init es z a g depth body val.
Proof.
  intros * Check Ow Read
    (prefix & r & v & t0 & w & post & pi & d & events & last & first & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & Course & _ & Store & _ & _ & _ & Declared & _) Residence.
  destruct body;try exact Residence.
  destruct (expected_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Declared Course Store Read)
    as (before & value & ->).
  destruct Residence as [[_ [Impossible _]]|Header];[contradiction|].
  split;[|exact Header].
  destruct Header as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _).
  destruct depth;[discriminate Bad|]. destruct before;[now eexists|discriminate Bad].
Qed.

Lemma selection_lifetime : forall i init es z a g body s val depth,
  ready i -> NativeUnrBufferDefinitions.checking i -> owed i -> fit (environment i) ->
  earlier i init (List.length es) -> receivers_before i init (List.length es) ->
  lookup a (memory s) = Some (Cell g body) -> outside_at depth body = false ->
  (forall last, P.observes i (snd (z : point)) last -> store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last)) ->
  selected_generation i init es z a g body s val ->
  selected_residence i init es z a g depth val.
Proof.
  intros * Ready Check Ow Fit Earlier Prior End Selected Final
    (prefix & r & v & t & w & post & pi & d & events & last & first & Cut & Begin & Step & Tail & Open &
      Reached & Start & Entry & Birth & Course & Seen & Store & Clock & Old & Live & Declared & History).
  assert (Decide : NativeUnrBufferStack.assignment_birth val \/ ~ NativeUnrBufferStack.assignment_birth val).
  { destruct val;try (left;exact I);try (right;exact (fun H => H)).
    - unfold NativeUnrBufferStack.assignment_birth. destruct (NativeUnrBufferStack.tracked_class c);
        [left;reflexivity|right;discriminate].
    - destruct o;[right;exact (fun H => H)|].
      unfold NativeUnrBufferStack.assignment_birth. destruct (NativeUnrBufferStack.assignable_optional t0);
        [left;reflexivity|right;discriminate]. }
  destruct Decide as [Writable|Absent].
  - left. assert (Apart : forall j, outside_at j val = true).
    { intro j. destruct (outside_at j val) eqn:Outside;[reflexivity|].
      exact (False_rect _ (proj2 (proj2 (expression_assignment _ _ Outside)) Writable)). }
    split;[|now split].
    destruct History as [[_ Kept]|[Positive _]];[|exact Positive].
    pose proof (proj1 Kept _ Selected) as Bad. rewrite Apart in Bad. discriminate.
  - right. exists prefix,r,v,t,w,post.
    refine (conj Cut (conj Begin (conj Step (conj Tail (conj Open _))))).
    assert (Allowed : fixed_assignment a d).
    { exact (NativeUnrTableCacheTag.excludes_declared _ _ _ _ Check Ow Declared Absent pi [] d
        ltac:(constructor)). }
    assert (Len : List.length (prefix ++ [BeginCell val]) + List.length post <= List.length es)
      by (rewrite Cut,!length_app;cbn [List.length];lia).
    assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
    pose proof (one_more _ _ _ _ _ Begin Step) as Through.
    destruct (retained_header _ _ _ Ready Ow Fit Earlier Prior _ _ _ Tail _ _ _ _ _ _ depth g _
      (fixed_guard _ _ _ _ _ Check Ow) Allowed Through Len Reached Start Old Entry Birth)
      as (Bad & Address & Retention).
    + intros end' Observation. destruct (Final _ Observation) as [At Kept].
      split;[exact Kept|]. exists s,body. exact (conj At (conj End Selected)).
    + split;[exact Bad|]. split;[|now split].
      exact (birth_installation _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ Lt Begin Open Clock Bad).
Qed.

Lemma opening_width : forall i init es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  (forall last body, P.observes i (snd (z : point)) last -> lookup a (memory s) = Some (Cell 0 body) ->
    store_of (snd last) = Some s /\ ~ NativeUnrTableStable.retired a (snd last)) ->
  forall prefix r v val t w post, es = prefix ++ BeginCell val :: post ->
    runs (initial i init) prefix (r,v) -> stepP (r,v) = Some (BeginCell val,(t,w)) ->
    runs (t,w) post z -> opens_slot a r v (BeginCell val) t -> opening_rows a val s.
Proof.
  intros * Ready Ow Fit Earlier End. intros * Cut Beg Step Tail Open l body depth rs x Lookup Root Path Selected Many.
  destruct (selected_since_opening i init es z a s 0 body Ready Ow Fit Earlier Lookup
    (fun last Seen => End last body Seen Lookup)
    prefix r v val t w post Cut Beg Step Tail Open) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & [[_ History]|[Bad _]]);[|lia].
  assert (Count : 0 < List.length rs) by (destruct rs;[contradiction|cbn;lia]).
  assert (Width : terms_width depth T_terms (List.length rs) body).
  { unfold fetch in Selected. rewrite Root,Lookup in Selected. destruct (current _ _);[|discriminate].
    cbn [contents] in Selected. rewrite Path in Selected.
    exists (enc_terms rs),[(F_constant,V_wide x)]. split;[exact Selected|apply length_map]. }
  pose proof (proj2 History _ _ _ Count Width) as Began.
  exact (conj Began ((proj2 (width_shape _ _ _ _ Began)) Count (at_cell a))).
Qed.

From CppL Require NativeUnrTableSubtractResult.

Lemma integral_bill : forall i j n ds,
  {ds = List.repeat (Row (RInt i) (RInt j)) n} + {ds <> List.repeat (Row (RInt i) (RInt j)) n}.
Proof.
  intros i j n. induction n as [|n IH];intros [|item ds];try (left;reflexivity);try (right;discriminate).
  destruct item;try (right;discriminate). destruct k,v;try (right;discriminate).
  assert (Dec : forall u v : ikind, {u=v}+{u<>v}) by (decide equality;apply Z.eq_dec).
  cbn [List.repeat]. destruct (Dec k i) as [->|Bad];[|right;congruence]. destruct (Dec k0 j) as [->|Bad];[|right;congruence].
  destruct (IH ds) as [->|Bad];[left;reflexivity|right;cbn [List.repeat];congruence].
Qed.

From CppL Require NativeUnrBufferReview NativeUnrBufferDefinitions NativeUnrBufferStoreSites
  NativeUnrBufferExchangeRoots NativeUnrBufferConstruction NativeUnrBufferDirect NativeUnrBufferContainerView.

Lemma nested_update : forall i G sigma K s p w k g v N,
  NativeUnrBufferDefinitions.checking i -> owed i ->
  led i G (sigma,Running (Write false p w k) K s) ->
  lookup (root p) (memory s) = Some (Cell g v) -> ~ NativeUnrBufferStack.container_value v ->
  assign false (memory s) p w = Some N -> ~ extends (memory s) N ->
  1 < List.length (NativeCxxValue.path p) ->
  exists old, fetch (memory s) p = Some old /\ NativeUnrBufferStack.changed old false w.
Proof.
  intros * Check Ow Run Here NotContainer Put Changed Deep.
  destruct (NativeUnrBufferExchangeRoots.inspected_prefix _ _ _ Check Ow Run)
    as (path & Whole & Prev).
  specialize (Prev _ (NativeUnrBufferExchangeRoots.checked_uses _ _ _ Check Ow Whole)).
  set (home := NativeUnrBufferExchangeRoots.owned_on i path) in *.
  destruct (@NativeUnrBufferConstruction.AfterArguments.changed_store i
    (NativeUnrBufferReview.TraceExchange home) _ _ _ _ _ _ _ _ Ow Run Put Changed Prev)
    as (_ & _ & fresh & Code & _ & _ & Read & _).
  assert (Foreign : ~ @NativeUnrBufferStack.swap_target (NativeUnrBufferReview.TraceExchange home) p).
  { intros Hit. destruct (proj2 (Hit eq_refl)) as
      [_ (value & cont & F & m & Container & (H & tau & y & There) & Time & _)].
    destruct (proj1 Whole _ _ There) as [Led [Edge Tail]].
    assert (Born : NativeUnrBufferDirect.allocation i (G,(sigma,Running (Write false p w k) K s))
        (root p) value cont).
    { exists H,tau,F,m. split;[exact Led|]. split;[exact Time|].
      destruct y as [J d]. destruct Edge as [Eq (resp & e & Step)].
      cbn [fst snd] in Eq,Step. injection Step as _ <-. subst J. rewrite <- Time. exact Tail. }
    exact (NotContainer (NativeUnrBufferContainerView.allocated_container _ _ _ _ _
      Check Ow Container Born _ _ eq_refl Here)). }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  2: { contradiction. }
  remember false as b eqn:Flag in Site.
  destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op _|q x Seen Index].
  - discriminate.
  - pose proof (proj2 Born) as Empty. change (NativeCxxValue.path p = []) in Empty.
    change (1 < List.length (NativeCxxValue.path p ++ [PField f])) in Deep.
    rewrite Empty in Deep. exfalso. exact (Nat.lt_irrefl _ Deep).
  - exists old. split;[exact (Read _ _ Seen)|now rewrite <- Flag].
  - contradiction.
Qed.

Definition integer_slot v :=
  match v with VInt _ _ | VUninit _ => true | _ => false end.

Lemma moved_integer : forall v, integer_slot (moved_from v) = true ->
  integer_slot v = true /\ moved_from v = v.
Proof.
  destruct v;try discriminate;try (split;reflexivity).
  cbn [moved_from]. destruct (Pos.eqb _ _);discriminate.
Qed.

Lemma kept_integer : forall old w,
  NativeUnrBufferStack.changed old false w -> integer_slot w = true -> integer_slot old = true.
Proof.
  intros * Store Result.
  destruct (NativeUnrBufferStoreSites.nonstructural _ _ Store) as [[_ [Leaf _]]|[_ ->]];
    [|exact (proj1 (moved_integer _ Result))].
  inversion Store;subst;try discriminate;try reflexivity.
  2: { exact (proj1 (moved_integer _ Result)). }
  lazymatch goal with Eq : adapt _ old ?v = Some _ |- _ =>
    destruct old;try discriminate Leaf;try reflexivity;
    destruct v;cbn [adapt] in Eq;try discriminate Eq;
    repeat match type of Eq with context[if ?b then _ else _] => destruct b;try discriminate Eq end;
    injection Eq as <-;discriminate Result end.
Qed.

Lemma integer_field : forall tail w v after old,
  path_set tail w v = Some after -> path_get tail v = Some old ->
  NativeUnrBufferStack.changed old false w -> integer_slot after = true -> integer_slot v = true.
Proof.
  intros [|st tail] w v after old Put Read Store Result.
  - injection Put as <-. injection Read as <-. exact (kept_integer _ _ Store Result).
  - destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
      as (first & next & _ & _ & Write).
    destruct after;try discriminate Result;
    pose proof (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Write) as Seen;
    destruct st;discriminate.
Qed.

Definition second_integer pair :=
  match step_get (PField s_second) pair with
  | Some item => integer_slot item | None => false end.

Lemma pair_integer : forall tail w key old after prior,
  path_set tail w (VPair key old) = Some after ->
  path_get tail (VPair key old) = Some prior ->
  NativeUnrBufferStack.changed prior false w ->
  second_integer after = true -> integer_slot old = true.
Proof.
  intros [|st tail] w key old after prior Put Seen Change Last.
  - injection Put as <-. injection Seen as <-.
    destruct (NativeUnrBufferStoreSites.nonstructural _ _ Change) as [[_ [Impossible _]]|[_ ->]];
      [discriminate|].
    exact (proj1 (moved_integer _ Last)).
  - destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
      as (item & updated & Before & Sub & Write).
    unfold second_integer in Last.
    destruct (NativeCxxOperands.step_same (PField s_second) st) eqn:Same.
    + apply NativeCxxOperands.step_same_iff in Same. subst st.
      change (Some old = Some item) in Before. injection Before as <-.
      change (path_get tail old = Some prior) in Seen.
      rewrite (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Write) in Last.
      exact (integer_field _ _ _ _ _ Sub Seen Change Last).
    + rewrite (NativeKernelSelectorReplacement.selector_sibling _ _ _ _ Write _) in Last;[exact Last|].
      intro Eq. rewrite (proj2 (NativeCxxOperands.step_same_iff _ _) Eq) in Same. discriminate.
Qed.

Definition row_integer j table :=
  match step_get (PRow j) table with
  | Some row => second_integer row | None => false end.

Lemma map_integer : forall j st tail w v after prior,
  path_set (st :: tail) w v = Some after ->
  path_get (st :: tail) v = Some prior ->
  NativeUnrBufferStack.changed prior false w ->
  row_integer j after = true -> row_integer j v = true.
Proof.
  intros * Put Seen Change Last.
  destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
    as (pair & updated & Before & Sub & Write).
  unfold row_integer in Last |- *.
  destruct (NativeCxxOperands.step_same (PRow j) st) eqn:Same.
  - apply NativeCxxOperands.step_same_iff in Same. subst st.
    rewrite Before. cbn [path_get] in Seen. rewrite Before in Seen.
    destruct (NativeKernelSelectorReplacement.selector_row_shape _ _ _ Before) as (key & item & ->).
    rewrite (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Write) in Last.
    assert (Pair : NativeKernelSelectorReplacement.projected_write (PRow j) updated = updated).
    { destruct tail as [|u tail].
      - injection Sub as <-. injection Seen as <-.
        destruct (NativeUnrBufferStoreSites.nonstructural _ _ Change) as [[_ [Impossible _]]|[_ ->]];
          [discriminate|reflexivity].
      - exact (NativeKernelPathReplacement.ancestor_write _ _ _ (u::tail) _ _ ltac:(discriminate) Before Sub). }
    rewrite Pair in Last. exact (pair_integer _ _ _ _ _ _ Sub Seen Change Last).
  - rewrite (NativeKernelSelectorReplacement.selector_sibling _ _ _ _ Write _) in Last;[exact Last|].
    intro Eq. rewrite (proj2 (NativeCxxOperands.step_same_iff _ _) Eq) in Same. discriminate.
Qed.

Definition coefficient_slot j v :=
  match step_get (PField F_terms) v with Some table => row_integer j table | None => false end.

Definition has_coefficient j v := outside_at 0 v = false /\ coefficient_slot j v = true.

Lemma coefficient_change : forall i G sigma K s p w k g v N after,
  NativeUnrBufferDefinitions.checking i -> owed i ->
  led i G (sigma,Running (Write false p w k) K s) ->
  lookup (root p) (memory s) = Some (Cell g v) -> assign false (memory s) p w = Some N ->
  path_set (NativeCxxValue.path p) w v = Some after ->
  forall j, has_coefficient j after -> has_coefficient j v.
Proof.
  intros * Check Ow Led Here Assign Put j [Expression Have].
  assert (Act : NativeUnrMachine.step (environment i) (fun _ _ => k) (fun _ _ => k) 0
    (Running (Write false p w k) K s) =
      Some (ChangeCell false p w,Running k K (State N (next s)))).
  { cbn [NativeUnrMachine.step NativeUnrMachine.perform rest_of]. now rewrite Assign. }
  pose proof (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Led Act) as Whole.
  pose proof (proj1 (expression_below_write _ _ _ _ _ Put Whole Expression)) as Before.
  split;[exact Before|].
  destruct (coefficient_slot j v) eqn:Bad;[reflexivity|].
  assert (Changed : ~ extends (memory s) N).
  { intro More. specialize (More _ _ Here).
    unfold assign in Assign. rewrite Here in Assign. destruct (current _ _);[|discriminate].
    cbn [contents] in Assign. rewrite Put in Assign. injection Assign as <-.
    rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here) in More.
    injection More as ->. congruence. }
  exfalso. unfold coefficient_slot in Have,Bad.
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Path.
  { injection Put as <-. specialize (Whole 0 0 eq_refl). congruence. }
  destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
    as (value & updated & Read & Sub & Write).
  destruct (NativeCxxOperands.step_same (PField F_terms) st) eqn:Same.
  2: { rewrite (NativeKernelSelectorReplacement.selector_sibling _ _ _ _ Write _) in Have;[congruence|].
       intro Eq. rewrite (proj2 (NativeCxxOperands.step_same_iff _ _) Eq) in Same. discriminate. }
  apply NativeCxxOperands.step_same_iff in Same. subst st.
  rewrite Read in Bad. rewrite (NativeKernelSelectorReplacement.selector_readback _ _ _ _ Write) in Have.
  change (row_integer j updated = true) in Have.
  destruct tail as [|u tail].
  { injection Sub as <-. pose proof (no_terms_reset_to_rows _ _ _ _ _ _ _ _ Ow Led 0 Path) as Reset.
    destruct w;try discriminate Have.
    match goal with a : list (NativeCxxValue.value * NativeCxxValue.value) |- _ =>
      specialize (Reset (Instance _ _ _) a eq_refl);subst a;destruct j;discriminate Have end. }
  assert (NotContainer : ~ NativeUnrBufferStack.container_value v).
  { destruct v;try discriminate Before;exact (fun H => H). }
  destruct (nested_update _ _ _ _ _ _ _ _ _ _ _ Check Ow Led Here NotContainer Assign Changed
    ltac:(rewrite Path;cbn [List.length];lia)) as (prior & Fetch & Store).
  unfold fetch in Fetch. rewrite Here in Fetch. destruct (current _ _);[|discriminate].
  rewrite Path in Fetch. cbn [contents path_get] in Fetch. rewrite Read in Fetch.
  pose proof (map_integer j _ _ _ _ _ _ Sub Fetch Store Have) as Good. congruence.
Qed.

Definition coefficient_kept v u := forall j, has_coefficient j u -> has_coefficient j v.

Lemma coefficient_preserved : forall i G pi d es z,
  NativeUnrBufferDefinitions.checking i -> owed i -> led i G d ->
  course drawing reply event count (stepping i) pi d es z ->
  forall s t a v,
    store_of (snd d) = Some s -> store_of (snd z) = Some t ->
    a < count d -> ~ In (EndCell a) es ->
    lookup a (memory t) = Some (Cell 0 v) ->
    exists u, lookup a (memory s) = Some (Cell 0 u) /\ coefficient_kept u v.
Proof.
  intros * Check Ow Led Walk. intros * Start Last Old Fresh End.
  destruct (fixed_course_with (S a) i (fun state => exists H, led i H state) coefficient_kept
    (fun _ _ H => H) (fun _ _ _ Before After j Typed => Before j (After j Typed))
    ltac:(intros * (H & Here) _ Step;exact (ex_intro _ _ (LedNext _ _ _ _ _ _ Here Step)))
    ltac:(intros * [H Here] _ Root Put Write;exact (coefficient_change _ _ _ _ _ _ _ _ _ _ _ _
      Check Ow Here Root Put Write))
    pi d es z Walk s t a 0 v (ex_intro _ G Led) Old Start Last (Nat.lt_succ_diag_r _) Fresh End)
    as (g & u & Read & Bound & Same & _).
  assert (g = 0) by lia. subst g. exists u. exact (conj Read (Same eq_refl)).
Qed.

Lemma prior_coefficient : forall i init n,
  ready i -> NativeUnrBufferDefinitions.checking i -> owed i -> earlier i init n ->
  forall x es z pre pi d s t a seq y,
    runs x es z -> runs (initial i init) pre x -> List.length pre + List.length es <= n ->
    reaches drawing reply event count (stepping i) pi (begun i init) d ->
    P.observes i (snd x) d -> a < count d -> store_of (snd d) = Some s ->
    direct_end i z a t -> fetch (memory t) (at_cell a) = Some (enc_expression seq y) -> seq <> [] ->
    forall T rs j key item, fetch (memory s) (result_terms a) = Some (map_value T rs) ->
    nth_error rs j = Some (key,item) -> integer_slot item = true.
Proof.
  intros * Ready Check Ow Earlier. intros * Tail Beg Len Past View Low At Last Read Many.
  intros * Before Row.
  destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ Tail
    _ _ _ Beg Len Past View) as (theta & events & last & Reached & Walk & Final).
  destruct (Last _ Final) as (Store & Alive & obj & Get & Shape).
  unfold fetch in Read. cbn [root at_cell current version] in Read. rewrite Get in Read.
  injection Read as ->.
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Reached) as (xs & Front).
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Front _ (LedFirst i init)) as [G Led].
  assert (Fresh : ~ In (EndCell a) events).
  { intro Done. exact (Alive (NativeUnrTableStable.retired_along _ _ _ _ _ Walk _ a Ow Led (or_introl Done))). }
  destruct (coefficient_preserved _ _ _ _ _ _ Check Ow Led Walk _ _ _ _ At Store Low Fresh Get)
    as (v & Lookup & Keep).
  destruct (payload_history_with _ _ _ _ _ _ Ow Led Walk _ _ _ _ _ At Store Low Fresh Get)
    as (h & old & Prior & _ & Stayed & _).
  rewrite Lookup in Prior. injection Prior as <- <-.
  assert (Width : terms_width 0 T_terms (List.length seq) (enc_expression seq y)).
  { exists (enc_terms seq),[(F_constant,V_wide y)]. split;[reflexivity|apply length_map]. }
  destruct (proj2 (Stayed eq_refl) 0 T_terms (List.length seq) ltac:(destruct seq;[contradiction|cbn;lia]) Width)
    as (terms & rest & Image & Size).
  injection Image as ->.
  unfold fetch in Before. cbn [result_terms at_cell NativeCxxValue.member root] in Before.
  rewrite Lookup in Before.
  change (Some (map_value T_terms terms) = Some (map_value T rs)) in Before.
  unfold map_value in Before. injection Before as _ _ _ <-.
  assert (Index : j < List.length seq).
  { rewrite <- Size. apply (proj1 (nth_error_Some _ _)). rewrite Row. discriminate. }
  destruct (nth_error seq j) as [[k x0]|] eqn:Here;
    [|exact (False_rect _ (proj2 (nth_error_Some _ _) Index Here))].
  assert (LastInteger : has_coefficient j (enc_expression seq y)).
  { split;[exact Shape|]. change (row_integer j (map_value T_terms (enc_terms seq)) = true).
    unfold row_integer,map_value. cbn [step_get]. unfold enc_terms. rewrite nth_error_map,Here. reflexivity. }
  destruct (Keep _ LastInteger) as [_ Typed].
  change (row_integer j (map_value T_terms terms) = true) in Typed.
  unfold row_integer,map_value in Typed. cbn [step_get] in Typed. rewrite Row in Typed. exact Typed.
Qed.

Lemma integer_leaf : forall tail w v result,
  integer_slot v = true -> path_set tail w v = Some result -> tail = [].
Proof.
  intros [|st tail] w v result Int Put;[reflexivity|].
  destruct v;try discriminate Int;destruct st;discriminate Put.
Qed.

Lemma pair_field : forall tail w key old after,
  tail <> [] -> integer_slot key = true -> integer_slot old = true ->
  path_set tail w (VPair key old) = Some after ->
  tail = [PField s_first] \/ tail = [PField s_second].
Proof.
  intros [|st tail] w key old after Nonempty First Second Put;[contradiction|].
  destruct (proj1 (NativeKernelPathReplacement.path_write_parts _ _ _ _ _) Put)
    as (value & updated & Read & Sub & Write).
  destruct st as [f| | | | | | |];try discriminate Read.
  cbn [step_get VPair field_get] in Read.
  destruct (Pos.eqb f s_first) eqn:One.
  - apply Pos.eqb_eq in One. injection Read as <-.
    rewrite (integer_leaf _ _ _ _ First Sub),One. now left.
  - destruct (Pos.eqb f s_second) eqn:Two;[|discriminate].
    apply Pos.eqb_eq in Two. injection Read as <-.
    rewrite (integer_leaf _ _ _ _ Second Sub),Two. now right.
Qed.

Definition indexed_scalar (rs : list (value * value)) e :=
  exists q w j n item, e = ChangeCell false q w /\
    nth_error rs j = Some (V_index n,item) /\ integer_slot item = true /\
    (NativeCxxValue.path q = [PField F_terms;PRow j;PField s_first] \/
     NativeCxxValue.path q = [PField F_terms;PRow j;PField s_second]).

Lemma indexed_scalar_after : forall i init start es z a s seq y,
  ready i -> NativeUnrBufferDefinitions.checking i -> owed i -> fit (environment i) ->
  earlier i init (List.length es) -> receivers_before i init (List.length es) ->
  direct_end i z a s -> fetch (memory s) (at_cell a) = Some (enc_expression seq y) -> seq <> [] ->
  unarmed_terms i init start es z a -> indexed_as indexed_scalar i init start es z a.
Proof.
  intros * Ready Check Ow Fit Earlier Prior End Read Many.
  refine (unarmed_index_with indexed_scalar i init start es z a s Ready Ow Fit Earlier Prior End _ _).
  { intros T Empty.
    pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms seq)) Read eq_refl) as Entries.
    change (fetch (memory s) (result_terms a) = Some (map_value T_terms (enc_terms seq))) in Entries.
    rewrite Empty in Entries. destruct seq;[contradiction|discriminate]. }
  intros prefix r v e x post T rs keys client Cut Begin One Tail On Client Change Keys Edit Row Pair.
  destruct Change as (hist & d & events & last & old & stamp & current &
    Was & Seen & _ & _ & Follow & Final & At & Map & Low & Now & _).
  assert (Props : forall j key item, nth_error rs j = Some (key,item) -> integer_slot item = true).
  { assert (Length : List.length prefix + List.length (e :: post) <= List.length es).
    { rewrite Cut,(length_app prefix). lia. }
    intros j key item Entry.
    exact (prior_coefficient i init _ Ready Check Ow Earlier (r,v) (e::post) z prefix _ _ _ s a seq y
      ltac:(econstructor;eassumption) Begin Length Was Seen Low At End Read Many T rs j key item
      (map_fetch _ _ _ _ _ Map) Entry). }
  destruct Edit as (phi & G & tau & F & m & q & w & k & N & initial' & final &
    -> & _ & _ & _ & _ & _ & _ & _ & _ & _ & Root & _ & Back & Effect).
  destruct Effect as [(Full & _)|(j & suffix & key & val & c & first & lhs & second & rhs & updated &
    Path & InRange & Index & Store & Update & _ & AtMap)].
  { destruct Row as (p & val & j & suffix & Eq & _ & Path & _). injection Eq as <- <-.
    rewrite Full in Path. discriminate. }
  pose proof (Props _ _ _ Index) as Typed.
  pose proof (in_map fst _ _ (nth_error_In _ _ Index)) as InKeys.
  rewrite Keys in InKeys. apply in_map_iff in InKeys as (n & Name & _).
  change (V_index n = key) in Name. subst key.
  assert (Last : integer_slot rhs = true).
  { destruct (continued _ _ _ _ _ _ _ Ready Was Follow) as (More & theta & Moved).
    rewrite (changed_client_memory _ _ _ _ _ _ _ _ _ _ _ _ On Client Final Now Back) in AtMap.
    assert (Size : List.length (prefix ++ [ChangeCell false q w]) + List.length post <= List.length es).
    { rewrite Cut,!length_app. cbn [List.length]. lia. }
    pose proof (one_more _ _ _ _ _ Begin One) as Trace.
    exact (prior_coefficient i init _ Ready Check Ow Earlier _ post z _ _ _ _ s a seq y
      Tail Trace Size Moved Final (Nat.lt_le_trans _ _ _ Low More) Now End Read Many T updated j lhs rhs
      AtMap (NativeKernelDefine.list_get_set _ _ _ _ _ Update)). }
  assert (Nonempty : suffix <> []).
  { intros ->. destruct (Pair q w j eq_refl Path) as (n' & item & Entry & Value & Move).
    rewrite Index in Entry. injection Entry as _ <-. rewrite Value in Store.
    change (Some (VPair (V_index n') (moved_from val)) = Some (VObj c [(first,lhs);(second,rhs)])) in Store.
    injection Store as _ _ <- _ <-. exact (Move (proj2 (moved_integer _ Last))). }
  exists q,w,j,n,val. split;[reflexivity|]. split;[exact Index|]. split;[exact Typed|].
  destruct (pair_field _ _ (V_index n) _ _ Nonempty eq_refl Typed Store) as [->| ->];auto.
Qed.

Definition transferred_by (edit : list (value * value) -> event -> Prop) i init prefix before start es (z : point) depth a l rs
    (after : heap) :=
  let R := fst (fst before) in let U := fst (fst z) in
  let addr := NativeCxxValue.member l F_terms in let slot := next (space R) in
  (outgoing R = None /\ addresses U addr = None) \/
  exists tree, outgoing R = Some tree /\ addresses U addr = Some slot /\
    table_in (memory (space after)) slot 0 tree /\
    (release_event i init prefix before tree
       (fun pre r v e t => accountable_local i init pre r v e t tree) \/
     (rows tree <> enc_terms rs /\ release_event i init prefix before tree
       (fun pre r v e t => exists E mem p x ds, charged_release i init pre r v e t tree E mem p x ds)) \/
     (depth = 0 /\ changed_difference i init start es z a slot tree /\
        unarmed_terms i init start es z a /\ indexed_as edit i init start es z a)).

Definition transferred_expression := transferred_by term_pair_edit.

Definition other_release i init prefix before tree rs :=
  release_event i init prefix before tree
    (fun pre r v e t => accountable_local i init pre r v e t tree) \/
  (rows tree <> enc_terms rs /\ release_event i init prefix before tree
    (fun pre r v e t => exists E mem p x ds, charged_release i init pre r v e t tree E mem p x ds)).

Lemma release_or_match : forall i init prefix before tree rs,
  release_origin i init prefix before tree ->
  other_release i init prefix before tree rs \/
  (rows tree = enc_terms rs /\ rows_fit rs /\ LinearCanonical.increasing rs).
Proof.
  intros * History.
  destruct History as (pre & r & v & e & t & w & post & Cut & Beg & Step & End & Held & Source).
  destruct Source as [Paid|Local].
  2: { left. left. exists pre,r,v,e,t,w,post. exact (conj Cut (conj Beg (conj Step (conj End (conj Held Local))))). }
  pose proof Paid as (E & mem & origin & y & ds & front & first & node & event0 & ys & h & at0 &
    old & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Fit & Inc) & _ & _ & Rows & _).
  assert (Dec : forall u v : nat * Z, {u=v}+{u<>v}) by (decide equality;[apply Z.eq_dec|apply Nat.eq_dec]).
  destruct (list_eq_dec Dec ys rs)
    as [->|Other].
  - right. exact (conj Rows (conj Fit Inc)).
  - left. right. split;[intros Eq;apply Other;apply NativeUnrTableSubtractResult.terms_inj;congruence|].
    exists pre,r,v,e,t,w,post. exact (conj Cut (conj Beg (conj Step (conj End (conj Held Paid))))).
Qed.

Lemma transferred_at_opening : forall i init prefix before start es z depth a l rs after val p,
  carries_depth a depth val (fst (fst before)) after (fst (fst z)) ->
  root l = a -> NativeCxxValue.path l = List.repeat PSome depth ->
  expression (at_cell a) val = Some (p,false) ->
  (forall tree, outgoing (fst (fst before)) = Some tree -> release_origin i init prefix before tree) ->
  (forall tree, outgoing (fst (fst before)) = Some tree ->
     rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
     depth = 0 /\ changed_difference i init start es z a (next (space (fst (fst before)))) tree /\
     unarmed_terms i init start es z a /\ indexed_edit i init start es z a) ->
  transferred_expression i init prefix before start es z depth a l rs after.
Proof.
  intros * (_ & Installed & Address & _) Root Path Shape History Missing.
  unfold transferred_expression,transferred_by. unfold installation in Installed. rewrite Shape in Installed.
  assert (Kept : addresses (fst (fst z)) (NativeCxxValue.member l F_terms) =
      addresses after (terms_at depth a)).
  { destruct l as [b g steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Address. }
  cbv zeta. destruct (outgoing (fst (fst before))) as [tree|] eqn:Out.
  2: { left. split;[reflexivity|exact (eq_trans Kept (proj2 (proj2 Installed)))]. }
  right. exists tree. destruct Installed as (_ & _ & Found & At).
  unfold detached in At. rewrite Out in At.
  refine (conj eq_refl (conj (eq_trans Kept Found) (conj At _))).
  destruct (release_or_match _ _ _ _ _ rs (History tree eq_refl)) as [[Local|Other]|[Rows [Fit Inc]]].
  - now left.
  - right. now left.
  - right. right. exact (Missing tree eq_refl Rows Fit Inc).
Qed.

Definition changed_receipt i init es (z : point) a depth val l rs :=
  let U := fst (fst z) in let addr := NativeCxxValue.member l F_terms in
  (NativeUnrBufferStack.assignment_birth val /\ forall j, outside_at j val = true) \/
  exists prefix r v t w post,
    let R := fst r in let slot := next (space R) in let tree := detached R in
    es = prefix ++ BeginCell val :: post /\
    runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (BeginCell val,(t,w)) /\
    runs (t,w) post z /\ opens_slot a r v (BeginCell val) t /\
    outside_at depth val = false /\
    ((addresses U addr = None /\ (expression (at_cell a) val = None \/ outgoing R = None)) \/
      exists tag current,
        addresses U addr = Some slot /\
        table_in (memory (space (fst t))) slot 0 tree /\
        table_in (memory (space U)) slot tag current /\
        ~ (rows current = enc_terms rs /\ rows_fit rs /\ LinearCanonical.increasing rs) /\
        ((rows current = rows tree /\ (depth = 0 \/ (tag = 0 /\ current = tree)) /\
          (outgoing R = None \/ other_release i init prefix (r,v) tree rs)) \/
         (depth = 0 /\ (paid_difference i init (List.length (prefix ++ [BeginCell val]))
            (List.length es) a slot tree \/
           changed_terms i init (List.length (prefix ++ [BeginCell val])) (List.length es) a slot tree)))).

Lemma changed_receipt_at : forall i init es z a g depth val l rs s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (initial i init) es z ->
  root l = a -> NativeCxxValue.path l = List.repeat PSome depth ->
  ~ NativeUnrTableDonors.owner (fst (fst z)) s l rs ->
  selected_residence i init es z a g depth val ->
  changed_receipt i init es z a depth val l rs.
Proof.
  intros * Ready Ow Fit Earlier Prior Whole Root Path Missing
    [[_ Writable]|(prefix & r & v & t & w & post & Cut & Begin & Step & End & Open &
      Bad & Installed & Address & Nested & Direct)].
  - left. exact Writable.
  - right. exists prefix,r,v,t,w,post.
    refine (conj Cut (conj Begin (conj Step (conj End (conj Open (conj Bad _)))))).
    set (U := fst (fst z)) in *. set (R := fst r) in *. set (slot := next (space R)).
    assert (Addr : addresses U (NativeCxxValue.member l F_terms) = addresses (fst t) (terms_at depth a)).
    { destruct l as [b u steps]. cbn [root NativeCxxValue.path] in Root,Path. subst b steps. exact Address. }
    assert (Either : (addresses (fst t) (terms_at depth a) = None /\
      (expression (at_cell a) val = None \/ outgoing R = None)) \/
      (addresses (fst t) (terms_at depth a) = Some slot /\
       table_in (memory (space (fst t))) slot 0 (detached R))).
    { unfold installation in Installed. destruct (expression (at_cell a) val) as [[p clear]|];
        [|left;split;[exact Installed|now left]].
      destruct Installed as (_ & _ & Found). destruct (outgoing R) as [tree|] eqn:Out.
      - right. exact Found.
      - destruct clear;[right;exact Found|]. left. split;[exact Found|now right]. }
    destruct Either as [[Absent Why]|[Found First]].
    + left. split;[exact (eq_trans Addr Absent)|exact Why].
    + right. rewrite Found in Addr.
      assert (Wrong : forall tag current,
        table_in (memory (space U)) slot tag current ->
        ~ (rows current = enc_terms rs /\ rows_fit rs /\ LinearCanonical.increasing rs)).
      { intros * Table (Rows & Fits & Inc). exact (Missing (physical_copy _ _ _ _ _ _ _ Addr Table Rows Fits Inc)). }
      assert (Source : forall tag current, table_in (memory (space U)) slot tag current ->
          rows current = rows (detached R) ->
          outgoing R = None \/ other_release i init prefix (r,v) (detached R) rs).
      { intros * Last Equal. destruct (outgoing R) as [tree|] eqn:Out;[right|now left].
        assert (Len : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
        pose proof (actual_release _ _ _ Ready Ow Fit Earlier Prior prefix _ tree Len
          (prior_release _ _ _ Ready Ow Fit Earlier Prior prefix _ tree Len Begin Out)) as Physical.
        pose proof (source_of_release _ _ _ Ready Ow Fit Earlier prefix _ tree Len Physical) as Origin.
        assert (Same : detached R = tree) by (unfold detached;now rewrite Out).
        rewrite <- Same in Origin.
        destruct (release_or_match _ _ _ _ _ rs Origin) as [Actual|[Rows Other]];[exact Actual|].
        exact (False_rect _ (Wrong _ _ Last (conj (eq_trans Equal Rows) Other))). }
      destruct depth as [|depth].
      * assert (Owned : owned_heap U).
        { unfold U. destruct z as [data state]. exact (proj1 (secured_before (storage_at_launch
            NativeUnrTableCacheTag.launched_cache) _ _ Ready Ow Fit es data state Prior Earlier Whole)). }
        destruct (receiver_table _ _ _ (directory_owned _ Owned) Addr) as (tag & current & Last).
        exists tag,current. refine (conj Addr (conj First (conj Last (conj (Wrong tag current Last) _)))).
        assert (Identity : rows current = rows (detached R) \/
          NativeUnrTableFreshTerms.term_change i init (List.length (prefix ++ [BeginCell val])) (List.length es) a slot (detached R)).
        { destruct (Direct eq_refl slot 0 (detached R) Found First)
            as [[_ (stamp & tree & Live & _ & [Same|Write])]|Paid];[|right;now left|now right].
          left. pose proof (read_table_exact _ _ _ _ Last) as Here.
          rewrite (read_table_exact _ _ _ _ Live) in Here. injection Here as ->. exact Same. }
        destruct Identity as [Same|[Write|Changed]].
        -- left. exact (conj Same (conj (or_introl eq_refl) (Source tag current Last Same))).
        -- right. split;[reflexivity|]. left. exact (assigned_difference _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Write).
        -- right. split;[reflexivity|now right].
      * destruct (Nested depth eq_refl slot 0 (detached R) (conj Found First)) as [_ Last].
        exists 0,(detached R). refine (conj Addr (conj First (conj Last (conj (Wrong _ _ Last) _)))).
        left. split;[reflexivity|]. split;[right;now split|exact (Source _ _ Last eq_refl)].
Qed.

Definition routed_headers i init es (z : point) :=
  exists tau q f K own h,
    let target := ((actual i,(tau,H.PRunning (Load q f) K own h)) : B.point) in
    (exists site, snd (A.active (fst (snd z))) = AtClient site target) /\
    (next (store_at i) <= root q ->
      exists prefix r v val t w post, es = prefix ++ BeginCell val :: post /\
        runs (initial i init) prefix (r,v) /\ stepP (r,v) = Some (BeginCell val,(t,w)) /\
        runs (t,w) post z /\ opens_slot (root q) r v (BeginCell val) t /\
        (forall tree, outgoing (fst r) = Some tree ->
          (physical_release i init prefix (r,v) tree /\ release_origin i init prefix (r,v) tree) /\
          released_copy i init prefix (r,v) (List.length (prefix ++ [BeginCell val])) es z q f (src own h) val tree) /\
        projected_copy i init (List.length (prefix ++ [BeginCell val])) es z q f (src own h) val (fst r) /\
        (forall body T, lookup (root q) (memory (src own h)) = Some (Cell 0 body) ->
          outside_at 0 body = false -> path_get [PField F_terms] val = Some (map_value T []) ->
          fetch (memory (src own h)) (result_terms (root q)) = Some (map_value T [])) /\
        opening_rows (root q) val (src own h) /\
        forall body depth, lookup (root q) (memory (src own h)) = Some (Cell 0 body) ->
          outside_at depth body = false ->
          carries_depth (root q) depth val (fst r) (fst t) (fst (fst z)) /\
          (depth = 0 -> direct_history i init (List.length (prefix ++ [BeginCell val]))
            (List.length es) (root q) (fst t) (fst (fst z)))).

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
  enough (Carry : forall body depth, lookup (root q) (memory (src own h)) = Some (Cell 0 body) ->
    outside_at depth body = false ->
    carries_depth (root q) depth payload (fst r) (fst t) (fst R) /\
    (depth = 0 -> direct_history i init (List.length (prefix ++ [BeginCell payload]))
      (List.length es) (root q) (fst t) (fst R))).
  { assert (Trace : runs (initial i init) es z).
    { rewrite Cut. eapply routed_join;[exact Start|econstructor;eassumption]. }
    assert (Apply : projected_copy i init (List.length (prefix ++ [BeginCell payload])) es z q f
      (src own h) payload (fst r)).
    { refine (projected_owner i init _ es z _ _ _ _ _ _ Ready Ow Fit Earlier Prior Trace _ Carry).
      exists b,site,u,tau,own,h,(Load q f),K. now split. }
    split.
    2: { split;[exact Apply|]. split.
         2: { split;[|exact Carry].
              refine (opening_width i init es z (root q) (src own h) Ready Ow Fit Earlier _
                prefix r node payload t w post Cut Start Step End Open).
              intros last body Seen Present. rewrite (running_source _ _ _ _ _ _ _ (proj1 Seen)).
              split;[reflexivity|].
              intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Present))). }
         intros body T Present Shape Empty.
         refine (empty_terms_unchanged i init es z (root q) (src own h) Ready Ow Fit Earlier Prior _
           prefix r node payload t w post T Cut Start Step End Open Empty).
         intros last Seen. rewrite (running_source _ _ _ _ _ _ _ (proj1 Seen)).
         split;[reflexivity|]. split;[|now exists body].
         intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Present))). }
    intros tree Out. assert (Len : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
    pose proof (actual_release _ _ _ Ready Ow Fit Earlier Prior prefix _ tree Len
      (prior_release _ _ _ Ready Ow Fit Earlier Prior prefix _ tree Len Start Out)) as Source.
    split;[exact (conj Source (source_of_release _ _ _ Ready Ow Fit Earlier _ _ _ Len Source))|].
    exact (released_projection i init prefix (r,node) _ _ _ _ _ _ _ _ Apply Out Source). }
  intros body depth Get Bad.
  refine (payload_path i init es _ _ depth _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior
    Cut Start Step End Open _).
  intros last Observed. rewrite (running_source _ _ _ _ _ _ _ (proj1 Observed)).
  split;[|do 2 eexists;exact (conj eq_refl (conj Get Bad))].
  intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get))).
Qed.

Definition initial_terms i init pre (r : NativeUnrTableRouting.store) v a (t : NativeUnrTableRouting.store) :=
  let q := next (space (fst r)) in let tree := detached (fst r) in
  outgoing (fst t) = None /\
  addresses (fst t) (NativeCxxValue.member (at_cell a) F_terms) = Some q /\
  table_in (memory (space (fst t))) q 0 tree /\
  (tree = Leaf \/ (tree <> Leaf /\ outgoing (fst r) = Some tree /\
    physical_release i init pre (r,v) tree)).

Lemma initial_terms_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v a (t : NativeUnrTableRouting.store),
    List.length pre <= n -> runs (initial i init) pre (r,v) ->
    fst t = begin_cell (fst r) a (enc_expression [] 0) ->
    initial_terms i init pre r v a t.
Proof.
  intros * Ready Ow Fit Earlier Prior pre r v a t Len Run Start.
  assert (Previous : receivers_before i init (List.length pre)).
  { intros fs Bound. exact (Prior fs ltac:(lia)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit pre r v Previous
    (prior_dispatch _ _ _ _ Earlier Len) Run) as [Owned _].
  unfold initial_terms. rewrite Start. unfold begin_cell. cbn [expression enc_expression].
  unfold take_tree,detached.
  destruct (outgoing (fst r)) as [tree|] eqn:Out.
  - pose proof (placed_tree (fst r) (NativeCxxValue.member (at_cell a) F_terms) tree Owned
      (proj2 (numbered_run _ _ _ _ _ Run)) Out) as [Here Live].
    refine (conj eq_refl (conj Here (conj Live _))).
    pose proof (actual_release _ _ _ Ready Ow Fit Earlier Prior pre _ tree Len
      (prior_release _ _ _ Ready Ow Fit Earlier Prior pre _ tree Len Run Out)) as Release.
    destruct tree;[now left|right;split;[discriminate|now split]].
  - split;[exact Out|]. split;[apply placed_at|]. split;[apply installed_leaf|now left].
Qed.

From CppL Require NativeUnrTableCombination.

Lemma saved_without_rows : forall R M d D p key a k w sign v x,
  linked R M d D (Invoke 137 [RLoc p;RLoc (at_cell key);RLoc (at_cell a)] k) ->
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  fetch M (at_cell a) = Some (enc_expression [] x) ->
  exists q tag, addresses R (NativeCxxValue.member (at_cell a) F_terms) = Some q /\
    table_in D q tag Leaf.
Proof.
  intros * Link Key Read. inversion Link;subst.
  - match goal with F : fetch M (at_cell key) = Some (V_index _) |- _ =>
      rewrite Key in F;discriminate end.
  - match goal with F : fetch M (at_cell a) = Some (enc_expression ?ys _),
       H : holds_terms _ ?tree ?ys |- _ =>
      rewrite Read in F; destruct ys as [|[j y] ys];[|discriminate];
      destruct H as (_ & _ & _ & Eq & _);
      pose proof (empty_rows tree Eq) as Null;subst tree end.
    do 2 eexists. split;eassumption.
Qed.

Lemma table_entry_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre y p, List.length pre <= n ->
  runs (initial i init) pre y -> at_client y p -> at_table p = true ->
  exists flag site, snd y = (A.outside flag site p,0).
Proof.
  intros * Ready Ow Fit Earlier pre [U node] p Len Trace Last Table.
  destruct (client_state _ _ _ _ Trace _ Last) as (flag & site & count' & Shape).
  cbn [snd] in Shape. subst node.
  exists flag,site. destruct count' as [|c];[reflexivity|].
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Trace [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) Len (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & source & Past & Observed & _).
  pose proof (no_pending_call _ _ _ _ _ _ _ _ _ Observed eq_refl) as Off. congruence.
Qed.

Lemma earlier_save_empty : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r y a t u events mid tau owner h p key k K M d w sign v x,
  let val := enc_expression [] 0 in let e := BeginCell val in
  let cmd := Invoke 137 [RLoc p;RLoc (at_cell key);RLoc (at_cell a)] k in
  let target := charged_at i tau owner h cmd K in
  List.length (pre ++ e :: events) < n ->
  runs (initial i init) pre (r,y) -> stepP (r,y) = Some (e,(t,u)) ->
  runs (t,u) events mid -> opens_slot a r y e t ->
  initial_terms i init pre r y a t ->
  at_client mid target -> B.client_at i target (tau,Running cmd K (State M d)) ->
  fetch M (at_cell key) = Some (enc_typed w sign v) ->
  lookup a M = Some (Cell 0 (enc_expression [] x)) ->
  detached (fst r) = Leaf.
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros pre r y a t u events [U node] tau owner h p key k K M d w sign v x val e cmd target
    Lt Start Step Tail Open (_ & Addr & Stored & _) Last View Key Get.
  set (bs := pre ++ e :: events).
  assert (Len : List.length bs <= n) by exact (Nat.lt_le_incl _ _ Lt).
  assert (Trace : runs (initial i init) bs (U,node)).
  { unfold bs. refine (routed_join _ _ _ _ _ Start _). econstructor;eassumption. }
  destruct (table_entry_at _ _ _ Ready Ow Fit Earlier _ _ _ Len Trace Last eq_refl)
    as (flag & site & Shape).
  cbn [snd] in Shape. subst node.
  pose proof (NativeUnrTableCombination.running_view i tau owner h cmd K _ View) as Eq.
  destruct (prior_link (storage_at_launch launched_cache) i init n Ready Ow Fit Earlier Prior
    bs U _ tau owner h K 137 [RLoc p;RLoc (at_cell key);RLoc (at_cell a)] k Lt Trace eq_refl)
    as (pi & Past & Seen & Owned & Link).
  rewrite Eq in Link. cbn [memory next] in Link.
  assert (Read : fetch M (at_cell a) = Some (enc_expression [] x)).
  { unfold fetch,at_cell. cbn [root]. rewrite Get. reflexivity. }
  destruct (saved_without_rows _ _ _ _ _ _ _ _ _ _ _ _ Link Key Read)
    as (q & tag & Dest & Empty).
  assert (Previous : receivers_before i init (List.length bs)).
  { intros fs Bound. exact (Prior fs ltac:(lia)). }
  destruct (payload_path i init bs (U,(A.outside flag site target,0)) a 0 val pre r y t u events
    Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Len) Previous eq_refl Start Step Tail Open)
    as [_ Path].
  { intros last Observed. rewrite (running_source i tau owner h cmd K _ (proj1 Observed)),Eq.
    split;[|do 2 eexists;exact (conj eq_refl (conj Get eq_refl))].
    intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get))). }
  destruct (Path eq_refl _ _ _ Addr Stored) as (Same & g & tree & Table & Keys & _).
  change (addresses (fst U) (NativeCxxValue.member (at_cell a) F_terms) =
    Some (next (space (fst r)))) in Same. cbn [fst] in Table.
  rewrite Dest in Same. injection Same as ->.
  pose proof (read_table_exact _ _ _ _ Empty) as First.
  rewrite (read_table_exact _ _ _ _ Table) in First. injection First as ->.
  apply empty_rows. symmetry in Keys. now apply map_eq_nil in Keys.
Qed.
