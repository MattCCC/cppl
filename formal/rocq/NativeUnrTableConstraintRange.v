From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAllocation NativeUnrTableSecured NativeUnrTableRegistrationTerms
  NativeUnrTablePathSingleton NativeUnrTableSearch.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeUnrTablePosted NativeCxxHeapLogic
  NativeUnrTableCallbacks NativeUnrMarks NativeUnrRun NativeCxxOperands NativeKernelCells.
From CppL Require Import NativeUnrTableCoefficientReturn NativeUnrTableScaleReturn NativeUnrTableExpressionFrame.
From CppL Require NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableRegionUpdate NativeUnrTableLogic.
From CppL Require NativeUnrTableBuilder NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTableRegistrationConstrain NativeUnrTableBuildLimitText NativeUnrTableBuildNegated
  NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTableArguments
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationInput NativeUnrTableClientPath.
From CppL Require NativeCxxInteger NativeKernelLinear NativeUnrSource NativeUnrRun NativeUnrMarks.
Import BodySteps.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildConstrain NativeUnrTableBuildText
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableSumCalls.
From CppL Require NativeCxxOrderBridge Semantics.
From CppL Require Import NativeUnrTableCopyReceipt NativeUnrTableInput.
From CppL Require Import NativeUnrTableBirth NativeUnrTableSubtractRange NativeUnrTableSubtractLoop.

Lemma begin_outgoing : forall R a v, outgoing R = None -> outgoing (begin_cell R a v) = None.
Proof.
  intros * Clear. unfold begin_cell. destruct (expression (at_cell a) v) as [[p fresh]|].
  - unfold take_tree. rewrite Clear. destruct fresh;exact Clear.
  - destruct v;try exact Clear.
    + destruct (Pos.eqb _ _);exact Clear.
    + destruct rows;exact Clear.
Qed.

(* A transfer changes the pending tree at a copy receipt, a move from
   a table owner, or a return of such a local. Keep the same routed prefix
   when checking each of the two operations visible in the event stream. *)
Definition no_handoff x es :=
  forall pre y e t w post, es = pre ++ e :: post -> runs x pre y ->
    stepP y = Some (e,(t,w)) ->
    copying (fst y) (snd y) = None /\
    match e with
    | ChangeCell false p v =>
        outgoing (moved (fst (fst y)) p v) = outgoing (fst (fst y))
    | _ => True
    end.

Lemma client_carries : forall pending first es last, without_gives first es last ->
  forall r site z, runs (r,(A.outside false site first,0)) es z ->
  no_handoff (r,(A.outside false site first,0)) es -> (forall v, In (BeginCell v) es -> pending = None) ->
  (snd (snd r) = None \/ exists E tau p k K own h, first = (E,(tau,H.PRunning (Peek p k) K own h))) ->
  outgoing (fst r) = pending -> outgoing (fst (fst z)) = pending /\
    (es <> [] \/ snd (snd r) = None -> snd (snd (fst z)) = None).
Proof.
  intros * Path. induction Path as [first|first e mid rest last Plain Tail IH];
    intros r site z Run Safe Born Start Empty.
  - inversion Run. split;[exact Empty|intros [Bad|Ok];[contradiction|exact Ok]].
  - inversion Run as [|? j [t w] fs ? One More];subst j fs.
    destruct (Safe [] _ _ _ _ _ eq_refl (Stay _ _ _ _) One) as [NoCopy Store].
    assert (Later : no_handoff (t,w) rest).
    { intros pre point0 ev u0 v0 post Split Reach Step.
      refine (Safe (e::pre) point0 ev u0 v0 post _ _ Step).
      - now rewrite Split.
      - econstructor;[exact One|exact Reach]. }
    destruct (transfers_excluded _ _ _ Plain) as [Skip Host].
    pose proof (unarmed_step _ _ _ _ _ _ _ Host One) as Eq. subst w.
    assert (Pick : select (fst r) (A.outside false site first,0) = Some (A.outside false site first,0)).
    { unfold select. cbn [calling A.outside]. now rewrite (proj1 (non_table_step_exact _ _ _ Host)). }
    assert (Idle : prepare r (A.outside false site first,0) = Some (fst r)).
    { unfold prepare. cbn [fst snd] in NoCopy. now rewrite NoCopy. }
    unfold stepP in One. rewrite Pick,Idle in One.
    destruct (P.stepP _) as [[ev v]|];[|discriminate]. injection One as -> <- ->.
    assert (Clear : next_return (snd (snd r)) (A.outside false site first,0) e = None /\
      returning_local (snd (snd r)) (A.outside false site first,0) e = None).
    { unfold next_return,returning_local. cbn [fst snd A.active A.outside]. rewrite Skip.
      destruct Start as [Clear|(E & tau & p & k & K & own & h & ->)].
      - rewrite Clear. destruct e;try (destruct o);try (split;reflexivity).
        all: destruct (snd (snd first));try (split;reflexivity);destruct c;split;reflexivity.
      - pose proof (proj2 (non_table_step_exact _ _ _ Host)) as Act.
        unfold B.stepP,B.advance,H.ppace,H.pstep,H.pperform in Act. cbn [fst snd] in Act.
        destruct (H.whole own p);[injection Act as <- _;split;reflexivity|].
        destruct (resolve _ own h p) as [l|];[destruct (spot_fetch h l)|];
          injection Act as <- _;split;reflexivity. }
    destruct Clear as [Next Done]. unfold finish_event in More,Later |- *. rewrite Done in More,Later.
    enough (Held : outgoing (client_event (fst r) first e) = pending).
    { destruct (IH _ site _ More Later (fun v InV => Born v (or_intror InV)) (or_introl Next) Held)
        as [Same Clear].
      split;[exact Same|intros _;exact (Clear (or_intror Next))]. }
    unfold client_event. destruct (snd (snd first));try exact Empty;destruct e;try exact Empty.
    all: try (rewrite (Born _ (or_introl eq_refl)) in Empty |- *;now apply begin_outgoing).
    all: destruct b;[exact Empty|exact (eq_trans Store Empty)].
Qed.

(* Releasing a Builder frame writes its counter, even when a returned
   Expression still owns the ordered table waiting for its caller. *)
Definition scalar_effect (e : event) :=
  match e with ChangeCell _ _ (VInt _ _) => True | _ => False end.

Lemma keeps_outgoing : forall pending first es last, without_gives first es last ->
  forall r site z, runs (r,(A.outside false site first,0)) es z ->
  Forall scalar_effect (effects es) -> (forall v, In (BeginCell v) es -> pending = None) ->
  (snd (snd r) = None \/ exists E tau p k K own h, first = (E,(tau,H.PRunning (Peek p k) K own h))) ->
  outgoing (fst r) = pending -> outgoing (fst (fst z)) = pending.
Proof.
  intros * Path r site z Run Safe Born Start Empty.
  refine (proj1 (client_carries _ _ _ _ Path r site z Run _ Born Start Empty)).
  intros pre [u v] e t w post Split Reach Step.
  unfold effects in Safe. rewrite Split,flat_map_app in Safe. apply Forall_app in Safe as [_ Safe].
  change (Forall scalar_effect (observed ask_event write_event e ++ effects post)) in Safe.
  apply Forall_app in Safe as [Now _]. split.
  - change (copying u v = None).
    destruct (copying u v) as [[[[[E src] p] x] ds]|] eqn:Copy;[|reflexivity].
    rewrite (proj1 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step)) in Now.
    inversion Now;contradiction.
  - destruct e;try exact I. destruct b;[exact I|].
    inversion Now as [|? ? Scalar _]. match type of Scalar with context [ChangeCell _ _ ?val] => destruct val;reflexivity || contradiction end.
Qed.

Lemma no_detach : forall first es last, without_gives first es last ->
  forall r site z, runs (r,(A.outside false site first,0)) es z -> effects es = [] ->
  (snd (snd r) = None \/ exists E tau p k K own h, first = (E,(tau,H.PRunning (Peek p k) K own h))) ->
  outgoing (fst r) = None -> outgoing (fst (fst z)) = None.
Proof.
  intros * Walk r site z Run Safe.
  refine (keeps_outgoing None _ _ _ Walk r site z Run _ (fun _ _ => eq_refl)).
  rewrite Safe. constructor.
Qed.

Lemma opened_after_scalars : forall i tau own h K k r site es z last val p clear,
  let c := Begin val k in
  let first := at_host i tau own h c K in
  let y := (r,(A.outside false site first,0)) in
  runs y es z -> without_gives first es last ->
  Forall scalar_effect (effects es) -> es <> [] ->
  NativeUnrTableStorage.expression (at_cell (next (client h))) val = Some (p,clear) ->
  outgoing (fst (fst z)) = None.
Proof.
  intros * Tail Path Quiet MoreCells Source.
  destruct es as [|e es];[contradiction|].
  inversion Path as [|? j mid fs ? No Rest];subst j fs.
  destruct (transfers_excluded _ _ _ No) as [_ Head].
  inversion Tail as [|? j [t w] fs ? Step More];subst j fs.
  pose proof (unarmed_step _ _ _ _ _ _ _ Head Step) as Eq. subst w.
  destruct r as [R old].
  assert (Pick : select R (snd y) = Some (snd y)) by reflexivity.
  assert (Idle : prepare (R,old) (snd y) = Some R) by (destruct old as [[[l x]|] mark];reflexivity).
  unfold y,stepP in Step. cbn [fst] in Step. cbn [snd y] in Pick,Idle.
  rewrite Pick,Idle in Step.
  destruct (P.stepP _) as [[ev v]|] eqn:One;[|discriminate].
  injection Step as Ev Data State. subst ev t v.
  assert (Event : e = BeginCell val).
  { unfold non_table_step in Head. cbn [at_table] in Head.
    injection Head as <- _. reflexivity. }
  subst e. refine (keeps_outgoing None _ _ _ Rest _ site _ More Quiet (fun _ _ => eq_refl) (or_introl eq_refl) _).
  change (outgoing (begin_cell R (next (client h)) val) = None).
  unfold begin_cell. rewrite Source.
  unfold take_tree. destruct (outgoing R) eqn:Clear;[reflexivity|destruct clear;exact Clear].
Qed.

Lemma opened_expression_consumed : forall i tau own h K k r site es z last val p clear,
  let c := Begin val k in
  let first := at_host i tau own h c K in
  let y := (r,(A.outside false site first,0)) in
  runs y es z -> without_gives first es last ->
  effects es = [] -> es <> [] ->
  NativeUnrTableStorage.expression (at_cell (next (client h))) val = Some (p,clear) ->
  outgoing (fst (fst z)) = None.
Proof.
  intros * Tail Path Quiet MoreCells Source.
  exact (opened_after_scalars _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail Path
    ltac:(rewrite Quiet;constructor) MoreCells Source).
Qed.

From CppL Require Import NativeUnrTableDonors NativeUnrTableAddressPath
  NativeUnrTableHeaderFrame NativeUnrTableLastCache.
From CppL Require NativeUnrTableCacheOrigin.

Definition installs_header d val :=
  match expression (at_cell d) val with
  | Some _ => True
  | None => match val with VObj _ _ | VMap _ _ _ [] => True | _ => False end
  end.

Lemma inserted_header : forall R d val p slot, In (p,slot) (headers (begin_cell R d val)) ->
  In (p,slot) (headers R) \/
    (root p = d /\ installs_header d val).
Proof.
  intros * Here.
  unfold installs_header. unfold begin_cell in Here. destruct (expression (at_cell d) val) as [[q clear]|] eqn:Is.
  - unfold take_tree in Here. destruct (outgoing R) as [t|];[|destruct clear];try (left;exact Here).
    all: destruct Here as [Eq|Old];[|now left];injection Eq as <- _;right;
      split;[exact (expression_root _ _ _ _ Is)|exact I].
  - destruct val;try (left;exact Here).
    + destruct (Pos.eqb _ _) eqn:Class in Here;[|now left].
      destruct Here as [Eq|[Eq|[Eq|[Eq|Old]]]];[| | | |now left].
      all: injection Eq as <- _;right;split;[reflexivity|exact I].
    + destruct rows;[|now left]. destruct Here as [Eq|Old];[|now left].
      injection Eq as <- _. right. split;[reflexivity|exact I].
Qed.

Lemma header_event : forall R p slot y e,
  In (p,slot) (headers (client_event R y e)) ->
  In (p,slot) (headers R) \/
    (root p = B.clock y /\ exists val, e = BeginCell val /\ installs_header (root p) val).
Proof.
  intros R p slot [E [tau raw]] e Here.
  unfold client_event in Here. cbn [snd] in Here.
  destruct raw;try (left;exact Here);destruct e;try (left;exact Here).
  all: try match type of Here with context [begin_cell _ _ ?v] =>
    destruct (inserted_header _ _ _ _ _ Here) as [Old|[Root Fits]];
    [now left|right;split;[exact Root|exists v;split;[reflexivity|now rewrite Root]]] end.
  all: try match type of Here with context [end_cell _ _] =>
    left;apply filter_In in Here;exact (proj1 Here) end.
  all: left;destruct b;[exact Here|exact (moved_headers _ _ _ _ Here)].
Qed.

Definition header_born p (v : P.point) e :=
  exists b s E tau K own h val k,
    A.active (fst v) = (b,AtClient s (E,(tau,H.PRunning (Begin val k) K own h))) /\
    root p = next (client h) /\ e = BeginCell val /\ installs_header (root p) val.

Lemma header_commit : forall R p slot v e w,
  P.stepP v = Some (e,w) ->
  In (p,slot) (headers (commit R v e w)) ->
  In (p,slot) (headers R) \/ header_born p v e.
Proof.
  intros R p slot [[[b [t y|E waiting ctx st|s a]] c rs u] n] e
    [[[b' [t' y'|E' waiting' ctx' st'|s' z]] c' rs' u'] m] Step Got;
    try (left;exact Got).
  destruct (off_table _ _ _ _ _ _ _ (loan_transition _ _ _ Step)) as [Off Move].
  assert (Use : In (p,slot) (headers R) \/ In (p,slot) (headers (client_event R a e))).
  { destruct b;[|right;exact Got]. destruct e;try (right;exact Got).
    destruct b;[right|left];exact Got. }
  destruct Use as [Old|Seen];[now left|].
  destruct (header_event _ _ _ _ _ Seen) as [Old|(Root & val & Eq & Kind)];[now left|].
  rewrite Eq in Move. pose proof (NativeUnrTableCacheOrigin.begin_step _ _ _ Move) as Began.
  destruct a as [E [tau [c0 K own h| | |]]];try (left;exact Seen);[|contradiction].
  destruct Began as [k ->]. right.
  exists b,s,E,tau,K,own,h,val,k. exact (conj eq_refl (conj Root (conj Eq Kind))).
Qed.

Lemma header_step : forall u v e t w p slot, stepP (u,v) = Some (e,(t,w)) ->
  In (p,slot) (headers (fst t)) -> In (p,slot) (headers (fst u)) \/ header_born p v e.
Proof.
  intros * Step Got. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. cbn [fst] in Got.
  rewrite <- (prepared_headers _ _ _ Do).
  unfold finish_event in Got. destruct (returning_local _ _ _) as [l|].
  - left. apply filter_In in Got. exact (moved_headers VMoved _ l _ (proj1 Got)).
  - destruct (header_commit _ _ _ _ _ _ One Got) as [Old|Decl];[now left|].
    right. unfold select in Pick. destruct (calling v) as [a|] eqn:Call;[|now injection Pick as ->].
    destruct (locate _ _) as [s|];[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & s' & c & rs & u' & _ & Here).
    destruct Decl as (old & sn & E & tau & K & own & h & val & k & Active & _).
    injection Active as _ _ Is. rewrite Is in Here. discriminate.
Qed.

Lemma header_created : forall i state u v e t w p slot, P.observes i v state -> stepP (u,v) = Some (e,(t,w)) ->
  In (p,slot) (headers (fst t)) ->
  In (p,slot) (headers (fst u)) \/
    (clock (u,v) = root p /\ root p < clock (t,w) /\ exists val, e = BeginCell val /\ installs_header (root p) val).
Proof.
  intros * View Step Hit.
  destruct (header_step _ _ _ _ _ _ _ Step Hit) as [Old|(b & s & E & tau & K & own & h & val & k & A0 & Root & Eq & Kind)].
  { now left. }
  destruct u as [R old],v as [[active c sent policy] m].
  cbn [fst A.active] in A0. subst active. right.
  split;[|split;[rewrite Root;exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)|now exists val]].
  destruct m as [|m].
  - unfold clock. cbn [snd]. rewrite <- (P.on_time _ _ _ View).
    assert (First : B.observes i (E,(tau,H.PRunning (Begin val k) K own h)) state).
    { destruct View as [Obs [Same _]]. rewrite <- Same. exact Obs. }
    pose proof (proj1 First) as Same. cbn [fst] in Same. subst E.
    rewrite (running_source _ _ _ _ _ _ _ First). exact (eq_sym Root).
  - destruct (P.pending_tick _ _ _ _ (proj2 View)) as (z & Tick & _). discriminate Tick.
Qed.

(* Each installed header has a unique clock-advancing declaration. Reuse
   that declaration to exclude moves of non-table temporaries. *)
Definition silent_slot i init n a :=
  exists prefix x val y,
    runs (initial i init) prefix x /\ List.length prefix <= n /\
    stepP x = Some (BeginCell val,y) /\ clock x = a /\ a < clock y /\
    ~ installs_header a val.

Lemma only_table_transfers : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall es x, runs (initial i init) es x -> List.length es <= n ->
  (forall p slot, In (p,slot) (headers (fst (fst x))) -> ~ silent_slot i init n (root p)) /\
  (forall E mem p k ds, copying (fst x) (snd x) = Some (E,mem,p,k,ds) ->
     exists a b tail, ds = Row a b :: tail).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  assert (Go : forall y es x, runs y es x -> forall pre,
    runs (initial i init) pre y -> List.length pre + List.length es <= n ->
    (forall p slot, In (p,slot) (headers (fst (fst y))) -> ~ silent_slot i init n (root p)) ->
    (forall E mem p k ds, copying (fst y) (snd y) = Some (E,mem,p,k,ds) ->
       exists a b tail, ds = Row a b :: tail) ->
    (forall p slot, In (p,slot) (headers (fst (fst x))) -> ~ silent_slot i init n (root p)) /\
    (forall E mem p k ds, copying (fst x) (snd x) = Some (E,mem,p,k,ds) ->
       exists a b tail, ds = Row a b :: tail)).
  { intros * Path. induction Path as [x|[u v] e [t w] fs z Step Tail IH];
      intros pre Beg Len Old Load;[now split|].
    cbn [List.length] in Len.
    refine (IH _ (one_more _ _ _ _ _ Beg Step) ltac:(rewrite length_app;cbn [List.length];lia) _ _).
    - intros p slot Hit.
      destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i)) (begun i init)
        (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
        (P.first _ _ _ Ow Fit)) as (pi & state & Past & View & _).
      destruct (header_created i state u v e t w p slot View Step Hit)
        as [Same|(Time & Later & val & Eq & Kind)];[exact (Old _ _ Same)|].
      intros (prefix & x & value & target & Start & Bound & One & Clock & Up & Not).
      destruct (same_advancing_step i init n Ready Ow Fit Earlier pre (u,v) prefix x Beg Start
        ltac:(lia) Bound e (t,w) (BeginCell value) target Step One (eq_trans Time (eq_sym Clock))
        ltac:(rewrite Time;exact Later) ltac:(rewrite Clock;exact Up)) as [_ Evt].
      rewrite Eq in Evt. injection Evt as ->. contradiction.
    - intros E mem p k ds Copy.
      destruct (before_copy NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
        pre u v e t w E mem p k ds ltac:(lia) Beg Step Copy) as ([|a rs] & _ & _ & Nonempty & ->).
      + contradiction.
      + repeat eexists. }
  intros es x Path Len.
  refine (Go _ _ _ Path [] (Stay _ _ _ _) Len _ _).
  - intros p slot Hit. contradiction.
  - intros;discriminate.
Qed.

Definition store_effect i init n (e : event) : Prop :=
  match e with
  | RequestAt _ _ [Append _ _] | ChangeCell true _ _ | ChangeCell false _ (VInt _ _) => True
  | ChangeCell false p VMoved => silent_slot i init n (root p)
  | _ => False
  end.

Lemma client_handoff : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix x es, runs (initial i init) prefix x ->
  List.length prefix + List.length es <= n ->
  Forall (store_effect i init n) (effects es) -> no_handoff x es.
Proof.
  intros * Ready Ow Fit Earlier Prior prefix x es Reach Bound Good pre [u v] e t w post Split Run Step.
  destruct (only_table_transfers _ _ _ Ready Ow Fit Earlier Prior _ _ (routed_join _ _ _ _ _ Reach Run)
    ltac:(rewrite Split,length_app in Bound;rewrite length_app;lia)) as [Headers Copies].
  unfold effects in Good. rewrite Split,flat_map_app in Good. apply Forall_app in Good as [_ Good].
  change (Forall (store_effect i init n) (observed ask_event write_event e ++ effects post)) in Good.
  apply Forall_app in Good as [Now _]. split.
  - change (copying u v = None).
    destruct (copying u v) as [[[[[E mem] p] k] ds]|] eqn:Copy;[|reflexivity].
    destruct (Copies _ _ _ _ _ Copy) as (a & b & tail & ->).
    rewrite (proj1 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step)) in Now.
    inversion Now;contradiction.
  - destruct e;try exact I. destruct b;[exact I|].
    inversion Now as [|? ? Clear _].
    match type of Clear with context [ChangeCell _ _ ?val] => destruct val;try reflexivity;try contradiction end.
    cbn [moved fst]. unfold vacate. destruct (addresses (fst u) (NativeCxxValue.member p F_terms)) as [slot|] eqn:Ref;[|reflexivity].
    unfold addresses in Ref.
    destruct (find (fun entry => same_place (fst entry) (NativeCxxValue.member p F_terms)) (headers (fst u))) as [[q cell]|] eqn:Found;[|discriminate].
    apply find_some in Found as [Member Match].
    unfold same_place in Match. apply andb_true_iff in Match as [Root _].
    apply Nat.eqb_eq in Root. cbn [fst] in Root. exfalso. apply (Headers _ _ Member). rewrite Root. exact Clear.
Qed.

Lemma fresh_non_table : forall i init n pre data site tau own h K v k,
  let start := at_host i tau own h (Begin v k) K in
  let x := (data,(A.outside false site start,0)) in
  runs (initial i init) pre x -> List.length pre <= n -> ~ installs_header (next (client h)) v ->
  silent_slot i init n (next (client h)).
Proof.
  intros * Reach Len Not.
  assert (Go : exists t w, stepP x = Some (BeginCell v,(t,w))).
  { unfold x. destruct data as [R [[[l u]|] mark]];do 2 eexists;reflexivity. }
  destruct Go as [t [w One]].
  exists pre,x,v,(t,w). split;[exact Reach|]. split;[exact Len|].
  split;[exact One|]. split;[change (next (client h) + 0 = next (client h));lia|].
  split;[|exact Not]. destruct data as [R old].
  exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ One).
Qed.

Lemma transfer_trace : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site tau own h cmd K M c gap target z,
  let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  client_at i first (tau,Running cmd K (State M c)) ->
  runs (initial i init) prefix x -> runs x gap z -> List.length prefix + List.length gap <= n ->
  @client_trace_in BeforeGive (actual i) (Running cmd K (State M c)) gap target -> live_client target ->
  Forall (store_effect i init n) (effects gap) ->
  outgoing (fst data) = None -> snd (snd data) = None ->
  outgoing (fst (fst z)) = None /\ snd (snd (fst z)) = None.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * At Beg Tail Length Steps Live Good Out Clear.
  destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
  destruct (replayed _ _ _ _ Steps Live tau own h Visible Tags) as (raw & Trace & _).
  destruct (client_carries None _ _ _ Trace data site z Tail
    (client_handoff _ _ _ Ready Ow Fit Earlier Prior _ _ _ Beg Length Good)
    (fun _ _ => eq_refl) (or_introl Clear) Out) as [Held End].
  exact (conj Held (End (or_intror Clear))).
Qed.

Definition scan_begin p count body ret :=
  Invoke 133 [RLoc p] (fun first =>
    Invoke 134 [RLoc p] (fun last => NativeUnrSource.turns_over 123 125 count first last body ret)).

Definition scan_item p g remaining (body : place -> prog control) ret :=
  let q := stamped g p in
  body (NativeUnrSource.row_at q 0) (turn_cont q 0 (S remaining) remaining body ret).

Definition one_begin p body ret :=
  Invoke 133 [RLoc p] (fun first =>
    Invoke 134 [RLoc p] (fun last => NativeUnrSource.turns_over 123 125 1 first last body ret)).

Definition one_item p g (body : place -> prog control) ret :=
  let q := stamped g p in
  body (NativeUnrSource.row_at q 0) (turn_cont q 0 1 0 body ret).

Lemma first_dereference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c p g T key val rs code ret dest,
  let q := stamped g p in let n := List.length rs in
  let cmd := NativeUnrSource.turns_over 123 125 (S n) (RVal (VIter q 0)) (RVal (VIter q (S n))) code ret in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T ((key,val)::rs) g (State M c) p ->
  exists pre y suffix out,
    let start := at_host i tau own h (scan_item p g n code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (scan_item p g n code ret) K (State M c)) /\
    read_transfer data (fst y) /\
    headers (fst (fst y)) = headers (fst data) /\ memory (space (fst (fst y))) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Map.
  set (resume := fun x => (match x with RLoc l => code l | _ => fault Control end)
    (turn_cont q 0 (S n) n code ret)).
  destruct (cursor_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e rest tau own h K M c
    p g T ((key,val)::rs) 0 123 resume dest Cut Beg Tail End Source Map (Nat.lt_0_succ _) (or_introl eq_refl))
    as (fs & y & post & out & Flow & Parts & Head & More & Returned & Seen & Transfer & Headers & Blocks).
  exists (prefix ++ fs),y,post,out. split;[exact Flow|]. split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Head)|]. split;[exact More|].
  exact (conj Returned (conj Seen (conj Transfer (conj Headers Blocks)))).
Qed.

Lemma first_body : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K M c p g T key val rs code ret rho held mem cmd J,
  let n := List.length rs in let first := at_host i tau own h (scan_begin p (S n) code ret) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e :: rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T ((key,val)::rs) g (State M c) p -> outside_vector p ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (scan_item p g n code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (scan_item p g n code ret) K (State M c)) /\
    read_transfer (fst entry) (fst y) /\
    headers (fst (fst y)) = headers (fst (fst entry)) /\
    memory (space (fst (fst y))) = memory (space (fst (fst entry))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map Outside.
  set (q := stamped g p).
  set (k := fun it => Invoke 134 [RLoc p] (fun last => NativeUnrSource.turns_over 123 125 (S n) it last code ret)).
  set (read := NativeUnrSource.turns_over 123 125 (S n) (RVal (VIter q 0)) (RVal (VIter q (S n))) code ret).
  destruct (range_in_run i init es z Ready Ow Fit Earlier Prior prefix entry e rest tau own h K p k
    M c T _ g read rho held mem cmd J Cut Beg Tail Here End Source Map Outside
    ltac:(eexists;split;reflexivity))
    as [[Done _]|(pre & [r state] & suffix & saved & site & _ & Flow & Length & Start & Path & Back & At & [Carried _] & Hdr & Mem & Test)].
  { now left. }
  cbn [snd] in Back. subst state.
  destruct suffix as [|j post].
  - specialize (Test eq_refl).
    pose proof (map_row _ _ _ _ _ 0 key val Map eq_refl) as Hit.
    change (fetch M (NativeUnrSource.row_at q 0) = Some (VPair key val)) in Hit.
    assert (Obs : observed_receiver (State M c) read = Some (table_location p)).
    { change (match fetch M (NativeUnrSource.row_at q 0) with
      | Some _ => Some (table_location p) | None => None end = Some (table_location p)). now rewrite Hit. }
    unfold reads_again in Test. rewrite Obs in Test.
    unfold outside_vector in Outside. cbn [target table_location NativeCxxValue.path] in Test.
    change (match NativeCxxValue.path p with PIdx _ :: _ => false | _ => same_place p p && true end = false) in Test.
    rewrite NativeKernelCells.same_place_refl in Test.
    destruct (NativeCxxValue.path p) as [|[] more];try discriminate;contradiction.
  - assert (View : src own saved = State M c).
    { destruct At as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
    destruct (first_dereference i init es z Ready Ow Fit Earlier Prior pre r site j post tau own saved K
      M c p g T key val rs code ret dest Length Start Path End View Map)
      as (before & y & later & out & Read & Cut' & Beg' & Path' & Return & Seen & [Moved Idle] & Headers & Blocks).
    right. exists before,y,later,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow Read)|].
    split;[exact Cut'|]. split;[exact Beg'|]. split;[exact Path'|].
    split;[exact Return|]. split;[exact Seen|]. split.
    + split;[exact (eq_trans Moved Carried)|exact Idle].
    + exact (conj (eq_trans Headers Hdr) (eq_trans Blocks Mem)).
Qed.

Lemma one_dereference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c p g T key val code ret dest,
  let q := stamped g p in
  let cmd := NativeUnrSource.turns_over 123 125 1 (RVal (VIter q 0)) (RVal (VIter q 1)) code ret in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T [(key,val)] g (State M c) p ->
  exists pre y suffix out,
    let start := at_host i tau own h (one_item p g code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (one_item p g code ret) K (State M c)) /\
    headers (fst (fst y)) = headers (fst data) /\ memory (space (fst (fst y))) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End View Map.
  destruct (first_dereference i init es z Ready Ow Fit Earlier Prior prefix data site e rest tau own h K
    M c p g T key val [] code ret dest Cut Beg Tail End View Map)
    as (pre & y & later & out & Flow & Eq & Before & After & State & Live & _ & Frame).
  exists pre,y,later,out. exact (conj Flow (conj Eq (conj Before (conj After (conj State (conj Live Frame)))))).
Qed.

Lemma one_body : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K M c p g T key val code ret rho held mem cmd J,
  let first := at_host i tau own h (one_begin p code ret) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e :: rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T [(key,val)] g (State M c) p -> outside_vector p ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (one_item p g code ret) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (one_item p g code ret) K (State M c)) /\
    headers (fst (fst y)) = headers (fst (fst entry)) /\
    memory (space (fst (fst y))) = memory (space (fst (fst entry))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End View Map Outside.
  destruct (first_body i init es z Ready Ow Fit Earlier Prior prefix entry e rest tau own h K
    M c p g T key val [] code ret rho held mem cmd J Cut Beg Tail Here End View Map Outside)
    as [Done|(pre & y & later & out & saved & Flow & Eq & Before & After & State & Live & _ & Frame)];[now left|].
  right. exists pre,y,later,out,saved. exact (conj Flow (conj Eq (conj Before (conj After (conj State (conj Live Frame)))))).
Qed.

Definition constraint_memory M d y rows x :=
  let n := S (S d) in let f := S (S n) in
  building f y (factor_memory n y (held_sub d rows x M)) 0 [] 0.
Definition constraint_stack a d ret K :=
  let n := S (S d) in let f := S (S n) in let q := difference_at d in
  scale_stack f (constrain_after a q n) (result_stack n ret K).

Definition lower_memory M d w s := constraint_memory M d (Semantics.min_int w s).
Definition lower_stack a p ty d ret K :=
  constraint_stack a d (lower_entry a p ty d) (result_stack d ret K).
Definition lower_start d :=
  let f := S (S (S (S d))) in let q := difference_at d in
  one_begin (terms_member q) (finish_body f q) (finish_ret f q).

Lemma constrain_scan_entries : forall E P n a q ps x y ret K g,
  let j := S (S n) in let c := S (S j) in
  let L := building j y (factor_memory n y P) 0 [] 0 in
  let F := scale_stack j (constrain_after a q n) (result_stack n ret K) in
  fetch P q = Some (enc_expression ps x) -> fits_wide y ->
  fetch (factor_memory n y P) q = Some (enc_expression ps x) ->
  map_at T_terms (enc_terms ps) g (State L c) (terms_member q) ->
  direct_recording E [] (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) K (State P n))
    (Running (scan_begin (terms_member q) (List.length (enc_terms ps)) (finish_body j q) (finish_ret j q)) F (State L c)).
Proof.
  intros * Read Safe Here Map.
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (constrain_entries E P n a q ps x (RVal (V_wide y)) (KI 128) y ret K Read eq_refl Safe) _).
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (finish_entries E (factor_memory n y P) j q ps x (RVal (V_wide y)) (KI 128) y
      (constrain_after a q n) (result_stack n ret K)
      Here eq_refl Safe) _).
  destruct range_marks as (Mark & _ & First & Past & Star & Next).
  unfold finish_range,scale_terms,NativeUnrSource.range_from. rewrite Mark,First,Past,Star,Next.
  cbn [sequel load]. eapply (seen_pass_load ask_event write_event);
    [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma constrain_scan_rows : forall E P n a q ps x y ret K g,
  let j := S (S n) in let c := S (S j) in
  let L := building j y (factor_memory n y P) 0 [] 0 in
  let F := scale_stack j (constrain_after a q n) (result_stack n ret K) in
  fetch P q = Some (enc_expression ps x) -> fits_wide y ->
  fetch (factor_memory n y P) q = Some (enc_expression ps x) ->
  map_at T_terms (enc_terms ps) g (State L c) (terms_member q) ->
  recording E [] (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) K (State P n))
    (Running (scan_begin (terms_member q) (List.length (enc_terms ps)) (finish_body j q) (finish_ret j q)) F (State L c)).
Proof. intros * Read Safe Here Map.
  exact (recorded_client _ _ _ _ (constrain_scan_entries E P n a q ps x y ret K g Read Safe Here Map)). Qed.

Lemma constrain_scan : forall E P n a q ix v x y ret K g,
  let ps := [(ix,v)] in
  let j := S (S n) in let c := S (S j) in
  let L := building j y (factor_memory n y P) 0 [] 0 in
  let F := scale_stack j (constrain_after a q n) (result_stack n ret K) in
  fetch P q = Some (enc_expression ps x) -> fits_wide y ->
  fetch (factor_memory n y P) q = Some (enc_expression ps x) ->
  map_at T_terms (enc_terms ps) g (State L c) (terms_member q) ->
  recording E [] (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) K (State P n))
    (Running (one_begin (terms_member q) (finish_body j q) (finish_ret j q)) F (State L c)).
Proof. intros. exact (constrain_scan_rows E P n a q ps x y ret K g H H0 H1 H2). Qed.

Definition lower_start_for d ps :=
  let f := S (S (S (S d))) in let q := difference_at d in
  scan_begin (terms_member q) (List.length (enc_terms ps)) (finish_body f q) (finish_ret f q).

(* Both a bound and a comparison first bind the returned difference,
   then constrain the same payload. Keep the actual caller stack and margin. *)
Lemma moved_scan_with : forall (keep : bool) E M d a y ps x code entry ret K,
  let q := difference_at d in
  let L := constraint_memory M d y ps x in let F := constraint_stack a d ret K in
  let c := S (S (S (S (S (S d))))) in
  fits_wide y -> @following (if keep then BeforeGive else ClientOnly) event ask_event write_event E [] (Running code entry (State M d))
    (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) K (State (held_sub d ps x M) (S (S d)))) ->
  @following (if keep then BeforeGive else ClientOnly) event ask_event write_event E [] (Running code entry (State M d))
    (Running (lower_start_for d ps) F (State L c)) /\
  map_at T_terms (enc_terms ps) 0 (State L c) (terms_member q).
Proof.
  intros * Safe Enter.
  set (n := S (S d)). set (j := S (S n)).
  set (P := held_sub d ps x M).
  assert (Read : fetch P q = Some (enc_expression ps x)).
  { unfold P,held_sub,fetch,q,difference_at. cbn [root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Here : fetch (factor_memory n y P) q = Some (enc_expression ps x)).
  { unfold factor_memory. rewrite NativeCxxLogic.fetch_there by (change (d <> n);unfold n;lia).
    exact Read. }
  assert (Map : map_at T_terms (enc_terms ps) 0 (State L c) (terms_member q)).
  { exists (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression ps x)).
    split;[|split;[now right|reflexivity]].
    change (root (terms_member q)) with d. change L with (building j y (factor_memory n y P) 0 [] 0). cbn [memory].
    unfold building,factor_memory,P,held_sub.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold j,n;lia).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  split;[|exact Map].
  refine (seen_passage_join ask_event write_event E [] _ _ [] _ Enter _).
  destruct keep;[|exact (constrain_scan_rows E P n a q ps x y ret K 0 Read Safe Here Map)].
  exact (constrain_scan_entries E P n a q ps x y ret K 0 Read Safe Here Map).
Qed.

Lemma moved_scan : forall E M d a y ps x code entry ret K,
  let q := difference_at d in
  let L := constraint_memory M d y ps x in let F := constraint_stack a d ret K in
  let c := S (S (S (S (S (S d))))) in
  fits_wide y -> recording E [] (Running code entry (State M d))
    (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) K (State (held_sub d ps x M) (S (S d)))) ->
  recording E [] (Running code entry (State M d))
    (Running (lower_start_for d ps) F (State L c)) /\
  map_at T_terms (enc_terms ps) 0 (State L c) (terms_member q).
Proof. exact (moved_scan_with false). Qed.

Lemma lower_scan_rows : forall E M d a p ty w s ps x ret K fields,
  let q := difference_at d in
  let L := lower_memory M d w s ps x in let F := lower_stack a p ty d ret K in
  let c := S (S (S (S (S (S d))))) in
  NativeCxxLogic.below d M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  recording E [] (Running (below_entry a p ty (successful ps x)) (Caller ret::K) (State M d))
    (Running (lower_start_for d ps) F (State L c)) /\
  map_at T_terms (enc_terms ps) 0 (State L c) (terms_member q).
Proof.
  intros * Low Get Ty Width.
  destruct (moved_scan_with true E M d a (Semantics.min_int w s) ps x _ _ (lower_entry a p ty d) (result_stack d ret K)
    ltac:(pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width);unfold fits_wide;lia)
    (lower_entries E M d a p ty w s ps x ret K fields Low Get Ty Width)) as [Steps Map].
  exact (conj (recorded_client _ _ _ _ Steps) Map).
Qed.

Lemma lower_scan : forall E M d a p ty w s ix v x ret K fields,
  let ps := [(ix,v)] in let q := difference_at d in
  let L := lower_memory M d w s ps x in let F := lower_stack a p ty d ret K in
  let c := S (S (S (S (S (S d))))) in
  NativeCxxLogic.below d M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  recording E [] (Running (below_entry a p ty (successful ps x)) (Caller ret::K) (State M d))
    (Running (lower_start d) F (State L c)) /\
  map_at T_terms (enc_terms ps) 0 (State L c) (terms_member q).
Proof. intros. exact (lower_scan_rows E M d a p ty w s ps x ret K fields H H0 H1 H2). Qed.

(* A returned expression lends the tree that was physically moved out of
   its source. Its first reader can be inside an expected payload. *)
Lemma returned_rows : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre D pending site tau own h K val k events live cmd J T rs g p clear t,
  let first := at_host i tau own h (Begin val k) K in
  let last := at_host i tau own live cmd J in
  let x := ((D,pending),(A.outside false site first,0)) in
  forall data,
  let z := (data,(A.outside false site last,0)) in
  List.length pre + List.length events <= n ->
  runs (initial i init) pre x -> runs x events z ->
  walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
  effects events = [] -> at_table last = true -> outgoing D = Some t ->
  expression (at_cell (next (client h))) val = Some (p,clear) ->
  root p = next (client h) -> map_at T rs g (src own live) p ->
  addresses (fst data) p = Some (next (space D)) /\ table_in (memory (space (fst data))) (next (space D)) 0 t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Prefix Tail Walk Quiet Table Moved Placed Root Map.
  destruct events as [|e events].
  { inversion Walk;subst. discriminate Table. }
  inversion Walk as [|? j mid fs ? Head Rest];subst j fs.
  inversion Tail as [|? j [u w] fs ? Step More];subst j fs.
  pose proof (unarmed_step _ _ _ _ _ _ _ Head Step) as Eq. subst w.
  pose proof (one_more _ _ _ _ _ Prefix Step) as Run.
  cbn [List.length] in Len.
  refine (placed_rows NativeUnrTableCacheTag.launched_cache i init n Ready Ow Fit Earlier Prior
    pre D pending false site first [] (turn (actual i)) 0 (actual i) tau val k K own h clear
    e u _ events z p t Len Prefix Moved Placed Step More _).
  right. exists site,mid,last. split;[reflexivity|]. split;[exact Rest|].
  refine (unchanged_field _ _ _ p Rest _ (u,(A.outside false site mid,0)) site z eq_refl More _).
  - assert (Passive : effects events = []) by (destruct e;exact Quiet || discriminate).
    now rewrite Passive.
  - destruct Map as (obj & Read & _).
    refine (live_terms _ _ _ Ready Ow Fit Earlier _ _ _ _ site mid (root p) false site
      (turn (actual i)) tau own live cmd J obj 0 Run More _ eq_refl Rest eq_refl _ _).
    + rewrite length_app;cbn [List.length];lia.
    + rewrite Root. exact (declaration_time D pending false site first [] (turn (actual i)) 0
        (actual i) tau val k K own h e u _ Step).
    + exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read).
Qed.

Definition lower_item d :=
  let f := S (S (S (S d))) in let q := difference_at d in
  one_item (terms_member q) 0 (finish_body f q) (finish_ret f q).

Definition keeps_terms M R U := forall a g ps v,
  lookup a M = Some (Cell g (enc_expression ps v)) ->
  stored_terms R a ps -> stored_terms U a ps.

Definition lower_read origin i init es z M d a p ty w s ix v x tau own ret K t R :=
  let F := lower_stack a p ty d ret K in
  let L := lower_memory M d w s [(ix,v)] x in
  let c := S (S (S (S (S (S d))))) in
  exists pre y suffix site h slot,
    let start := at_host i tau own h (lower_item d) F in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site start,0) /\
    client_at i start (tau,Running (lower_item d) F (State L c)) /\
    addresses (fst (fst y)) (terms_member (difference_at d)) = Some slot /\
    table_in (memory (space (fst (fst y)))) slot 0 t /\
    (true = true -> outgoing (fst (fst y)) = None) /\ snd (snd (fst y)) = None /\ keeps_terms M R (fst (fst y)).

Definition lower_item_for d more :=
  let f := S (S (S (S d))) in let q := difference_at d in
  scan_item (terms_member q) 0 (List.length (enc_terms more)) (finish_body f q) (finish_ret f q).

Definition scan_next d ps :=
  match ps with
  | [] => finish_ret (S (S (S (S d)))) (difference_at d) CNext
  | _::more => lower_item_for d more
  end.

Definition constraint_read_at (keep : bool) origin i init es z M d a margin ps x tau own ret K t R :=
  let F := constraint_stack a d ret K in
  let L := constraint_memory M d margin ps x in
  let c := S (S (S (S (S (S d))))) in
  exists pre y suffix site h slot,
    let start := at_host i tau own h (scan_next d ps) F in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site start,0) /\
    client_at i start (tau,Running (scan_next d ps) F (State L c)) /\
    addresses (fst (fst y)) (terms_member (difference_at d)) = Some slot /\
    table_in (memory (space (fst (fst y)))) slot 0 t /\
    (keep = true -> outgoing (fst (fst y)) = None) /\ snd (snd (fst y)) = None /\ keeps_terms M R (fst (fst y)).

Definition constraint_read_from (keep : bool) origin i init es z M d a margin ix v more x tau own ret K t R :=
  constraint_read_at keep origin i init es z M d a margin ((ix,v)::more) x tau own ret K t R.

Definition lower_read_from origin i init es z M d a p ty w s ix v more x tau own ret K :=
  constraint_read_from true origin i init es z M d a (Semantics.min_int w s) ix v more x tau own
    (lower_entry a p ty d) (result_stack d ret K).

Lemma constraint_entries_in_run : forall (keep : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix D pending site post tau own h M d a margin ps x code entry ret K t rho held mem cmd J,
  let first := at_host i tau own h code entry in
  let y := ((D,pending),(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code entry (State M d)) ->
  outgoing D = Some t -> rows t = enc_terms ps ->
  (exists k, code = Begin (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression ps x)) k) ->
  fits_wide margin -> @following (if keep then BeforeGive else ClientOnly) event ask_event write_event (actual i) [] (Running code entry (State M d))
    (Running (Invoke 459 (argument_code a (difference_at d) (RVal (V_wide margin))) ret) K
      (State (held_sub d ps x M) (S (S d)))) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  constraint_read_at keep prefix i init es z M d a margin ps x tau own ret K t D.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Moved Rows Binding Safe Enter.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (moved_scan_with keep (actual i) M d a margin ps x code entry ret K Safe Enter) as [Text Map].
  destruct (Text (turn (actual i))) as (gap & Steps & Cost).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  set (F := constraint_stack a d ret K). set (L := constraint_memory M d margin ps x).
  set (c := S (S (S (S (S (S d)))))).
  set (l := terms_member (difference_at d)).
  pose proof Steps as Direct.
  assert (Client : @client_trace_in ClientOnly (actual i) (Running code entry (State M d)) gap
      (Running (lower_start_for d ps) F (State L c))).
  { destruct keep;[exact (before_give_client _ _ _ _ Steps)|exact Steps]. }
  clear Steps. rename Client into Steps.
  destruct (traced_client i tau own h code entry M d gap (lower_start_for d ps) F L c At Steps)
    as (live & Walk & Seen).
  destruct (client_prefix _ _ _ Walk (D,pending) site post z dest Tail End)
    as (now & rest & Parts & More & Remaining).
  set (last := at_host i tau own live (lower_start_for d ps) F).
  set (pt := (now,(A.outside false site last,0))).
  assert (Len : es = (prefix ++ gap) ++ rest) by now rewrite Cut,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg More) as Start.
  assert (View : src own live = State L c).
  { destruct Seen as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
  assert (Base : next (client h) = d).
  { rewrite <- (NativeUnrBufferHost.view_next own h).
    change (next (src own h) = d). rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    reflexivity. }
  destruct Binding as [k Form].
  assert (Attached : addresses (fst now) l = Some (next (space D)) /\
    table_in (memory (space (fst now))) (next (space D)) 0 t).
  { unfold y,first in Beg,More. unfold first in Walk.
    rewrite Form in Beg,More,Walk.
    refine (returned_rows _ _ _ Ready Ow Fit Earlier Prior prefix D pending site tau own h
      entry _ k gap live (lower_start_for d ps) F T_terms (enc_terms ps) 0 l (match ps with [] => true | _ => false end) t now
      _ Beg More Walk Cost eq_refl Moved _ _ _).
    - rewrite Len,!length_app. lia.
    - rewrite Base. destruct ps;reflexivity.
    - rewrite Base. destruct ps;reflexivity.
    - rewrite View. exact Map. }
  destruct Attached as [Addr Stored].
  assert (Consumed : keep = true -> outgoing (fst now) = None).
  { intros ->. destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
    destruct (replayed _ _ _ _ Direct I tau own h Visible Tags) as (raw & Trace & _).
    unfold y,first in More. rewrite Form in More,Trace.
    refine (opened_expression_consumed i tau own h entry k (D,pending) site gap pt _ _
      l (match ps with [] => true | _ => false end) More Trace Cost _ _).
    - intros Bad. subst gap. assert (Same : first = last) by now inversion Walk.
      assert (A : at_table last = true) by reflexivity.
      assert (B : at_table first = false) by (unfold first;rewrite Form;reflexivity).
      rewrite Same in B. discriminate.
    - rewrite Base. destruct ps;reflexivity. }
  destruct rest as [|e rest].
  - assert (Eq : pt = z) by now inversion Remaining.
    assert (Same : Some dest = Some last) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,last in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,lower_start_for,scan_begin. rewrite View. intros.
    refine (AtQuery _ _ _ _ T_terms (enc_terms ps) 0 l 133 t (next (space D)) 0 _
      Addr (or_intror (or_introl eq_refl)) _ Map Stored).
    rewrite <- Rows. apply NativeUnrTableInsert.rows_cells.
  - set (q := difference_at d). set (j := S (S (S (S d)))).
    assert (Scan : row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
      exists pre u suffix out saved,
        let start := at_host i tau own saved (scan_next d ps) F in
        only_reads i init (prefix ++ gap) pre /\
        es = pre ++ suffix /\ runs (initial i init) pre u /\ runs u suffix z /\
        snd u = (A.outside false out start,0) /\ client_at i start (tau,Running (scan_next d ps) F (State L c)) /\
        read_transfer (fst pt) (fst u) /\
        headers (fst (fst u)) = headers (fst (fst pt)) /\
        memory (space (fst (fst u))) = memory (space (fst (fst pt)))).
    { destruct ps as [|[ix v] more].
      - destruct (range_in_run i init es z Ready Ow Fit Earlier Prior (prefix ++ gap) pt e rest tau own live F
          l (fun first => Invoke 134 [RLoc l] (fun last =>
            NativeUnrSource.turns_over 123 125 0 first last (finish_body j q) (finish_ret j q)))
          L c T_terms [] 0 (finish_ret j q CNext) rho held mem cmd J
          Len Start Remaining eq_refl End View Map I ltac:(eexists;split;reflexivity))
          as [[Done _]|(before & u & suffix & saved & out & _ & Flow & Split & Before & Keep & Here & Live &
            Transfer & Headers & Blocks & _)].
        + now left.
        + right. exists before,u,suffix,out,saved.
          exact (conj Flow (conj Split (conj Before (conj Keep (conj Here (conj Live
            (conj Transfer (conj Headers Blocks)))))))).
      - exact (first_body i init es z Ready Ow Fit Earlier Prior (prefix ++ gap) pt e rest tau own live F
          L c l 0 T_terms (V_index ix) (V_wide v) (enc_terms more) (finish_body j q) (finish_ret j q)
          rho held mem cmd J Len Start Remaining eq_refl End View Map I). }
    destruct Scan as [Done|(before & u & suffix & out & saved & Flow & Split & Before & Keep & Here & Live & [Carry Clear] & Headers & Blocks)].
    { now left. }
    right. exists before,u,suffix,out,saved,(next (space D)).
    split;[exact (through_join _ _ _ _ _ _
      (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk) Flow)|].
    split;[exact Split|]. split;[exact Before|]. split;[exact Keep|].
    split;[exact Here|]. split;[exact Live|].
    split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|].
    split;[intro Yes;exact (eq_trans Carry (Consumed Yes))|]. split;[now rewrite Clear|].
    intros f g other v0 Read (slot & tag & tree & Ref & Table & Values).
    assert (Found : lookup f L = Some (Cell g (enc_expression other v0))).
    { pose proof (Low _ _ Read) as Early.
      unfold L,constraint_memory,building,factor_memory,held_sub.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
    assert (Length : List.length prefix + List.length gap <= List.length es)
      by (rewrite Len,!length_app;lia).
    destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
      prefix (D,pending) site gap pt tau own h code entry M d live (lower_start_for d ps) F L c
      Beg More Length eq_refl At Seen Steps Walk f _ _ _ _ slot tag tree Read Found Ref Table)
      as [Location StoredAt].
    exists slot,tag,tree. split;[unfold addresses;now rewrite Headers|].
    split;[now rewrite Blocks|exact Values].
Qed.

Lemma constraint_rows_in_run : forall (keep : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix D pending site post tau own h M d a margin ix v more x code entry ret K t rho held mem cmd J,
  let ps := ((ix,v)::more) in
  let first := at_host i tau own h code entry in
  let y := ((D,pending),(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code entry (State M d)) ->
  outgoing D = Some t -> rows t = enc_terms ps ->
  (exists k, code = Begin (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression ps x)) k) ->
  fits_wide margin -> @following (if keep then BeforeGive else ClientOnly) event ask_event write_event (actual i) [] (Running code entry (State M d))
    (Running (Invoke 459 (argument_code a (difference_at d) (RVal (V_wide margin))) ret) K
      (State (held_sub d ps x M) (S (S d)))) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  constraint_read_from keep prefix i init es z M d a margin ix v more x tau own ret K t D.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *.
  exact (constraint_entries_in_run keep i init es z Ready Ow Fit Earlier Prior prefix D pending site post tau own h
    M d a margin ps x code entry ret K t rho held mem cmd J).
Qed.

Lemma lower_rows_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix D pending site post tau own h M d a p ty w s ix v more x ret K t rho held mem cmd J,
  let ps := ((ix,v)::more) in let code := below_entry a p ty (successful ps x) in
  let first := at_host i tau own h code (Caller ret :: K) in
  let y := ((D,pending),(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code (Caller ret :: K) (State M d)) ->
  outgoing D = Some t -> rows t = enc_terms ps ->
  (exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  lower_read_from prefix i init es z M d a p ty w s ix v more x tau own ret K t D.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Moved Rows [fields Get] Ty Width.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  refine (constraint_rows_in_run true i init es z Ready Ow Fit Earlier Prior prefix D pending site post tau own h
    M d a (Semantics.min_int w s) ix v more x code (Caller ret :: K) (lower_entry a p ty d)
    (result_stack d ret K) t rho held mem cmd J Cut Beg Tail End At Moved Rows _ _
    (lower_entries (actual i) M d a p ty w s ps x ret K fields Low Get Ty Width)).
  - unfold code. eexists. reflexivity.
  - pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width). unfold fits_wide;lia.
Qed.

Lemma lower_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix D pending site post tau own h M d a p ty w s ix v x ret K t rho held mem cmd J,
  let ps := [(ix,v)] in let code := below_entry a p ty (successful ps x) in
  let first := at_host i tau own h code (Caller ret :: K) in
  let y := ((D,pending),(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code (Caller ret :: K) (State M d)) ->
  outgoing D = Some t -> rows t = enc_terms ps ->
  (exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  lower_read prefix i init es z M d a p ty w s ix v x tau own ret K t D.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Moved Rows Get Ty Width.
  exact (lower_rows_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix D pending site post tau own h
    M d a p ty w s ix v [] x ret K t rho held mem cmd J Cut Beg Tail End At Moved Rows Get Ty Width).
Qed.

From CppL Require Import NativeUnrTablePathStep.

Lemma returned_preserving : forall (keep : bool) i init es z prefix data site post tau own h cmd K M c prior ret J u result cost dest,
  let first := response_point (actual i) tau own h cmd K prior 0 in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,ends cmd K (State M c) prior) ->
  passage (actual i) cost (ends cmd K (State M c) prior) (ends ret J u result) ->
  (forall v w, prior = Normal v -> result = Normal w -> keep = true ->
    exists writes, direct_recording (actual i) writes
      (ends cmd K (State M c) prior) (ends ret J u result) /\
      Forall (store_effect i init (List.length es)) writes) ->
  exists pre y suffix out saved,
    let back := response_point (actual i) tau own saved ret J result 0 in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ client_at i back (tau,ends ret J u result) /\
    (forall first last, prior = Normal first -> result = Normal last -> keep = true ->
       ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
       receivers_before i init (List.length es) ->
       outgoing (fst data) = None -> snd (snd data) = None ->
       outgoing (fst (fst y)) = None /\ snd (snd (fst y)) = None) /\
    (forall first last, prior = Normal first -> result = Normal last ->
       ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
       receivers_before i init (List.length es) ->
       forall f g old ps v, lookup f M = Some (Cell g old) ->
       lookup f (memory u) = Some (Cell g (enc_expression ps v)) ->
       stored_terms (fst data) f ps -> stored_terms (fst (fst y)) f ps).
Proof.
  intros * Cut Beg Tail End At Text Effects.
  assert (Base : through_call i (tau,ends cmd K (State M c) prior) (table_reply i (turn (actual i))) []
                        (tau,ends cmd K (State M c) prior)).
  { apply keep_course;[constructor|destruct prior;intros [Lost|Lost];discriminate]. }
  assert (Path : exists events saved,
    let target := response_point (actual i) tau own saved ret J result 0 in
    walk NativeUnrBufferEndpoint.point event non_table_step first events target /\
    client_at i target (tau,ends ret J u result) /\
    (forall x y, prior = Normal x -> result = Normal y ->
      @client_trace_in ClientOnly (actual i) (ends cmd K (State M c) prior) events (ends ret J u result) /\
      (keep = true ->
       @client_trace_in BeforeGive (actual i) (ends cmd K (State M c) prior) events (ends ret J u result) /\
       Forall (store_effect i init (List.length es)) (effects events)))).
  { destruct prior as [v|err],result as [w|ex].
    { destruct u as [N d].
      destruct keep.
      { destruct (Effects v w eq_refl eq_refl eq_refl) as (writes & Detail & Good).
        destruct (Detail (turn (actual i))) as (evs & Steps & Price).
        replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
          by (generalize (actual i);intros [];reflexivity).
        pose proof (before_give_client _ _ _ _ Steps) as Client.
        destruct (traced_client i tau own h (cmd v) K M c evs (ret w) J N d At Client)
          as (saved & Walk & Done).
        exists evs,saved. split;[exact Walk|]. split;[exact Done|].
        intros. split;[exact Client|]. intros _. split;[exact Steps|]. unfold effects. now rewrite Price. }
      destruct (Text (turn (actual i))) as (evs & Steps & _).
      replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
        by (generalize (actual i);intros [];reflexivity).
      destruct (traced_client i tau own h (cmd v) K M c evs (ret w) J N d At Steps)
        as (saved & Walk & Done).
      exists evs,saved. split;[exact Walk|]. split;[exact Done|intros;split;[exact Steps|discriminate]]. }
    all: destruct (response_progress i _ [] (turn (actual i)) tau own h cmd K M c _ ret J u _ cost
      Base At Text)
      as (qs & events & saved & _ & _ & Walk & _ & Done);
      exists events,saved;split;[exact Walk|];split;[exact Done|intros;discriminate]. }
  destruct Path as (events & saved & Walk & Done & Run).
  destruct (client_prefix _ _ _ Walk data site post z dest Tail End)
    as (now & rest & Parts & More & Remaining).
  exists (prefix ++ events),(now,(A.outside false site (response_point (actual i) tau own saved ret J result 0),0)),
    rest,site,saved. split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)|].
  split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg More)|]. split;[exact Remaining|]. split;[reflexivity|].
  split;[exact Done|].
  assert (Len : List.length prefix + List.length events <= List.length es) by (rewrite Cut,Parts,!length_app;lia).
  split.
  { intros v w First Last Hold Ready Ow Fit Earlier Prior.
    destruct (proj2 (Run v w First Last) Hold) as [Direct Good].
    subst prior result. destruct u as [N d].
    exact (transfer_trace _ _ _ Ready Ow Fit Earlier Prior prefix data site tau own h (cmd v) K M c
      events (Running (ret w) J (State N d)) _ At Beg More Len Direct I Good). }
  intros v w First Last Ready Ow Fit Earlier Prior f g old ps value Read Found
    (slot & tag & t & Addr & Stored & Rows).
  specialize (Run v w First Last) as [Steps _]. subst prior result. destruct u as [N d].
  destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
    prefix data site events (now,(A.outside false site (at_host i tau own saved (ret w) J),0))
    tau own h (cmd v) K M c saved (ret w) J N d
    Beg More Len eq_refl At Done Steps Walk f g old ps value slot tag t Read Found Addr Stored)
    as [Location Table].
  exists slot,tag,t. exact (conj Location (conj Table Rows)).
Qed.

Lemma returned_in_run : forall i init es z prefix data site post tau own h cmd K M c prior ret J u result cost dest,
  let first := response_point (actual i) tau own h cmd K prior 0 in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,ends cmd K (State M c) prior) ->
  passage (actual i) cost (ends cmd K (State M c) prior) (ends ret J u result) ->
  exists pre y suffix out saved,
    let back := response_point (actual i) tau own saved ret J result 0 in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ client_at i back (tau,ends ret J u result) /\
    (forall first last, prior = Normal first -> result = Normal last ->
       ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
       receivers_before i init (List.length es) ->
       forall f g old ps v, lookup f M = Some (Cell g old) ->
       lookup f (memory u) = Some (Cell g (enc_expression ps v)) ->
       stored_terms (fst data) f ps -> stored_terms (fst (fst y)) f ps).
Proof.
  intros * Cut Beg Tail End At Text.
  destruct (returned_preserving false i init es z prefix data site post tau own h cmd K M c prior ret J u
    result cost dest Cut Beg Tail End At Text ltac:(intros;discriminate))
    as (pre & y & suffix & out & saved & Flow & Eq & Before & After & Here & Done & _ & Frame).
  exists pre,y,suffix,out,saved. exact (conj Flow (conj Eq (conj Before (conj After (conj Here (conj Done Frame)))))).
Qed.

Lemma finish_rows_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M j q y ret g ps x slot tag t rho held mem cmd J,
  let p := terms_member q in let r := stamped g p in let n := List.length (enc_terms ps) in
  let F := scale_stack j ret K in let code := finish_body j q in let back := finish_ret j q in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below j M -> fetch M q = Some (enc_expression ps x) ->
  map_at T_terms (enc_terms ps) g (State M j) p -> rows t = enc_terms ps ->
  rows_fit ps -> fits_wide x -> fits_wide y ->
  forall todo done ix v index ver rs c prefix data site post h,
  let L := building j y M ver rs 0 in let rem := List.length (enc_terms todo) in
  let start := code (NativeUnrSource.row_at r index) (turn_cont r index n rem code back) in
  let first := at_host i tau own h start F in let u := (data,(A.outside false site first,0)) in
  let plan := snd (finish_plan (actual i) c rs ((ix,v)::todo) (x+y)) in
  ps = done ++ (ix,v)::todo -> List.length done = index ->
  es = prefix ++ post -> runs (initial i init) prefix u -> runs u post z ->
  client_at i first (tau,Running start F (State L c)) ->
  addresses (fst data) p = Some slot -> table_in (memory (space (fst data))) slot tag t ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre w suffix out saved,
    let target := response_point (actual i) tau own saved ret K (snd plan) 0 in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends ret K (State M (fst plan)) (snd plan)) /\
    (forall answer, snd plan = Normal answer -> NativeCxxInteger.in_kind (KI 128) (x+y) = true ->
       outgoing (fst data) = None -> snd (snd data) = None ->
       outgoing (fst (fst w)) = None /\ snd (snd (fst w)) = None) /\
    (forall answer, snd plan = Normal answer -> keeps_terms M (fst data) (fst (fst w))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Get Map Rows Valid X Y.
  unfold rows_fit in Valid. apply every_forall in Valid.
  assert (Size : n = List.length ps) by (unfold n,enc_terms;now rewrite length_map).
  fix IH 1.
  intros todo done ix v index ver rs c prefix data site post h L rem start first u plan
    Split Count Cut Beg Tail At Addr Input.
  assert (Row : nth_error ps index = Some (ix,v)).
  { rewrite Split, <- Count, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (proj1 (Forall_forall _ _) Valid _ (nth_error_In _ _ Row)) as [Ix V].
  assert (Bound : index < n).
  { rewrite Size,Split,length_app. cbn [List.length]. lia. }
  pose proof (map_under_constraint j y M p _ g ver rs c Low Map) as Source.
  set (donor := NativeUnrSource.row_at r index).
  set (cont := turn_cont r index n rem code back).
  pose proof (map_row _ _ _ _ _ index _ _ Source (NativeKernelLinear.nth_terms _ _ _ Row)) as Pair.
  pose proof (finish_actions (actual i) M c j q ver rs y donor ix v cont ret K Pair Ix V) as Text.
  unfold plan. cbn [finish_plan].
  destruct (pair_error (actual i) c rs v) as [err|] eqn:Decision.
  - right. destruct (returned_in_run i init es z prefix data site post tau own h (fun _ => start) F L c
      (Normal (RVal VUnit)) ret K (State M (S c)) (Thrown err) _ dest Cut Beg Tail End At (recording_cost _ _ _ _ (recorded_client _ _ _ _ Text)))
      as (pre & z0 & suffix & returned & saved & Flow & Eq & Before & After & Here & Done & _).
    exists pre,z0,suffix,returned,saved. split;[exact Flow|]. split;[exact Eq|]. split;[exact Before|]. split;[exact After|].
    split;[exact Here|]. split;[exact Done|split;intros;discriminate].
  - set (N := building j y M (advance_when v ver) (store_pair rs ix v) 0).
    set (f := advance_when v c).
    destruct (Text (turn (actual i))) as (gap & Direct & Cost).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Direct
      by (generalize (actual i);intros [];reflexivity).
    pose proof (before_give_client _ _ _ _ Direct) as Steps.
    destruct (traced_client i tau own h start F L c gap (cont CNext) F N f At Steps)
      as (live & Walk & AtNext).
    destruct (client_prefix _ _ _ Walk data site post z dest Tail End)
      as (now & rest & Parts & More & Remaining).
    set (last := at_host i tau own live (cont CNext) F).
    set (pt := (now,(A.outside false site last,0))).
    assert (Len : es = (prefix ++ gap) ++ rest) by now rewrite Cut,Parts,app_assoc.
    pose proof (routed_join _ _ _ _ _ Beg More) as Start.
    assert (Quiet : only_reads i init prefix (prefix ++ gap))
      by exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk).
    assert (View : src own live = State N f).
    { destruct AtNext as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
    pose proof (map_under_constraint j y M p _ g (advance_when v ver) (store_pair rs ix v) f Low Map) as Stored.
    assert (Length : List.length prefix + List.length gap <= List.length es)
      by (rewrite Len,!length_app;lia).
    assert (Passed : addresses (fst now) p = Some slot /\ table_in (memory (space (fst now))) slot tag t).
    {
      destruct Map as (obj & Read & _).
      pose proof (Low _ _ Read) as Early.
      assert (Old : root p < clock u).
      { change (root p < next (client h) + 0). rewrite <- (NativeUnrBufferHost.view_next own h).
        change (root p < next (src own h) + 0).
        rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At). cbn [next]. pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
        pose proof (Small _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) as Later. lia. }
      assert (Fetch : fetch (memory (src own live)) (at_cell (root p)) = Some obj).
      { rewrite View. cbn [memory]. unfold N,building,factor_memory.
        do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
        exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read). }
      pose proof (live_terms _ _ _ Ready Ow Fit Earlier prefix u gap pt site first (root p) false site
        (turn (actual i)) tau own live (cont CNext) F obj 0 Beg More Length eq_refl Walk eq_refl Old Fetch) as Frame.
      assert (Safe : client_suffix p u gap).
      { exists site,first,last. split;[reflexivity|]. split;[exact Walk|].
        refine (unchanged_field _ _ _ p Walk _ u site pt eq_refl More Frame).
        unfold effects. rewrite Cost. unfold pair_events.
        destruct (Z.eqb v 0);[reflexivity|]. destruct (serve (actual i) c 0 (add_pair rs));[reflexivity|].
        cbn [existsb NativeUnrTableBuilder.affects terms_member NativeCxxValue.member at_cell root].
        rewrite (proj2 (Nat.eqb_neq (root p) (S j)) ltac:(lia)). reflexivity. }
      destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
        _ _ _ Ready Ow Fit Earlier Prior u gap pt More prefix p slot tag t Length Beg
        (client_table_frame _ _ _ Ready Ow Fit Earlier u gap pt More _ p slot Beg Length Old Safe)
        Addr Input) as (Location & Table & _).
      exact (conj Location Table). }
    destruct Passed as [Location Table].
    destruct (table_cursor _ _ _ _ Ready Ow Fit Earlier Prior (prefix ++ gap) now site rest tau own live F N f
      p g ps slot tag t index 125 (fun it => NativeUnrSource.turns_over 123 125 rem it (RVal (VIter r n)) code back)
      rho held mem cmd J Len Start Remaining End AtNext Stored Location Table Rows Bound (or_intror eq_refl))
      as [Known|(pre & before & suffix & out & Cursor & Eq & Before & After & Seen & Transfer & Headers & Blocks)];[now left|].
    assert (Pass : outgoing (fst data) = None -> snd (snd data) = None ->
      outgoing (fst before) = None /\ snd (snd before) = None).
    { intros Clear Free.
      assert (Events : Forall (store_effect i init (List.length es)) (effects gap)).
      { unfold effects. rewrite Cost. unfold pair_events.
        destruct (Z.eqb v 0);[constructor|]. destruct (serve (actual i) c 0 (add_pair rs));repeat constructor. }
      destruct (transfer_trace _ _ _ Ready Ow Fit Earlier Prior prefix data site tau own h start F L c
        gap (Running (cont CNext) F (State N f)) pt At Beg More Length Direct I Events Clear Free)
        as [Clean _].
      split;[rewrite (proj1 Transfer);exact Clean|now rewrite (proj2 Transfer)]. }
    assert (Carry : keeps_terms M (fst data) (fst before)).
    { intros a stamp other value Read (pos & vt & tree & Ref & Owned & Values).
      pose proof (Low _ _ Read) as Early.
      assert (Prev : lookup a L = Some (Cell stamp (enc_expression other value))).
      { unfold L,building,factor_memory. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
      assert (Later : lookup a N = Some (Cell stamp (enc_expression other value))).
      { unfold N,building,factor_memory. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
      destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
        prefix data site gap pt tau own h start F L c live (cont CNext) F N f
        Beg More Length eq_refl At AtNext Steps Walk a stamp _ other value pos vt tree Prev Later Ref Owned)
        as [Located StoredAt].
      exists pos,vt,tree. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Values]. }
    rewrite (eq_refl : NativeUnrTableIterators.iterator_reply 125 (stamped g p) index = RVal (VIter r (S index))) in Before,After,Seen.
    destruct todo as [|[key val] more].
    + assert (Last : S index = n).
      { rewrite Size,Split,length_app. cbn [List.length]. lia. }
      rewrite Last in Before,After,Seen.
      pose proof (proj2 (proj2 (range_stop r index n rem code back (RVal VUnit)))) as Stop.
      rewrite Stop in Before,After,Seen.
      assert (Const : fetch N (constant_field q) = Some (V_wide x)).
      { pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide x) Get eq_refl) as Read.
        pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Early.
        change (root (constant_field q) < j) in Early.
        unfold N,building,factor_memory. rewrite !NativeCxxLogic.fetch_there by lia. exact Read. }
      right. destruct (returned_preserving (NativeCxxInteger.in_kind (KI 128) (x+y)) i init es z pre before out suffix
        tau own live (fun _ => back CNext) F N f (Normal (RVal VUnit)) ret K (State M (finish_clock (actual i) f (x+y)))
        (closing_finish (actual i) f (store_pair rs ix v) (x+y)) _ dest Eq Before After End Seen
        (end_finish _ _ _ _ _ _ _ _ _ _ _ (running_below _ _ _ _ _ _ _ _ Seen) Const X Y)
        ltac:(intros arg reply _ _ FitSum;
          pose proof (finish_events (actual i) M f j q (advance_when v ver) (store_pair rs ix v)
            x y ret K (running_below _ _ _ _ _ _ _ _ Seen) Const X Y) as Events;
          rewrite FitSum in Events;eexists;split;[exact Events|repeat constructor]))
        as (past & endpt & rest0 & returned & saved & Flow & Cut0 & Beg0 & Tail0 & Place & Done & ClearEnd & Frame).
      exists past,endpt,rest0,returned,saved.
      split;[exact (through_join _ _ _ _ _ _ Quiet (through_join _ _ _ _ _ _ Cursor Flow))|].
      split;[exact Cut0|]. split;[exact Beg0|]. split;[exact Tail0|].
      split;[exact Place|]. split;[exact Done|].
      split.
      { intros answer Ok Sum Clear Free. destruct (Pass Clear Free) as [Clean Mark].
        exact (ClearEnd _ answer eq_refl Ok Sum Ready Ow Fit Earlier Prior Clean Mark). }
      intros answer Ok a stamp other value Read Held.
      pose proof (Low _ _ Read) as Early.
      assert (Later : lookup a N = Some (Cell stamp (enc_expression other value))).
      { unfold N,building,factor_memory. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
      exact (Frame _ _ eq_refl Ok Ready Ow Fit Earlier Prior a stamp _ other value Later Read (Carry _ _ _ _ Read Held)).
    + assert (Next : S index < n).
      { rewrite Size,Split,length_app. cbn [List.length]. lia. }
      set (restlen := List.length (enc_terms more)).
      set (resume := fun x => (match x with RLoc l => code l | _ => fault Control end)
        (turn_cont r (S index) n restlen code back)).
      assert (Again : NativeUnrSource.turns_over 123 125 rem (RVal (VIter r (S index))) (RVal (VIter r n))
          code back = Invoke 123 [RVal (VIter r (S index))] resume).
      { change rem with (S restlen). cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot].
        rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Next)). reflexivity. }
      rewrite Again in Before,After,Seen.
      destruct (table_cursor _ _ _ _ Ready Ow Fit Earlier Prior pre before out suffix tau own live F N f
        p g ps slot tag t (S index) 123 resume rho held mem cmd J Eq Before After End Seen Stored
        ltac:(unfold addresses;now rewrite Headers) ltac:(now rewrite Blocks) Rows Next (or_introl eq_refl))
        as [Known|(pre0 & now0 & suffix0 & out0 & Read0 & Eq0 & Before0 & After0 & Seen0 & Transfer0 & Head0 & Blocks0)];[now left|].
      destruct (IH more (done ++ [(ix,v)]) key val (S index) (advance_when v ver) (store_pair rs ix v)
        f pre0 now0 out0 suffix0 live ltac:(now rewrite <- app_assoc) ltac:(rewrite length_app;cbn;lia)
        Eq0 Before0 After0 Seen0 ltac:(unfold addresses;now rewrite Head0,Headers) ltac:(now rewrite Blocks0,Blocks))
        as [Known|(past & endpt & rest0 & returned & saved & Flow & Cut0 & Beg0 & Tail0 & Place & Done & ClearEnd & Frame)].
      { now left. }
      right. exists past,endpt,rest0,returned,saved.
      split;[exact (through_join _ _ _ _ _ _ Quiet (through_join _ _ _ _ _ _ Cursor
        (through_join _ _ _ _ _ _ Read0 Flow)))|]. split;[exact Cut0|]. split;[exact Beg0|]. split;[exact Tail0|].
      split;[exact Place|]. split;[exact Done|].
      split.
      { intros answer Ok Sum Clear Free. destruct (Pass Clear Free) as [Clean Mark].
        apply (ClearEnd answer Ok Sum);[rewrite (proj1 Transfer0);exact Clean|now rewrite (proj2 Transfer0)]. }
      intros answer Ok a stamp other value Read Held.
      destruct (Carry _ _ _ _ Read Held) as (pos & vt & tree & Ref & Owned & Values).
      refine (Frame _ Ok a stamp other value Read _).
      exists pos,vt,tree. split;[unfold addresses;now rewrite Head0|]. split;[now rewrite Blocks0|exact Values].
Qed.

Lemma finish_item_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M j q y ret g ix v x slot tag t rho held mem cmd J,
  let ps := [(ix,v)] in let p := terms_member q in
  let L := building j y M 0 [] 0 in let c := S (S j) in
  let F := scale_stack j ret K in let code := finish_body j q in let back := finish_ret j q in
  let start := one_item p g code back in let first := at_host i tau own h start F in
  let u := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  let plan := snd (finish_plan (actual i) c [] ps (x+y)) in
  es = prefix ++ post -> runs (initial i init) prefix u -> runs u post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running start F (State L c)) ->
  NativeCxxLogic.below j M -> fetch M q = Some (enc_expression ps x) ->
  map_at T_terms (enc_terms ps) g (State M j) p ->
  addresses (fst data) p = Some slot -> table_in (memory (space (fst data))) slot tag t ->
  rows t = enc_terms ps -> fits_index ix -> fits_wide v -> fits_wide x -> fits_wide y ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre w suffix out saved,
    let target := response_point (actual i) tau own saved ret K (snd plan) 0 in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends ret K (State M (fst plan)) (snd plan)) /\
    (forall answer, snd plan = Normal answer -> NativeCxxInteger.in_kind (KI 128) (x+y) = true ->
       outgoing (fst data) = None -> snd (snd data) = None ->
       outgoing (fst (fst w)) = None /\ snd (snd (fst w)) = None) /\
    (forall answer, snd plan = Normal answer -> keeps_terms M (fst data) (fst (fst w))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Low Get Map Addr Input Rows Ix V X Y.
  exact (finish_rows_in_run _ _ _ _ Ready Ow Fit Earlier Prior tau own K M j q y ret g ps x
    slot tag t rho held mem cmd J End Low Get Map Rows (conj (conj Ix V) I) X Y
    [] [] ix v 0 0 [] c prefix data site post h eq_refl eq_refl Cut Beg Tail At Addr Input).
Qed.
Definition finish_response (clear : Prop) origin i init es z a q n y M ps x tau own ret K input R :=
  let c := S (S (S (S n))) in let data := factor_memory n y M in
  let plan := snd (finish_plan (actual i) c [] ps (x+y)) in
  let F := result_stack n ret K in let k := constrain_after a q n in
  exists pre w suffix out saved,
    let target := response_point (actual i) tau own saved k F (snd plan) 0 in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends k F (State data (fst plan)) (snd plan)) /\
    (forall answer, snd plan = Normal answer -> NativeCxxInteger.in_kind (KI 128) (x+y) = true -> clear ->
       outgoing (fst (fst w)) = None /\ snd (snd (fst w)) = None) /\
    (forall answer, snd plan = Normal answer -> keeps_terms input R (fst (fst w))).

Lemma constraint_finish_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin L d tau own a y ret K t R ix v more x rho held mem cmd J,
  let ps := (ix,v)::more in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d L ->
  fits_wide y -> rows t = enc_terms ps -> rows_fit ps -> fits_wide x ->
  constraint_read_from true origin i init es z L d a y ix v more x tau own ret K t R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finish_response True origin i init es z a (difference_at d) (S (S d)) y
    (held_sub d ps x L) ps x tau own ret K L R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Safe Rows Valid X
    (pre & [data state] & suffix & site & h & slot & Flow & Cut & Beg & Tail & Here & At & Addr & Stored & Clear & Idle & Preserved).
  cbn [snd] in Here. subst state.
  set (q := difference_at d). set (n := S (S d)). set (j := S (S n)).
  set (M := factor_memory n y (held_sub d ps x L)).
  assert (Bound : NativeCxxLogic.below j M).
  { unfold M,factor_memory,held_sub. apply NativeCxxLogic.below_cons;[|unfold j;lia].
    apply NativeCxxLogic.below_cons;[|unfold j,n;lia].
    exact (NativeCxxLogic.below_later d j L Low ltac:(unfold j,n;lia)). }
  assert (Get : fetch M q = Some (enc_expression ps x)).
  { unfold M,factor_memory. rewrite NativeCxxLogic.fetch_there by (change (d <> n);unfold n;lia).
    unfold held_sub,fetch,q,difference_at. cbn [root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Map : map_at T_terms (enc_terms ps) 0 (State M j) (terms_member q)).
  { exists (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression ps x)).
    split;[|split;[now right|reflexivity]]. change (root (terms_member q)) with d.
    cbn [memory]. unfold M,factor_memory,held_sub.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold n;lia). apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (finish_rows_in_run i init es z Ready Ow Fit Earlier Prior tau own
    (result_stack n ret K) M j q y (constrain_after a q n)
    0 ps x slot 0 t rho held mem cmd J End Bound Get Map Rows Valid X Safe
    more [] ix v 0 0 [] (S (S j)) pre data site suffix h eq_refl eq_refl Cut Beg Tail At Addr Stored)
    as [Done|(prefix & w0 & rest & out & saved & Scan & Eq & Before & After & Place & Done & ClearEnd & Keep)].
  - now left.
  - right. exists prefix,w0,rest,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow Scan)|].
    split;[exact Eq|]. split;[exact Before|].
    split;[exact After|]. split;[exact Place|]. split;[exact Done|].
    split;[intros answer Ok Sum _;exact (ClearEnd answer Ok Sum (Clear eq_refl) Idle)|].
    intros answer OK f g other value Read Held.
    refine (Keep answer OK f g other value _ (Preserved _ _ _ _ Read Held)).
    pose proof (Low _ _ Read) as Early.
    unfold M,factor_memory,held_sub. rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold n;lia). exact Read.
Qed.

Lemma constraint_finish_all : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin L d tau own a y ret K t R ps x rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d L ->
  fits_wide y -> rows t = enc_terms ps -> rows_fit ps -> fits_wide x ->
  constraint_read_at true origin i init es z L d a y ps x tau own ret K t R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finish_response True origin i init es z a (difference_at d) (S (S d)) y
    (held_sub d ps x L) ps x tau own ret K L R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Safe Rows Valid X Read.
  destruct ps as [|[ix v] more].
  2: { exact (constraint_finish_rows _ _ _ _ Ready Ow Fit Earlier Prior origin L d tau own a y ret K t R
         ix v more x rho held mem cmd J End Low Safe Rows Valid X Read). }
  destruct Read as
    (pre & [data state] & suffix & site & h & slot & Flow & Cut & Beg & Tail & Here & At & Addr & Stored & Clear & Idle & Preserved).
  cbn [snd] in Here. subst state.
  set (q := difference_at d). set (n := S (S d)). set (j := S (S n)). set (f := S (S j)).
  set (M := factor_memory n y (held_sub d [] x L)).
  set (N := building j y M 0 [] 0).
  set (resume := constrain_after a q n). set (J' := result_stack n ret K).
  set (F := scale_stack j resume J').
  assert (Get : fetch M q = Some (enc_expression [] x)).
  { unfold M,factor_memory. rewrite NativeCxxLogic.fetch_there by (change (d <> n);unfold n;lia).
    unfold held_sub,fetch,q,difference_at. cbn [root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Const : fetch N (constant_field q) = Some (V_wide x)).
  { pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide x) Get eq_refl) as Found.
    assert (Root : root (constant_field q) = d) by reflexivity.
    unfold N,building,factor_memory. rewrite !NativeCxxLogic.fetch_there by (unfold j,n;lia). exact Found. }
  right. destruct (returned_preserving (NativeCxxInteger.in_kind (KI 128) (x+y)) i init es z pre data site suffix
    tau own h (fun _ => finish_ret j q CNext) F N f (Normal (RVal VUnit)) resume J'
    (State M (finish_clock (actual i) f (x+y))) (closing_finish (actual i) f [] (x+y)) _ dest
    Cut Beg Tail End At (end_finish (actual i) M f j q 0 [] x y resume J' (running_below _ _ _ _ _ _ _ _ At)
      Const X Safe)
    ltac:(intros arg reply _ _ FitSum;
      pose proof (finish_events (actual i) M f j q 0 [] x y resume J'
        (running_below _ _ _ _ _ _ _ _ At) Const X Safe) as Events;
      rewrite FitSum in Events;eexists;split;[exact Events|repeat constructor]))
    as (past & endpt & rest & out & saved & Scan & Eq & Before & After & Place & Done & ClearEnd & Frame).
  exists past,endpt,rest,out,saved.
  split;[exact (through_join _ _ _ _ _ _ Flow Scan)|].
  split;[exact Eq|]. split;[exact Before|]. split;[exact After|].
  split;[exact Place|]. split;[exact Done|].
  split;[intros answer Ok Sum _;exact (ClearEnd _ answer eq_refl Ok Sum Ready Ow Fit Earlier Prior (Clear eq_refl) Idle)|].
  intros answer Ok addr stamp other value Found Held.
  pose proof (Low _ _ Found) as Early.
  refine (Frame _ _ eq_refl Ok Ready Ow Fit Earlier Prior addr stamp _ other value _ _
    (Preserved _ _ _ _ Found Held)).
  - unfold N,building,M,factor_memory,held_sub. rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold j,n;lia). exact Found.
  - cbn [memory]. unfold M,factor_memory,held_sub. rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold n;lia). exact Found.
Qed.

Lemma lower_finish_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin L d tau own a p ty w s ret K t R ix v more x rho held mem cmd J,
  let ps := (ix,v)::more in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d L ->
  NativeKernelLinear.machine_width w -> rows t = enc_terms ps -> rows_fit ps -> fits_wide x ->
  lower_read_from origin i init es z L d a p ty w s ix v more x tau own ret K t R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finish_response True origin i init es z a (difference_at d) (S (S d)) (Semantics.min_int w s)
    (held_sub d ps x L) ps x tau own (lower_entry a p ty d) (result_stack d ret K) L R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Width Rows Valid X Read.
  refine (constraint_finish_rows i init es z Ready Ow Fit Earlier Prior origin L d tau own a
    (Semantics.min_int w s) (lower_entry a p ty d) (result_stack d ret K)
    t R ix v more x rho held mem cmd J End Low _ Rows Valid X Read).
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width). unfold fits_wide;lia.
Qed.

Lemma lower_finish : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin L d tau own a p ty w s ret K t R rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d L ->
  NativeKernelLinear.machine_width w -> rows t = enc_terms negative_terms ->
  lower_read origin i init es z L d a p ty w s 0 (-1) 0 tau own ret K t R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finish_response True origin i init es z a (difference_at d) (S (S d)) (Semantics.min_int w s)
    (held_sub d negative_terms 0 L) negative_terms 0 tau own (lower_entry a p ty d) (result_stack d ret K) L R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Width Rows.
  refine (lower_finish_rows _ _ _ _ Ready Ow Fit Earlier Prior origin L d tau own a p ty w s ret K t R
    0 (-1)%Z [] 0%Z rho held mem cmd J End Low Width Rows _ _).
  - split;[split;[unfold fits_index;cbn;lia|cbn [snd];unfold fits_wide;lia]|exact I].
  - unfold fits_wide;lia.
Qed.
From CppL Require Import NativeUnrTableRegistrationBound.
From CppL Require NativeUnrTableCheckSum.

From CppL Require Import NativeKernelSourceDispatch.
From CppL Require NativeUnrBufferReview NativeUnrBufferClosures NativeUnrBufferStack
  NativeUnrBufferJoin NativeUnrBufferHandlers NativeUnrBufferUnwind NativeUnrBufferAgreement
  NativeUnrTableClientCalls NativeUnrTableStack NativeUnrTableBuilderFrame NativeUnrTableCacheOrigin.

Section UnwindingCalls.
Import NativeUnrBufferReview.
Local Abbreviation table_call := NativeUnrTableRouting.calling.
(* The suspended cleanup may itself have arbitrary local calls. Only
   after its return is the original exception back on the caller stack. *)
Local Abbreviation helper_frames := (@NativeUnrBufferClosures.in_frames
  NativeUnrBufferReview.unobserved NativeUnrBufferReview.ClientRegion).
Local Abbreviation cleanup_body ex K := (NativeUnrTableStack.suspend
  (fun _ => Cleaned) (Unwinding ex :: K)).

Inductive storage_cleanup : config -> Prop :=
| UnwindStorage : forall ex K s, storage_failure ex = true ->
    storage_cleanup (Unwound ex K s)
| InvokeCleanup : forall ex last K s, storage_failure ex = true ->
    NativeUnrBufferStack.cleanup_call last ->
    storage_cleanup (Running last (Unwinding ex :: K) s)
| InCleanup : forall ex K x, storage_failure ex = true -> helper_frames x ->
    storage_cleanup (cleanup_body ex K x)
| CleanupStopped : forall o, storage_cleanup (Stopped o).

Lemma cleanup_outside_table : forall x, storage_cleanup x ->
  match x with Running c _ _ => calls_table c = false | _ => True end.
Proof.
  intros x H. destruct H as [|ex last K s Fail (j & p & [->| ->] & ->)|ex K x Fail Local|];
    try exact I; try reflexivity.
  destruct x as [c J s| |[]];try exact I;try reflexivity.
  destruct c;try reflexivity.
  pose proof (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Local) as Client.
  destruct (NativeUnrTableClientCalls.helper_entry _ [] [] Client) as [[_ Free] _].
  change (table_member i = false). unfold table_member. now rewrite Free.
Qed.

Lemma cleanup_step_closed : forall i G sigma x E pick ev y,
  owed i -> NativeUnrBufferJoin.led i G (sigma,x) ->
  storage_cleanup x ->
  NativeUnrMachine.step E (NativeUnrHost.entered captured) (NativeUnrHost.opened captured)
    pick x = Some (ev,y) -> storage_cleanup y.
Proof.
  intros * Ow Run H Step.
  destruct H as [ex K s Fail|ex last K s Fail Code|ex K x Fail Local|o];[| | |discriminate].
  - destruct (@NativeUnrBufferClosures.frames_from NativeUnrBufferReview.with_exits
      NativeUnrBufferReview.with_closures i Ow (NativeUnrBufferReview.include_all _ _)
      (@NativeUnrBufferClosures.entry_reviewed NativeUnrBufferReview.with_exits)
      G _ Run) as [g [Stack _]].
    destruct K as [|f K];[injection Step as _ <-;constructor|].
    pose proof (NativeUnrBufferHandlers.saved_exit _ _ (proj1 Stack)) as Frame.
    destruct f as [a|h| |last| | |];unfold NativeUnrMachine.step,NativeUnrMachine.unwind in Step.
    + destruct (NativeCxxMachine.release a s);unfold NativeUnrMachine.wrong in Step;
        inversion Step;subst;[now apply UnwindStorage|constructor].
    + rewrite (Frame ex Fail) in Step. injection Step as _ <-. now apply UnwindStorage.
    + injection Step as _ <-. constructor.
    + injection Step as _ <-. exact (InvokeCleanup _ _ _ _ Fail Frame).
    + injection Step as _ <-. constructor.
    + injection Step as _ <-. now apply UnwindStorage.
    + injection Step as _ <-. now apply UnwindStorage.
  - destruct Code as (j & p & Kind & ->). injection Step as _ <-.
    destruct s as [M n].
    refine (InCleanup ex K (Running (NativeUnrHost.entered captured j [RLoc p]) []
      (State M n)) Fail _).
    apply NativeUnrTableClientCalls.helper_start.
    + destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) as (g & (_ & _ & Bound & _) & _).
      intros a cell Get. exact (Bound a (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get))).
    + destruct Kind as [->| ->].
      * rewrite NativeUnrBufferUnwind.death_return. exact I.
      * exact (proj2 (NativeUnrTableClientCalls.helper_entry 25 [RLoc p] [] ltac:(vm_compute;reflexivity))).
  - destruct (NativeUnrMachine.progress E (NativeUnrHost.entered captured)
      (NativeUnrHost.opened captured) pick x) as [[o ->]|(e & next & One)].
    + destruct o;try discriminate Step;injection Step as _ <-;[now apply UnwindStorage|constructor].
    + rewrite (NativeUnrTableStack.suspended_step _ _ _ _ _ _ _ _ _ One) in Step.
      injection Step as _ <-. apply InCleanup;[exact Fail|].
      exact (@NativeUnrBufferClosures.in_frames_step NativeUnrBufferReview.unobserved
        NativeUnrBufferReview.ClientRegion _ _ _ _ _ Local
        (NativeUnrTableClientCalls.helper_body _ Local) One).
Qed.

Lemma cleanup_course : forall i pi d fs z,
  course drawing reply event count (stepping i) pi d fs z ->
  forall G, owed i -> NativeUnrBufferJoin.led i G d ->
  storage_cleanup (snd d) -> storage_cleanup (snd z).
Proof.
  intros * Path. induction Path as [d|[sigma x] ev y fs z Step Tail IH];intros G Ow Run Clean;[exact Clean|].
  apply (IH _ Ow (NativeUnrBufferJoin.LedNext i _ _ _ _ _ Run Step)).
  unfold on,stepping,pace in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[e v]|] eqn:One;[|discriminate].
  injection Step as <- <-. exact (cleanup_step_closed _ _ _ _ _ _ _ _ Ow Run Clean One).
Qed.

Lemma no_storage_before_table : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre y suffix z out tau own h K u ex dest,
  let target := (actual i,(tau,NativeUnrBufferHost.PUnwound ex K own h)) in
  List.length pre + List.length suffix <= n -> runs (initial i init) pre y ->
  runs y suffix z -> snd y = (A.outside false out target,0) ->
  client_at i target (tau,Unwound ex K u) ->
  table_call (snd z) = Some dest -> NativeCxxLogic.only_allocation ex -> False.
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Beg Tail Here (Raw & Track & _) Call Fail.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (NativeUnrTablePosted.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Eq : d = (tau,Unwound ex K u)).
  { rewrite Here in View. exact (NativeUnrTableBuilderFrame.single_view i (A.outside false out target,0) d
      (tau,Unwound ex K u) eq_refl eq_refl View
      (conj eq_refl (conj Ow (conj Fit (conj Raw Track))))). }
  subst d.
  destruct (NativeUnrTableCacheOrigin.source_interval i init n Ready Earlier
    y suffix z Tail pre pi _ Beg Len Past View) as (theta & events & last & _ & Path & Seen).
  destruct Track as (G & Run & _).
  pose proof (cleanup_outside_table _ (cleanup_course _ _ _ _ _ Path G Ow Run
    (UnwindStorage _ _ _ Fail))) as Quiet.
  destruct (called _ _ Call) as (b & old & p & rs & replies & Place & Table).
  rewrite Place in Seen.
  change (NativeUnrBufferEndpoint.observes i p last /\ p = dest /\ rs = []) in Seen.
  destruct Seen as [Base [-> _]].
  destruct dest as [E [rho [cmd J held mem| | |]]];try discriminate Table.
  pose proof (proj1 Base) as Env. cbn [fst] in Env. subst E.
  rewrite (running_source i rho held mem cmd J last Base) in Quiet.
  change (calls_table cmd = false) in Quiet. exact (Bool.diff_true_false (eq_trans (eq_sym Table) Quiet)).
Qed.
End UnwindingCalls.

Definition constraint_response (clear : Prop) origin i init es z a n M ps k tau own ret K input R :=
  exists g H cs L f answer pre w suffix out saved,
    let r := Normal answer in
    let target := response_point (actual i) tau own saved ret K r 0 in
    lookup a M = Some (Cell g (around H cs)) /\
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends ret K (State L f) r) /\
    n <= f /\ constraint_recorded a M g H cs (kept_pairs ps) k L r /\
    (answer = accepted VUnit -> clear -> outgoing (fst (fst w)) = None /\ snd (snd (fst w)) = None) /\
    (forall answer, r = Normal answer -> forall addr gen terms0 value,
      let cl := Cell gen (enc_expression terms0 value) in
      addr < n -> lookup addr input = Some cl -> lookup addr M = Some cl -> lookup addr L = Some cl ->
      stored_terms R addr terms0 -> stored_terms (fst (fst w)) addr terms0).

Lemma constraint_in_run : forall (clear : Prop) i init es z origin a q n y M ps x tau own ret K input R dest,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  calling (snd z) = Some dest -> a < n -> arranged a M ->
  finish_response clear origin i init es z a q n y M ps x tau own ret K input R ->
  constraint_response clear origin i init es z a n M ps (x+y) tau own ret K input R.
Proof.
  intros * Ready Ow Fit Earlier Prior End Early (g & H & cs & Get) Finish.
  unfold finish_response in Finish.
  set (c := S (S (S (S n)))) in *.
  pose proof (plan_correct (actual i) ps (x+y) c []) as Good.
  cbv zeta in Finish,Good.
  remember (finish_plan (actual i) c [] ps (x+y)) as plan eqn:Plan.
  destruct plan as (cost & d & prior).
  cbn [fst snd] in Good,Finish.
  destruct Finish as (prefix & [data state] & post & site & h & Flow & Cut & Beg & Tail & Here & At & Idle & Kept).
  cbn [snd] in Here. subst state.
  assert (Time : n <= d).
  { pose proof (NativeUnrTableCheckSum.response_below _ _ _ _ _ _ _ _ _ At) as Bound.
    apply Nat.lt_le_incl. exact (Bound n _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  destruct prior as [rv|err].
  2: { destruct (returned_in_run i init es z prefix data site post tau own h (constrain_after a q n)
         (result_stack n ret K) (factor_memory n y M) d (Thrown err) ret K (State M d) (Thrown err)
         [] dest Cut Beg Tail End At (linear_throw _ _ _ _ _ _ _ _))
        as (pre & w & suffix & out & saved & ReturnPath & Len & Reach & More & Place & Returned & _).
       exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier pre w suffix z out tau own saved K
         (State M d) err dest ltac:(now rewrite Len,length_app) Reach More Place Returned End _).
       exact (proj2 (proj2 Good) err eq_refl). }
  destruct (constrain_paths (actual i) M n a q y g H cs (kept_pairs ps) (x+y) d ret K
    (Normal rv) cost Early Time Get (proj1 (proj2 Good)) (proj1 Good))
    as (L & f & r & price & Later & Post & Paid & Kind & Leave & Writes).
  assert (Safe : NativeCxxInteger.in_kind (KI 128) (x+y) = true ->
    Forall (store_effect i init (List.length es))
      (constraint_events (actual i) a cs (constraint_value (kept_pairs ps) (x+y)) d)).
  { intros Sum.
    pose proof (proj1 (proj2 Good)) as Shape. cbn [finish_answer] in Shape. rewrite Sum in Shape.
    unfold constraint_reply in Shape. injection Shape as ->.
    set (arg := VExp (RClass C_LinearConstraint) (RClass C_CoreError) true
      (constraint_value (kept_pairs ps) (x+y))).
    assert (Clock : next (client h) = d).
    { rewrite <- (NativeUnrBufferHost.view_next own h).
      change (next (src own h) = d). rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
      reflexivity. }
    assert (Start : exists k, constrain_after a q n (RVal arg) = Begin arg k) by (eexists;reflexivity).
    destruct Start as [k Step].
    change (runs (initial i init) prefix (data,(A.outside false site
      (at_host i tau own h (constrain_after a q n (RVal arg)) (result_stack n ret K)),0))) in Beg.
    rewrite Step in Beg.
    assert (Empty : silent_slot i init (List.length es) d).
    { rewrite <- Clock.
      exact (fresh_non_table i init (List.length es) prefix data site tau own h (result_stack n ret K)
        arg k Beg ltac:(rewrite Cut,length_app;lia) ltac:(intros Impossible;exact Impossible)). }
    unfold constraint_events. destruct (serve (actual i) (S d) 0 (insert_constraint cs)).
    - repeat constructor.
    - constructor;[exact I|]. constructor;[exact Empty|repeat constructor]. }
  destruct (returned_preserving (NativeCxxInteger.in_kind (KI 128) (x+y)) i init es z prefix data site
    post tau own h (constrain_after a q n)
    (result_stack n ret K) (factor_memory n y M) d (Normal rv) ret K (State L f) r price dest
    Cut Beg Tail End At Leave ltac:(intros v w First Last Sum;eexists;split;[exact (Writes v First Sum)|exact (Safe Sum)]))
    as (pre & w & suffix & out & saved & Done).
  destruct Done as (ReturnPath & Len & Reach & More & Place & Returned & Empty & Frame).
  destruct r as [answer|err].
  2: { exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier pre w suffix z out tau own saved K
         (State L f) err dest ltac:(now rewrite Len,length_app) Reach More Place Returned End _).
       destruct (Kind err eq_refl) as [Bad|Storage];[discriminate|exact Storage]. }
  exists g,H,cs,L,f,answer,pre,w,suffix,out,saved. split;[exact Get|].
  split;[exact (through_join _ _ _ _ _ _ Flow ReturnPath)|].
  split;[exact Len|]. split;[exact Reach|]. split;[exact More|]. split;[exact Place|].
  split;[exact Returned|]. split;[exact Later|]. split;[exact Post|].
  split.
  { intros Ok Input. subst answer.
    assert (Sum : NativeCxxInteger.in_kind (KI 128) (x+y) = true).
    { apply (proj2 (NativeKernelLinear.wide_in_kind _)). destruct Post as [[_ [Wide _]]|[Bad _]];[exact Wide|discriminate]. }
    destruct (Idle rv eq_refl Sum Input) as [Clean Mark].
    exact (Empty _ _ eq_refl eq_refl Sum Ready Ow Fit Earlier Prior Clean Mark). }
  intros val Ok addr gen other value cl Old Before Read After Stored.
  refine (Frame rv val eq_refl Ok Ready Ow Fit Earlier Prior addr gen _ other value _ After
    (Kept rv eq_refl _ _ _ _ Before Stored)).
  unfold factor_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne;[exact Read|].
  lia.
Qed.

Definition read_negation origin i init es z n L tau own a p ty w s ret K :=
  match serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
  | Some _ => True
  | None => exists t keys R start, terms_only i init origin start /\
      NativeCxxLogic.below (after_negation n) L /\ stored_terms R (root p) [(0,1%Z)] /\
      keyed_by t keys /\ rows t = enc_terms negative_terms /\
      lower_read start i init es z L (after_negation n) a p ty w s 0 (-1) 0 tau own ret K t R /\
      let d := after_negation n in
      finish_response True start i init es z a (difference_at d) (S (S d)) (Semantics.min_int w s)
        (held_sub d negative_terms 0 L) negative_terms 0 tau own (lower_entry a p ty d) (result_stack d ret K) L R
  end.

Lemma negative_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin n L tau own a p ty w s fields ret K rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  fetch L ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  negation_reached origin i init es z (root p) n L tau own (below_entry a p ty) (Caller ret :: K) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  read_negation origin i init es z n L tau own a p ty w s ret K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Get TypeAt Width Given.
  unfold negation_reached in Given. cbv zeta in Given.
  unfold read_negation.
  destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]);
    [now right|].
  destruct Given as (prefix & [[D pending] state] & post & site & h &
    Flow & Cut & Before & Rest & Here & At & Donor & t & keys & Moved & Keys & Rows).
  cbn [snd] in Here. subst state.
  destruct (lower_in_run i init es z Ready Ow Fit Earlier Prior prefix D pending site post tau own h
    L (after_negation n) a p ty w s 0 (-1) 0 ret K t rho held mem cmd J
    Cut Before Rest End At Moved Rows (ex_intro _ _ Get) TypeAt Width) as [Done|Read].
  - now left.
  - destruct (lower_finish i init es z Ready Ow Fit Earlier Prior prefix L (after_negation n) tau own a p ty w s
      ret K t D rho held mem cmd J End (running_below _ _ _ _ _ _ _ _ At) Width Rows Read) as [Done|Finished].
    + now left.
    + right. exists t,keys,D,prefix. split;[exact Flow|]. split;[exact (running_below _ _ _ _ _ _ _ _ At)|].
      exact (conj Donor (conj Keys (conj Rows (conj Read Finished)))).
Qed.

From CppL Require Import NativeUnrTableBuildOutside.

Definition bound_continues a f ty c resume :=
  exists peek, c = Peek (at_cell a) peek /\
    forall fields, peek (VObj C_Builder fields) = bound_code a ty f resume.

Lemma bound_start : forall mode E M n a index key frame t ty factors kind cur tail cont ret q f K fields,
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  exists resume, bound_continues a f ty c resume /\
    @following mode event ask_event write_event E [] (Running c K (State M n)) (Running (bound_code a ty f resume) K (State M n)).
Proof.
  intros * Get. eexists. split.
  2: { unfold c. expose_source.
    eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|apply (seen_resting ask_event write_event)]. }
  let first := eval hnf in c in change c with first.
  eexists. split;[reflexivity|intros;reflexivity].
Qed.

Definition zero_bound origin i init es z a tau own K M f ty k :=
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  let c := S (S (S f)) in
  exists resume pre w suffix out saved,
    let target := at_host i tau own saved (resume (accepted VUnit)) K in
    bound_continues a f ty k resume /\
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,Running (resume (accepted VUnit)) K (State L c)).

Lemma zero_in_run : forall i init es z a tau own K M f ty s index key frame t factors kind cur tail cont ret q
    prefix entry post site h fields dest,
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  let c := S (S (S f)) in let first := at_host i tau own h k K in
  es = prefix ++ post -> runs (initial i init) prefix entry -> runs entry post z ->
  snd entry = (A.outside false site first,0) -> calling (snd z) = Some dest ->
  client_at i first (tau,Running k K (State L c)) ->
  NativeCxxLogic.below f M -> a < f -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value 0 s) -> Syntax.int_ty_ok 0 s = true ->
  zero_bound prefix i init es z a tau own K M f ty k.
Proof.
  intros * Cut Beg Tail Here End At Low Early Builder Ty Width.
  destruct s;[|discriminate].
  destruct entry as [data state]. cbn [snd] in Here. subst state.
  assert (Build : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Early). exact Builder. }
  assert (Typed : fetch L ty = Some (type_value 0 true)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). exact Ty. }
  destruct (bound_start ClientOnly (actual i) L c a index key frame t ty factors kind cur tail cont ret q f K fields Build)
    as (resume & Resume & Initial).
  assert (Text : passage (actual i) [] (Running k K (State L c))
    (Running (resume (accepted VUnit)) K (State L c))).
  { exact (passage_join _ [] _ _ [] _ (recording_cost _ _ _ _ Initial)
      (zero_limit (actual i) L c a (at_cell f) ty [(0,1%Z)] 0 resume K
        (NativeCxxLogic.fetch_here _ _ _ [] _) Typed)). }
  destruct (returned_in_run i init es z prefix data site post tau own h (fun _ => k) K L c
    (Normal (RVal VUnit)) resume K (State L c) (Normal (accepted VUnit)) [] dest Cut Beg Tail End At Text)
    as (pre & x & suffix & out & saved & Flow & Eq & Before & After & Back & Done & _).
  exists resume,pre,x,suffix,out,saved. split;[exact Resume|]. split;[exact Flow|].
  exact (conj Eq (conj Before (conj After (conj Back Done)))).
Qed.
