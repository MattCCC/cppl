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
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require Import NativeUnrTableChecking NativeUnrTableRevisit NativeUnrTableBufferFrame.
From CppL Require NativeUnrTableBuilder NativeUnrOpaque NativeUnrBufferAgreement NativeUnrTableLoanGuard.
From CppL Require Import NativeUnrTableChangedStep.
From CppL Require Import NativeUnrTableLastCache.
From CppL Require NativeKernelOrderedTableCopy NativeUnrTableSubtractText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation store R := (memory (space R)).

Lemma before_copy : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w E mem l x ds, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  copying t w = Some (E,mem,l,x,ds) -> own_copy (fst t) mem l x ds.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w E mem l x ds Lt Run Step Copy.
  destruct (fst (snd t)) as [[p j]|] eqn:From;[|unfold copying in Copy;rewrite From in Copy;discriminate].
  destruct (load_source _ _ _ _ _ _ _ Step From)
    as (b & site & a & notes & u & ticks & F & tau & q & f & K & own & h & z & -> & Read & Value).
  destruct (read_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read Value Step)
    as [Same [-> | ->]];unfold copying in Copy;rewrite From in Copy;[|discriminate].
  cbn [A.outside A.active fst snd] in Copy.
  destruct (f z) eqn:Call;try discriminate. injection Copy as <- <- <- <- <-.
  rewrite Same.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & before & Past & View & _).
  set (raw := (F,(tau,H.PRunning (Load q f) K own h))) in *.
  destruct ticks as [|m].
  - change (B.observes i a before /\ a = raw /\ notes = []) in View.
    destruct View as [Base [-> ->]].
    unfold raw in *. pose proof (proj1 Base) as Env. cbn [fst] in Env. subst F.
    pose proof (running_source i tau own h (Load q f) K before Base) as Eq. subst before.
    pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
    assert (Previous : receivers_before i sigma (List.length pre)).
    { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
    destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r _ Previous Short Run)
      as [Owned _].
    apply (Inputs pre Lt pi r b site u tau (Load q f) K own h Run Past Base Short Owned z p j _ _ Read Value Call).
    intro Check. exact (no_input_copy _ _ _ _ _ _ _ _ _ _ Check Base Read Value).
  - change (a = raw /\ P.pending i raw (S m) before) in View.
    destruct (P.pending_tick _ _ _ _ (proj2 View)) as (y & Tick & _).
    apply non_table_step_exact in Tick. destruct Tick as [_ Bad].
    destruct (read_step F tau q f K own h z p j Read Value) as [Ok|Faulted];
      unfold raw in Bad;[rewrite Ok in Bad|rewrite Faulted in Bad];discriminate.
Qed.

Lemma acquired_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e u w E mem l x ds ev t y seq, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(u,w)) ->
  copying u w = Some (E,mem,l,x,ds) -> stepP (u,w) = Some (ev,(t,y)) ->
  fetch (memory mem) l = Some (enc_expression seq x) ->
  serve E (next mem) 0 ds = None ->
  exists fresh keys, outgoing (fst t) = Some fresh /\
    rows fresh = enc_terms seq /\ keyed_by fresh keys.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e u w E mem l x ds ev t y seq
    Lt Path Load Copy Acquire Get Success.
  destruct (before_copy Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Path Load Copy)
    as (rs & Read & Owner & Present & Ask).
  pose proof (one_more _ _ _ _ _ Path Load) as Prefix.
  destruct (located_rows _ _ _ _ _ _ (run_shape _ _ _ _ _ Prefix)
    (proj2 (numbered_run _ _ _ _ _ Prefix)) Read Owner Present Ask)
    as (h & loc & tree & Spot & Blocks & Clock & At & Held & Low & Own & Need).
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Acquire) as [_ [Prepare _]].
  unfold prepare in Prepare. rewrite Copy,Spot in Prepare. rewrite <- Blocks in Held,Low.
  pose proof (placed_copy _ _ _ _ _ _ _ _ At Held Low Prepare) as Built.
  unfold NativeUnrTableSubtractText.copy_refusal in Built. rewrite Own,Clock,<- Need,Success in Built.
  destruct Built as (fresh & Copied & Out & _).
  assert (Same : enc_terms rs = enc_terms seq).
  { rewrite Read in Get. injection Get. auto. }
  destruct Held as (_ & _ & _ & Rows & Fits & Inc).
  assert (Fresh : rows fresh = enc_terms rs).
  { rewrite (proj1 (NativeKernelOrderedTableCopy.copy_rows _ _ Copied)). exact Rows. }
  exists fresh,(map fst rs). split;[exact Out|]. split;[now rewrite <- Same|].
  split;[exact (terms_indexed _ _ Fresh)|]. split.
  - apply (sorted_mapped _ _ fst (fun a b => fst a < fst b));[reflexivity|exact Inc].
  - unfold rows_fit in Fits. rewrite every_forall in Fits. apply Forall_map.
    eapply Forall_impl;[|exact Fits]. intros r0 [H _]. exact H.
Qed.

(* Before the next table call the unarmed client cannot save any
   member's tree. Derive the frame from the ordinary client walk. *)
Definition client_suffix p (x : point) es :=
  exists site y last, snd x = (A.outside false site y,0) /\
    walk B.point event non_table_step y es last /\
    existsb (NativeUnrTableBuilder.affects p) es = false.

Lemma unarmed_step : forall r site p e t w y,
  non_table_step p = Some (e,y) ->
  stepP (r,(A.outside false site p,0)) = Some (e,(t,w)) ->
  w = (A.outside false site y,0).
Proof.
  intros * One Step. destruct (non_table_step_exact _ _ _ One) as [Off Move].
  assert (Pick : select (fst r) (A.outside false site p,0) = Some (A.outside false site p,0)).
  { unfold select. cbn [calling A.outside]. now rewrite Off. }
  destruct (picked _ _ _ _ _ Step) as (a & Selected & Next).
  rewrite Pick in Selected. injection Selected as <-.
  unfold P.stepP,A.stepP,loan_step in Next. cbn [A.active A.outside] in Next.
  rewrite Off,Move in Next. injection Next as <-. reflexivity.
Qed.

Lemma unarmed_event : forall p x es, client_suffix p x es ->
  forall pre y e w post, es = pre ++ e :: post -> runs x pre y ->
  stepP y = Some (e,w) ->
  exists site u v, snd y = (A.outside false site u,0) /\
    snd w = (A.outside false site v,0) /\ NativeUnrTableBuilder.affects p e = false.
Proof.
  intros p x es Guard pre y e w post Eq Before.
  subst es. induction Before as [r|[r cur] d [t next] fs z Step Tail IH];
    intros Move;destruct Guard as (site & u & last & Eq & Walk & No);
    cbn [app] in Walk,No;inversion Walk as [|a j mid rest h One Steps];subst;
    cbn [existsb] in No;apply orb_false_iff in No as [Spare More].
  - destruct r as [r cur],w as [t next]. cbn [snd] in Eq. subst cur.
    exists site,u,mid. exact (conj eq_refl (conj (unarmed_step _ _ _ _ _ _ _ One Move) Spare)).
  - cbn [snd] in Eq. subst cur.
    apply IH;[|exact Move]. exists site,mid,last.
    exact (conj (unarmed_step _ _ _ _ _ _ _ One Step) (conj Steps More)).
Qed.

Lemma client_table_frame : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall x es z, runs x es z ->
  forall prefix p q, runs (initial i sigma) prefix x ->
  List.length prefix + List.length es <= n -> root p < clock x ->
  client_suffix p x es -> passes_table p q x es.
Proof.
  intros * Ready Ow Fit Earlier x es z Path prefix p q Run Size Old Suffix
    pre y e w post Split Before OneStep.
  destruct (unarmed_event _ _ _ Suffix _ _ _ _ _ Split Before OneStep)
    as (site & u & v & Here & After & Spare).
  assert (Time : root p < clock y).
  { eapply Nat.lt_le_trans;[exact Old|]. eapply (routed_clocks _ _ _ Ready Ow Fit Earlier);
      [exact Before|exact Run|]. rewrite Split,length_app in Size. lia. }
  destruct y as [r a], w as [t b]. cbn [snd] in Here,After. subst a b.
  split.
  - left. unfold leaves_entry. cbn [fst snd A.active A.outside].
    destruct e;try exact I.
    + unfold clock,P.clock,A.clock in Time. cbn [fst snd A.client_point A.outside] in Time. lia.
    + cbn [NativeUnrTableBuilder.affects] in Spare. now apply Nat.eqb_neq.
    + destruct b;[exact I|exact (affects_terms _ _ _ Spare)].
  - intros target (back & Return & Bad). contradiction.
Qed.

Lemma placed_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre D pending b site c notes policy m F tau val k K own h clear j first after post z p fresh,
    let start := ((D,pending),(A.Point (b,AtClient site (F,(tau,H.PRunning (Begin val k) K own h)))
      c notes policy,m)) in
    List.length pre + S (List.length post) <= n ->
    runs (initial i sigma) pre start -> outgoing D = Some fresh ->
    expression (at_cell (next (client h))) val = Some (p,clear) ->
    stepP start = Some (j,(first,after)) -> runs (first,after) post z ->
    (passes_table p (next (space D)) (first,after) post \/ client_suffix p (first,after) post) ->
    addresses (fst (fst z)) p = Some (next (space D)) /\
    table_in (store (fst (fst z))) (next (space D)) 0 fresh.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs. intros * Len Reached Out Place Begin Walk Safe.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros fs Bound. exact (Inputs fs ltac:(lia)). }
  assert (Short : List.length pre <= n) by lia.
  pose proof (proj1 (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre _ _
    Previous (prior_dispatch _ _ _ _ Earlier Short) Reached)) as Owned.
  pose proof (proj2 (numbered_run _ _ _ _ _ Reached)) as Small.
  destruct (placed_tree D p fresh Owned Small Out) as [Addr Held].
  assert (Here : addresses (fst first) p = Some (next (space D)) /\
      table_in (store (fst first)) (next (space D)) 0 fresh).
  { rewrite (proj2 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin)).
    unfold begin_cell. rewrite Place. unfold take_tree. rewrite Out. now split. }
  assert (KeptSlot : passes_table p (next (space D)) (first,after) post).
  { destruct Safe as [Kept|Plain];[exact Kept|].
    refine (client_table_frame _ _ _ Ready Ow Fit Earlier _ _ _ Walk
      (pre ++ [j]) _ _ (one_more _ _ _ _ _ Reached Begin)
      ltac:(rewrite length_app;cbn [List.length];lia) _ Plain).
    rewrite (expression_root _ _ _ _ Place).
    exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin). }
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Walk
    (pre ++ [j]) _ _ _ _ ltac:(rewrite length_app;cbn [List.length];lia)
    (one_more _ _ _ _ _ Reached Begin) KeptSlot (proj1 Here) (proj2 Here))
    as [Kept [Table _]].
  exact (conj Kept Table).
Qed.

Lemma expression_vacated : forall v R p q clear,
  expression p v = Some (q,clear) ->
  moved R p (moved_from v) = vacate R q.
Proof.
  fix IH 1. intros v R p q clear At. destruct v;try discriminate At.
  - match type of At with context[VObj _ ?fs] =>
      destruct fs as [|[f x] tail];[discriminate|] end.
    destruct x;try discriminate At. cbn [expression] in At.
    destruct (Pos.eqb _ C_Expression && Pos.eqb _ F_terms) eqn:Test;[|discriminate].
    apply andb_true_iff in Test as [C F]. apply Pos.eqb_eq in C,F. subst.
    injection At as <- _. reflexivity.
  - destruct o as [body|];[exact (IH body _ _ _ _ At)|discriminate].
  - destruct good;[exact (IH v _ _ _ _ At)|discriminate].
Qed.

Lemma moved_header : forall R pending site a notes u n E tau p val k K own h t w l clear q g tree,
  let c := Write false p (moved_from val) k in
  let v := (A.Point (false,AtClient site (E,(tau,H.PRunning c K own h))) a notes u,n) in
  expression p val = Some (l,clear) -> addresses R l = Some q -> table_in (store R) q g tree ->
  stepP ((R,pending),v) = Some (ChangeCell false p (moved_from val),(t,w)) ->
  outgoing (fst t) = Some tree.
Proof.
  intros * Place Addr Table Step.
  assert (Pick : select R v = Some v) by (destruct n;reflexivity).
  assert (Skip : prepare (R,pending) v = Some R) by (destruct pending as [[[r y]|] mark];reflexivity).
  unfold stepP in Step. change (fst (R,pending)) with R in Step. rewrite Pick,Skip in Step.
  unfold v,P.stepP,P.A.stepP,loan_step in Step. cbn [P.A.active at_table calls_table snd] in Step.
  destruct (B.stepP _) as [[ev y]|] eqn:Move;[|discriminate].
  injection Step as -> <- <-.
  change (outgoing (moved R p (moved_from val)) = Some tree).
  rewrite (expression_vacated _ _ _ _ _ Place). unfold vacate.
  now rewrite Addr,(read_table_exact _ _ _ _ Table).
Qed.

(* A named result uses the marked move constructor, then a read and
   the constructor's return. Only destruction of that local detaches
   the physical tree. A read without the marked call cannot do so. *)
Lemma return_step : forall r site p e t q,
  let v := (A.outside false site p,0) in let w := (A.outside false site q,0) in
  at_table p = false -> copying r v = None ->
  stepP (r,v) = Some (e,(t,w)) ->
  fst t = finish_event (fst r) (snd (snd r)) v e w /\
  snd (snd t) = next_return (snd (snd r)) v e.
Proof.
  intros * Off Idle One.
  assert (Pick : select (fst r) v = Some v).
  { unfold select,v. cbn [calling A.outside]. now rewrite Off. }
  unfold stepP,prepare in One. rewrite Pick,Idle in One.
  destruct (P.stepP v) as [[j a]|];[|discriminate].
  injection One as -> <- ->. split;reflexivity.
Qed.

Lemma given_header : forall r site E tau own h K p k val c x y z t w q g tree,
  let F := Automatic (root p) :: K in let J := Caller k :: F in
  let host := fun cmd stack => (E,(tau,H.PRunning cmd stack own h)) in
  let start := host (Invoke 129 [RMove p] k) F in
  let read := host (Load p (fun v => Return (RVal v))) J in
  let back := host (Return (RVal val)) J in
  let leave := host (Leave c) F in
  let at_client := fun s a => (s,(A.outside false site a,0)) in
  stepP (at_client r start) = Some (Action Control,at_client x read) ->
  stepP (at_client x read) = Some (Action Access,at_client y back) ->
  stepP (at_client y back) = Some (Action Control,at_client z leave) ->
  stepP (at_client z leave) = Some (EndCell (root p),at_client t w) ->
  addresses (fst r) (NativeCxxValue.member p F_terms) = Some q ->
  table_in (memory (space (fst r))) q g tree ->
  outgoing (fst t) = Some tree /\ snd (snd t) = None.
Proof.
  intros * Start Read Back End Addr Header.
  destruct (return_step r site start _ _ _ eq_refl
    ltac:(unfold copying;destruct (fst (snd r)) as [[l a]|];reflexivity) Start)
    as [Kept Mark].
  change (fst x = fst r) in Kept. change (snd (snd x) = Some p) in Mark.
  destruct (return_step x site read _ _ _ eq_refl
    ltac:(unfold copying;destruct (fst (snd x)) as [[l a]|];reflexivity) Read)
    as [Kept' Mark'].
  change (fst y = fst x) in Kept'. rewrite Mark in Mark'.
  change (snd (snd y) = if same_place p p then Some p else None) in Mark'.
  rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl) in Mark'.
  destruct (return_step y site back _ _ _ eq_refl
    ltac:(unfold copying;destruct (fst (snd y)) as [[l a]|];reflexivity) Back)
    as [Kept'' Mark''].
  change (fst z = fst y) in Kept''. rewrite Mark' in Mark''.
  change (snd (snd z) = Some p) in Mark''.
  destruct (return_step z site leave _ _ _ eq_refl
    ltac:(unfold copying;destruct (fst (snd z)) as [[l a]|];reflexivity) End)
    as [Transfer Done].
  rewrite Mark'' in Transfer,Done.
  unfold finish_event,returning_local in Transfer. unfold next_return in Done.
  cbn [fst snd A.active A.outside host leave] in Transfer,Done.
  rewrite Nat.eqb_refl in Transfer,Done. split;[|exact Done].
  rewrite Transfer,Kept'',Kept',Kept. change (outgoing (vacate (fst r) (NativeCxxValue.member p F_terms)) = Some tree).
  unfold vacate. now rewrite Addr,(read_table_exact _ _ _ _ Header).
Qed.

(* A named return can detach a different tree at EndCell. For longer
   cleanup paths use the outgoing equality in copied_origin or moved_origin. *)
Definition cleanup_event e :=
  match e with
  | RequestAt _ _ _ | ChangeCell false _ _ | BeginCell _ | EndCell _ => False
  | _ => True end.

Lemma cleanup_step : forall x e y, stepP x = Some (e,y) ->
  cleanup_event e -> outgoing (fst (fst y)) = outgoing (fst (fst x)).
Proof.
  intros [r v] e [t w] One Safe.
  destruct (step_edit _ _ _ _ _ One)
    as [(E & st & l & x & ds & Copy)|
       [(l & site & client & _ & _ & -> & _)|[Eq|[(b & site & y & Active & Eq)|(s & Wrote & Eq)]]]].
  - rewrite (proj1 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy One)) in Safe. contradiction.
  - contradiction.
  - cbn [fst]. now rewrite Eq.
  - cbn [fst]. rewrite Eq. destruct y as [E [tau raw]].
    unfold client_event. cbn [snd]. destruct raw;try reflexivity;
      destruct e;try reflexivity;try contradiction;(destruct b0;[reflexivity|contradiction]).
  - cbn [fst]. now rewrite Eq.
Qed.

Lemma cleanup_walk : forall x es z, runs x es z -> Forall cleanup_event es ->
  outgoing (fst (fst z)) = outgoing (fst (fst x)).
Proof.
  intros * Run. induction Run as [x|x j y fs z Step _ IH];intros All;[reflexivity|].
  inversion All;subst. rewrite IH by assumption. exact (cleanup_step _ _ _ Step ltac:(assumption)).
Qed.

(* A copy may have rows before the first insertion at its destination.
   Follow the successful allocation and the outgoing tree into Begin. *)
Definition copied_origin i sigma n R p rows :=
  exists prefix r v e u w E mem l x ds ev t y seq gap D pending b site c notes policy m F tau
      val k K own h clear j first after post z,
    let start := ((D,pending),(A.Point (b,AtClient site (F,(tau,H.PRunning (Begin val k) K own h)))
      c notes policy,m)) in
    List.length prefix + 2 + List.length gap + 1 + List.length post <= n /\
    runs (initial i sigma) prefix (r,v) /\ stepP (r,v) = Some (e,(u,w)) /\
    copying u w = Some (E,mem,l,x,ds) /\ stepP (u,w) = Some (ev,(t,y)) /\
    fetch (memory mem) l = Some (enc_expression seq x) /\ serve E (next mem) 0 ds = None /\
    runs (t,y) gap start /\ (Forall cleanup_event gap \/ outgoing D = outgoing (fst t)) /\
    expression (at_cell (next (client h))) val = Some (p,clear) /\
    stepP start = Some (j,(first,after)) /\ runs (first,after) post z /\ fst (fst z) = R /\
    (passes_table p (next (space D)) (first,after) post \/ client_suffix p (first,after) post) /\ rows = enc_terms seq.

Lemma copied_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R p rs, copied_origin i sigma n R p rs ->
  exists slot t keys, addresses R p = Some slot /\ table_in (store R) slot 0 t /\
    keyed_by t keys /\ rows t = rs.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R p rs
    (prefix & r & v & e & u & w & E & mem & l & x & ds & ev & t & y & seq & gap & D & pending &
     b & site & c & notes & policy & m & F & tau & val & k & K & own & h & clear & j & first &
     after & post & z & Size & Path & Load & Copy & Acquire & Get & Success & Skip & Remains & Place &
     Begin & Walk & <- & Safe & ->).
  destruct (acquired_rows Empty i sigma n Ready Ow Fit Earlier Inputs prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ltac:(lia) Path Load Copy Acquire Get Success) as (fresh & keys & Out & Rows & Sorted).
  pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ (one_more _ _ _ _ _ Path Load) Acquire) Skip)
    as Reached.
  set (pre := ((prefix ++ [e]) ++ [ev]) ++ gap) in *.
  assert (Len : List.length pre + S (List.length post) <= n).
  { unfold pre. rewrite !length_app. cbn [List.length]. lia. }
  assert (Detached : outgoing D = Some fresh).
  { destruct Remains as [Clean|Eq];[exact (eq_trans (cleanup_walk _ _ _ Skip Clean) Out)|now rewrite Eq]. }
  destruct (placed_rows Empty i sigma n Ready Ow Fit Earlier Inputs pre D pending b site c notes policy m
    F tau val k K own h clear j first after post z p fresh Len Reached Detached
    Place Begin Walk Safe) as [Kept Table].
  exists (next (space D)),fresh,keys. exact (conj Kept (conj Table (conj Sorted Rows))).
Qed.

Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Definition moved_origin i sigma n old s l R p :=
  exists prefix prior site a replies u ticks E tau dest v k K own h flag t y
      gap D pending b handle c notes policy m F time val cont J current held clear j first after post z,
    let cmd := Write false dest (moved_from v) k in
    let at_write := ((old,prior),(A.Point (false,AtClient site (E,(tau,H.PRunning cmd K own h)))
      a replies u,ticks)) in
    let start := ((D,pending),(A.Point (b,AtClient handle (F,(time,H.PRunning (Begin val cont) J current held)))
      c notes policy,m)) in
    List.length prefix + 1 + List.length gap + 1 + List.length post <= n /\
    runs (initial i sigma) prefix at_write /\ s = src own h /\ fetch (memory s) dest = Some v /\
    expression dest v = Some (l,flag) /\
    stepP at_write = Some (ChangeCell false dest (moved_from v),(t,y)) /\
    runs (t,y) gap start /\ (Forall cleanup_event gap \/ outgoing D = outgoing (fst t)) /\
    expression (at_cell (next (client held))) val = Some (p,clear) /\
    stepP start = Some (j,(first,after)) /\ runs (first,after) post z /\ fst (fst z) = R /\
    (passes_table p (next (space D)) (first,after) post \/ client_suffix p (first,after) post).

Lemma moved_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall old s l R p q g tree, moved_origin i sigma n old s l R p ->
  addresses old l = Some q -> table_in (store old) q g tree ->
  exists slot, addresses R p = Some slot /\ table_in (store R) slot 0 tree.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs old s l R p q g tree
    (prefix & prior & site & a & replies & u & ticks & E & tau & dest & v & k & K & own & h &
     flag & t & y & gap & D & pending & b & handle & c & notes & policy & m & F & time & val & cont &
     J & current & held & clear & j & first & after & post & z & Size & Path & _ & _ & Place &
     Move & Skip & Remains & Take & Begin & Walk & <- & Safe) Addr Header.
  pose proof (moved_header _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Addr Header Move) as Out.
  assert (Detached : outgoing D = Some tree).
  { destruct Remains as [Clean|Eq];[exact (eq_trans (cleanup_walk _ _ _ Skip Clean) Out)|now rewrite Eq]. }
  pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ Path Move) Skip) as Reached.
  set (pre := (prefix ++ [ChangeCell false dest (moved_from v)]) ++ gap) in *.
  assert (Len : List.length pre + S (List.length post) <= n).
  { unfold pre. rewrite !length_app. cbn [List.length]. lia. }
  exists (next (space D)).
  exact (placed_rows Empty i sigma n Ready Ow Fit Earlier Inputs pre D pending b handle c notes policy m
    F time val cont J current held clear j first after post z p tree Len Reached Detached Take Begin Walk Safe).
Qed.

(* The next unrecorded write terminates the loan. Before then the
   actual client can only run the passive part of its guarded trace. *)
Lemma pending_prefix : forall x es z, runs x es z ->
  forall s p, snd x = (A.outside true s p,0) -> NativeUnrTableLoanGuard.guarded p ->
  (forall l v, ~ In (ChangeCell false l v) es) ->
  exists q, snd z = (A.outside true s q,0) /\ NativeUnrTableLoanGuard.guarded q /\ fst (fst z) = fst (fst x) /\
    walk B.point event non_table_step p es q.
Proof.
  intros x es z Run. induction Run as [x|[r a] e [t w] fs z Step Tail IH];
    intros s p Here Safe No.
  - exists p. split;[exact Here|]. split;[exact Safe|]. split;constructor.
  - cbn [snd] in Here. subst a. pose proof Safe as (es & l & v & last & Path & Idle).
    inversion Path as [|p0 j mid rest h One Steps];subst.
    { destruct es;discriminate. }
    destruct (non_table_step_exact _ _ _ One) as [Off Move].
    assert (Pick : select (fst r) (A.outside true s p,0) = Some (A.outside true s p,0)).
    { unfold select. cbn [calling A.outside]. now rewrite Off. }
    destruct (picked _ _ _ _ _ Step) as (a & Selected & Next).
    rewrite Pick in Selected. injection Selected as <-.
    unfold P.stepP,A.stepP,loan_step in Next. cbn [A.active A.outside] in Next.
    rewrite Off,Move in Next.
    destruct (guard_move _ _ _ Safe Move) as [(d & value & ->)|[Quiet More]].
    { destruct (write_through _ _ _);[|discriminate].
      injection Next as <- _. exfalso. apply (No d value). now left. }
    assert (At : snd (t,w) = (A.outside true s mid,0)).
    { destruct j;try contradiction;injection Next as _ <-;reflexivity. }
    destruct (IH s mid At More) as (q & Eq & Remain & Kept & After).
    { intros d value Hit. apply (No d value). now right. }
    exists q. split;[exact Eq|]. split;[exact Remain|]. split.
    2: { assert (EqStep : e = j) by (destruct j;try contradiction;injection Next as -> _;reflexivity).
         subst e. econstructor;eassumption. }
    rewrite Kept.
    assert (IdleStep : NativeUnrTableLoanGuard.passive e).
    { destruct j;try contradiction;injection Next as <- _;exact Quiet. }
    destruct (passive_client _ _ p _ _ _ Step IdleStep) as [Prep Still].
    unfold stepP in Step. rewrite Pick,Prep in Step.
    destruct (P.stepP _) as [[ev a]|];[|discriminate]. injection Step as -> <- Eq'.
    cbn [snd] in At. subst w. subst a. cbn [fst commit A.outside A.active].
    destruct e;try contradiction;exact Still.
Qed.

Lemma pending_loan : forall x es z, runs x es z ->
  forall s p, snd x = (A.outside true s p,0) -> NativeUnrTableLoanGuard.guarded p ->
  (forall l v, ~ In (ChangeCell false l v) es) ->
  exists q, snd z = (A.outside true s q,0) /\ NativeUnrTableLoanGuard.guarded q /\ fst (fst z) = fst (fst x).
Proof.
  intros * Run s p At Guard No.
  destruct (pending_prefix _ _ _ Run _ _ At Guard No) as (q & Eq & Remain & Kept & _).
  exists q. exact (conj Eq (conj Remain Kept)).
Qed.

Lemma client_map_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z t back p T rows s,
  runs (initial i sigma) prefix x -> runs x post z ->
  List.length prefix + List.length post <= n ->
  snd (A.active (fst (snd x))) = AtClient t back -> version p = None -> outside_vector p ->
  fetch (response_memory back) p = Some (map_value T rows) ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired (root p) (snd last)) ->
  (client_suffix p x post \/
    ((exists site, snd x = (A.outside true site back,0)) /\ NativeUnrTableLoanGuard.guarded back /\
       forall l v, ~ In (ChangeCell false l v) post)) ->
  fetch (memory s) p = Some (map_value T rows).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z t back p T rows s
    Start Tail Bound Here Plain Object Get End Suffix.
  destruct (NativeUnrTableStable.current_map T rows s p Plain) as [[g Map]|Lost].
  { exact (map_fetch _ _ _ _ _ Map). }
  destruct (response_change Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ t back p
    T rows s Start Tail Bound Here Plain Get End Lost)
    as (pre & y & e & out & rest & Split & Before & Change & Client & Run).
  assert (Step : stepP y = Some (e,out)).
  { destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & One & _). exact One. }
  assert (Safe : exists flag site l, snd y = (A.outside flag site l,0) /\
      NativeUnrTableBuilder.affects p e = false).
  { destruct Suffix as [Quiet|[(site & At) [Guard No]]].
    - destruct (unarmed_event _ _ _ Quiet _ _ _ _ _ Split Before Step)
        as (site & l & v & At & To & Spare).
      exists false,site,l. now split.
    - rewrite Split in No.
      destruct (pending_loan _ _ _ Before _ _ At Guard) as (active & Here' & G & _).
      { intros q v Hit. apply (No q v),in_or_app. now left. }
      exists true,site,active. split;[exact Here'|].
      destruct Client as (b & site' & after & _ & _ & _ & _ & _ & Cases).
      rewrite Here' in Cases. destruct Cases as [(? & ? & ? & ? & ? & ? & Bad & _)
        |(? & ? & ? & ? & Eq & _ & _ & _ & Move)];[discriminate|].
      destruct (guard_move _ _ _ G Move) as [(q & v & ->)|[Idle _]].
      + exfalso. apply (No q v),in_or_app. right. now left.
      + destruct e;try contradiction;reflexivity. }
  destruct Safe as (flag & site & l & At & No).
  assert (Size : List.length (prefix ++ pre) <= n).
  { rewrite length_app. rewrite Split,length_app in Bound. lia. }
  destruct (client_store _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ Plain Object Size
    (routed_join _ _ _ _ _ Start Before) Change Client flag site ltac:(rewrite At;reflexivity))
    as [_ (pi & G & tau & K & s0 & b & q & w & k & N & g & Eq & _ & _ & _ & _ & _ & _ & Root & Same)].
  rewrite Eq in No. cbn [NativeUnrTableBuilder.affects] in No.
  rewrite Root,Nat.eqb_refl,Same in No. discriminate.
Qed.

Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  (actual i,(tau,H.PRunning cmd K own h)).

(* A range hands its iterator a stamped place. The directory uses
   the same root and path. Project only after the actual fetch has
   succeeded, so this never makes a stale iterator readable. *)
Definition table_location p := Place (root p) None (NativeCxxValue.path p).

Lemma project_read : forall M p v,
  fetch M p = Some v -> fetch M (table_location p) = Some v.
Proof.
  intros * Get. unfold fetch in *. change (root (table_location p)) with (root p).
  destruct (lookup (root p) M) as [c|];[|discriminate].
  destruct (current p c);[exact Get|discriminate].
Qed.

Lemma same_location : forall l p, same_place l p = true -> table_location l = table_location p.
Proof.
  intros * Eq. unfold table_location. now rewrite (same_root _ _ Eq),(place_paths _ _ Eq).
Qed.

Definition client_return i x post (z : point) s p N :=
  outside_vector p /\ client_suffix p x post /\
  (exists ret q, snd (A.active (fst (snd x))) = AtClient ret q /\ N = response_memory q) /\
  exists b active policy now held mem cmd stack,
    let dest := at_host i now held mem cmd stack in
    s = src held mem /\ snd z = (A.Point (b,AtClient active dest) dest [] policy,0).

Lemma projected_return : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z s p N T rs val,
  List.length prefix + List.length post <= n -> runs (initial i sigma) prefix x -> runs x post z ->
  client_return i x post z s p N -> fetch N (table_location p) = Some (map_value T rs) -> fetch (memory s) p = Some val ->
  (forall slot, passes_table p slot x post) /\ fetch (memory s) p = Some (map_value T rs).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z s p N T rs val Bound Start Tail
    (Object & Guard & (ret & q & Here & ->) &
     b & active & policy & now & held & mem & cmd & stack & StateEq & Final) Get Visible.
  assert (End : forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
      ~ NativeUnrTableStable.retired (root p) (snd last)).
  { intros last View. rewrite Final in View.
    pose proof (running_source i now held mem cmd stack last (proj1 View)) as Eq. subst last.
    rewrite StateEq. split;[reflexivity|]. intros [_ Gone]. apply Gone.
    unfold fetch in Visible. destruct (lookup (root p) (memory s)) as [c|] eqn:Look;[|discriminate].
    rewrite <- StateEq. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
  split.
  - intro header.
    refine (client_table_frame _ _ _ Ready Ow Fit Earlier _ _ _ Tail _ p header Start Bound _ Guard).
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i sigma)
      (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
      (P.first _ _ _ Ow Fit)) as (pi' & d & Past' & View & _).
    destruct (response_at _ _ _ _ _ _ _ View Here Get) as (st & Store & Eq & Low).
    rewrite <- Eq in Get. unfold clock. rewrite <- (P.on_time _ _ _ View).
    exact (NativeCxxLogic.fetch_root _ _ _ _ Get Low).
  - pose proof (client_map_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _
      _ _ (table_location p) _ _ _ Start Tail Bound Here eq_refl Object Get End (or_introl Guard)) as Kept.
    rewrite (project_read _ _ _ Visible) in Kept. now rewrite Visible.
Qed.

Lemma returned_map : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z s p N T rs val,
  List.length prefix + List.length post <= n -> runs (initial i sigma) prefix x -> runs x post z ->
  client_return i x post z s p N -> fetch N p = Some (map_value T rs) -> fetch (memory s) p = Some val ->
  (forall slot, passes_table p slot x post) /\ fetch (memory s) p = Some (map_value T rs).
Proof.
  intros * Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z s p N T rs val
    Bound Start Tail Return Get Visible.
  exact (projected_return Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
    Bound Start Tail Return (project_read _ _ _ Get) Visible).
Qed.

(* For a mutating call the reply determines the new tree. Transport its
   rows and directory entry together over the client's next instructions. *)
Definition row_transfer i R x post z s p N T rs :=
  ((forall slot, addresses R p = Some slot -> passes_table p slot x post) /\
    fetch N p = Some (map_value T rs)) \/ client_return i x post z s p N.

Lemma transfer_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z s p N T rs R slot U ys,
  List.length prefix + List.length post <= n -> runs (initial i sigma) prefix x -> runs x post z ->
  addresses R p = Some slot -> row_transfer i R x post z s p N T rs ->
  fetch N p = Some (map_value U ys) -> fetch (memory s) p = Some (map_value T rs) ->
  passes_table p slot x post /\ fetch N p = Some (map_value T rs).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z s p N T rs R slot U ys
    Bound Start Tail Address [[Keep Get]|Return] Rows Now;[exact (conj (Keep _ Address) Get)|].
  destruct (returned_map Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Bound Start Tail
    Return Rows Now) as [Keep Same].
  split;[apply Keep|]. rewrite Rows. exact (eq_trans (eq_sym Same) Now).
Qed.

(* A later query can reuse a previous read without restating the size,
   the rows or the identity of its physical nodes at the later call. *)
Definition after_read i sigma n R s p :=
  outside_vector p /\
  exists pre u v tau own h K id args k site fs returned q raw prefix x post z
         b active policy now held memory0 cmd stack,
    let start := at_host i tau own h (Invoke id args k) K in
    List.length pre < n /\ runs (initial i sigma) pre (u,v) /\ calling v = Some start /\
    target (memory (src own h)) id args = Some raw /\ same_place raw p = true /\
    mutates (Invoke id args k) = false /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned q) /\
    (match snd (snd q) with H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ => True | _ => False end) /\
    List.length prefix + List.length post <= n /\ runs (initial i sigma) prefix x /\ runs x post z /\
    fst (fst x) = save (fst u) returned /\ snd x = (A.outside false returned q,0) /\
    client_suffix p x post /\ fst (fst z) = R /\ s = src held memory0 /\
    let dest := at_host i now held memory0 cmd stack in
    snd z = (A.Point (b,AtClient active dest) dest [] policy,0).

Lemma reobserved : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p val, after_read i sigma n R s p ->
  fetch (memory s) p = Some val -> known_read i sigma n R s p.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p val
    [Object (pre & u & v & tau & own & h & K & id & args & k & site & fs & ret & q & raw &
       prefix & x & post & z & b & active & policy & now & held & mem & cmd & stack &
       Lt & Run & Call & Receiver & Related & Read & Site & Path & Back & Bound & Start & Tail & Saved &
       At & Guard & Same & StateEq & Final)] Visible.
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
    Lt Run Call) as (pi & Past & Base & Owned & Link).
  destruct (member_size _ _ _ _ _ _ _ Link Read Receiver)
    as (T & rs & g & slot & tag & t & Addr & AtMap & Table & Size).
  pose proof (map_fetch _ _ _ _ _ AtMap) as ReadMap. cbn [memory] in ReadMap.
  assert (Result : client_memory q = memory (src own h)).
  { destruct (src own h) as [M c] eqn:Client.
    pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
    destruct (space (fst u)) as [D m] eqn:Heap. cbn [memory next] in Link.
    exact (proj2 (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Read Site Path)). }
  assert (Get : fetch (response_memory q) raw = Some (map_value T rs)).
  { rewrite <- Result in ReadMap. unfold response_memory,client_memory in *.
    destruct (snd (snd q));try contradiction;exact ReadMap. }
  assert (Here : snd (A.active (fst (snd x))) = AtClient ret q) by (rewrite At;reflexivity).
  assert (Return : client_return i x post z s p (response_memory q)).
  { split;[exact Object|]. split;[exact Guard|]. split.
    - exists ret,q. exact (conj Here eq_refl).
    - exists b,active,policy,now,held,mem,cmd,stack. exact (conj StateEq Final). }
  pose proof (project_read _ _ _ Get) as Projected.
  rewrite (same_location _ _ Related) in Projected.
  destruct (projected_return Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Bound Start Tail
    Return Projected Visible) as [Keep Now].
  exists prefix,x,post,z. split;[exact Bound|]. split;[exact Start|]. split;[exact Tail|].
  split;[exact Same|]. split.
  - right. intros header Found. exact (Keep header).
  - left. exists pre,u,v,tau,own,h,K,id,args,k,site,fs,ret,q,raw.
    split;[exact Lt|]. split;[exact Run|]. split;[exact Call|]. split;[exact Receiver|].
    split;[exact Related|]. split;[exact Read|]. split;[exact Site|]. split;[exact Path|]. split.
    + rewrite Saved. intros header gen tree Found Held. split;[|exact Held].
      change (addresses (fst u) (table_location p) = Some header).
      rewrite <- (same_location _ _ Related). exact Found.
    + now rewrite ReadMap.
Qed.

Lemma installed_root : forall R a v p n, installed_count R a v p n -> root p = a.
Proof.
  intros * Count. unfold installed_count in Count.
  destruct (expression _ _) as [[l clear]|] eqn:Place.
  - destruct Count as [-> _]. exact (expression_root _ _ _ _ Place).
  - destruct v;try contradiction.
    + destruct Count as [_ [_ [<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
    + match type of Count with context[match ?ls with [] => _ | _ => _ end] =>
        destruct ls;[|contradiction] end.
      destruct Count as [-> _]. reflexivity.
Qed.

Definition since_install i sigma n R p count :=
  exists prefix u b site E tau val k K own h a notes replies num e x es z,
    let y := (A.Point (b,AtClient site (E,(tau,H.PRunning (Begin val k) K own h)))
      a notes replies,num) in
    List.length prefix + S (List.length es) <= n /\ runs (initial i sigma) prefix (u,y) /\
    stepP (u,y) = Some (e,x) /\ installed_count (fst u) (next (client h)) val p count /\
    runs x es z /\ fst (fst z) = R /\ client_suffix p x es.

Lemma install_read : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall R s p T rs, since_install i sigma n R p (List.length rs) ->
  fetch (memory s) p = Some (map_value T rs) -> known_read i sigma n R s p.
Proof.
  intros * Ready Ow Fit Earlier R s p T rs
    (pre & u & b & site & E & tau & val & k & K & own & h & a & notes & replies & num &
     e & [t w] & es & z & Size & Run & Step & Count & Tail & Same & Suffix) Get.
  pose proof (one_more _ _ _ _ _ Run Step) as Prefix.
  assert (Len : List.length (pre ++ [e]) + List.length es <= n)
    by (rewrite length_app;cbn [List.length];lia).
  exists (pre ++ [e]),(t,w),es,z. split;[exact Len|]. split;[exact Prefix|]. split;[exact Tail|].
  split;[exact Same|]. split.
  - right. intros slot Addr.
    refine (client_table_frame _ _ _ Ready Ow Fit Earlier _ _ _ Tail _ p slot Prefix Len _ Suffix).
    rewrite (installed_root _ _ _ _ _ Count).
    exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step).
  - right. exists pre,u,b,site,E,tau,val,k,K,own,h,a,notes,replies,num,e,
      (i_order T),(i_key T),(i_value T),rs.
    split;[lia|]. exact (conj Run (conj Step (conj Get Count))).
Qed.

Definition empty_source i sigma n R s p :=
  known_read i sigma n R s p \/ after_read i sigma n R s p \/ since_install i sigma n R p 0.

Lemma initial_leaf : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T, empty_source i sigma n R s p -> fetch (memory s) p = Some (map_value T []) ->
    exists slot tag, addresses R p = Some slot /\ table_in (store R) slot tag Leaf.
Proof.
  intros * Empty i sigma n Ready Ow Fit Earlier Inputs R s p T From Get.
  refine (known_empty _ _ _ _ (known_size Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _) Get).
  destruct From as [Known|[Read|Begin]];[exact Known| |].
  - exact (reobserved Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Read Get).
  - exact (install_read _ _ _ Ready Ow Fit Earlier R s p T [] Begin Get).
Qed.

Lemma read_size_same : forall R s p l v, same_place l p = true ->
  read_size R (memory s) (next s) l -> fetch (memory s) p = Some v ->
  read_size R (memory s) (next s) p.
Proof.
  intros R [M c] p l v Related ([key val ord] & rs & g & slot & tag & t & Addr & Map & Table & Size) Visible.
  pose proof (same_location _ _ Related) as Eq.
  pose proof (project_read _ _ _ (map_fetch _ _ _ _ _ Map)) as Get.
  rewrite Eq in Get. pose proof (project_read _ _ _ Visible) as Current.
  cbn [memory] in Get,Current. rewrite Get in Current. injection Current as <-.
  destruct (fetched_rows (State M c) p ord key val rs Visible) as [gen Actual].
  exists (Instance key val ord),rs,gen,slot,tag,t. split.
  - change (addresses R (table_location p) = Some slot). rewrite <- Eq. exact Addr.
  - exact (conj Actual (conj Table Size)).
Qed.


From CppL Require Import NativeUnrTableSubtractCalls.
(* A routed subscript can execute client instructions between delivery
   of the reference and the write. Use its actual memory at the write. *)
Definition row_finish id p returned back out N :=
  (out = returned /\ N = response_memory back) \/
  (id = 138%positive /\ exists g j value before after M,
    loan_step (true,AtClient returned before) =
      Some (ChangeCell false (referenced_term p g j) value,(false,AtClient out after)) /\
    (own_object p -> forall rs, fetch (response_memory back) p = Some (map_value T_terms rs) ->
      fetch M p = Some (map_value T_terms rs)) /\
    assign false M (referenced_term p g j) value = Some N).

Definition delivered_rows i sigma n R id p returned back out N (z : point) :=
  (((out = returned /\ N = response_memory back) \/
    (id = 138%positive /\ exists g j value before after,
      loan_step (true,AtClient returned before) =
        Some (ChangeCell false (referenced_term p g j) value,(false,AtClient out after)) /\
      assign false (response_memory back) (referenced_term p g j) value = Some N)) /\
    fst (fst z) = save R out) \/
  (id = 138%positive /\ exists pre x gap r g j value tau own h K k after,
    let dest := referenced_term p g j in
    let cmd := Write false dest value k in
    let before := at_host i tau own h cmd K in
    let y := (r,(A.outside true returned before,0)) in
    List.length pre + List.length gap < n /\
    runs (initial i sigma) pre x /\ fst (fst x) = save R returned /\
    snd x = (A.outside true returned back,0) /\ runs x gap y /\
    (forall l v, ~ In (ChangeCell false l v) gap) /\
    stepP y = Some (ChangeCell false dest value,z) /\
    snd z = (A.outside false out after,0) /\ N = client_memory after).

Lemma delivered_finish : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R id p returned back out N z,
  delivered_rows i sigma n R id p returned back out N z ->
  row_finish id p returned back out N /\ fst (fst z) = save R out.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R id p returned back out N z
    [[Result Saved]|(-> & pre & x & gap & r & g & j & value & tau & own & h & K & k & after &
      Bound & Start & Saved & At & Path & No & Step & End & ->)].
  { split;[|exact Saved]. destruct Result as [Done|(-> & g & j & value & before & after & Loan & Assigned)].
    - now left.
    - right. split;[reflexivity|]. exists g,j,value,before,after,(response_memory back).
      exact (conj Loan (conj (fun _ _ H => H) Assigned)). }
  set (dest := referenced_term p g j) in *.
  set (cmd := Write false dest value k) in *.
  set (before := at_host i tau own h cmd K) in *.
  set (v := (A.outside true returned before,0)) in *.
  assert (Safe : NativeUnrTableLoanGuard.guarded back).
  { destruct x as [t a]. cbn [snd] in At. subst a.
    assert (Previous : receivers_before i sigma (List.length pre)).
    { intros es Size. exact (Inputs es ltac:(lia)). }
    destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre t _ Previous
      (prior_dispatch i sigma n (List.length pre) Earlier ltac:(lia)) Start) as [_ Guard].
    exact (proj1 (proj2 (proj2 (proj1 (Guard eq_refl))))). }
  destruct (pending_loan _ _ _ Path _ _ At Safe No) as (q & _ & _ & Kept).
  destruct z as [t a]. cbn [snd] in End. subst a.
  assert (Pick : select (fst r) v = Some v) by reflexivity.
  destruct (picked _ _ _ _ _ Step) as (choice & Which & Next).
  rewrite Pick in Which. injection Which as <-.
  pose proof (loan_transition _ _ _ Next) as Loan.
  change (loan_step (true,AtClient returned before) =
    Some (ChangeCell false dest value,(false,AtClient out after))) in Loan.
  split.
  2: { assert (Prepare : prepare r v = Some (fst r)).
       { unfold prepare,copying. destruct (fst (snd r)) as [[m a]|];reflexivity. }
       unfold stepP in Step. rewrite Pick,Next,Prepare in Step. injection Step as <-.
       change (save (fst (fst (r,v))) out = save R out).
       change (fst r = fst (fst x)) in Kept. cbn [fst]. rewrite Kept,Saved. reflexivity. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ (routed_join _ _ _ _ _ Start Path)
    [] (reply_at (actual i)) (begun i sigma) (Stay _ _ _ _)
    ltac:(rewrite length_app;cbn [List.length];lia) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & d & Past & View & _).
  pose proof (proj1 View) as Base.
  pose proof (running_source i tau own h cmd K d Base) as Eq. subst d.
  destruct (client_pace _ _ _ _ _ _ _ Ready Past Base eq_refl (proj2 (off_table _ _ _ _ _ _ _ Loan)))
    as (G & last & Led & Pace & Image).
  unfold on,stepping,cmd in Pace. cbn [pace NativeUnrMachine.step NativeUnrMachine.perform rest_of snd fst] in Pace.
  destruct (assign false (memory (src own h)) dest value) as [L|] eqn:Assigned;[|discriminate].
  injection Pace as <-.
  assert (Memory : client_memory after = L).
  { destruct Image as [_ See]. destruct after as [E [rho code]]. cbn [snd] in See.
    inversion See;subst;reflexivity. }
  right. split;[reflexivity|]. exists g,j,value,before,after,(memory (src own h)).
  split;[exact Loan|]. split;[|now rewrite Memory].
  intros [Plain Fields] rs Get.
  assert (Outside : outside_vector p).
  { unfold outside_vector. inversion Fields as [|a rest [f ->] More];subst;exact I. }
  eapply (client_map_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ returned back p T_terms
    rs (src own h) Start Path ltac:(lia) ltac:(rewrite At;reflexivity) Plain Outside Get).
  - intros last Seen.
    pose proof (running_source i tau own h cmd K last (proj1 Seen)) as Eq. subst last.
    split;[reflexivity|]. intros [_ Gone]. apply Gone. unfold assign in Assigned.
    destruct (lookup (root dest) (memory (src own h))) as [c|] eqn:Look;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)).
  - right. exact (conj (ex_intro _ _ At) (conj Safe No)).
Qed.

Local Abbreviation is_sub := NativeUnrTableRangeSteps.subscript.

(* Record the real call while the subscript reference is outstanding.
   Keep the intervening events so that the later store can be charged
   to this receipt, including the temporary wide argument. *)
Definition origin_of_loan i init n (pre : list event) (y : point) :=
  let '(flag,seg) := A.active (fst (snd y)) in
  match seg with
  | AtText _ _ _ _ => flag = is_sub (A.client_point (fst (snd y)))
  | AtClient returned _ => if flag then
      exists R entry back prefix x gap,
        launched_by i init n R entry (AtClient returned back) /\ is_sub entry = true /\
        delivered true (AtClient returned back) = true /\
        pre = prefix ++ gap /\ runs (initial i init) prefix x /\
        snd x = (A.outside true returned back,0) /\ fst (fst x) = save R returned /\
        runs x gap y /\ forall l v, ~ In (ChangeCell false l v) gap
      else True
  | _ => True
  end.

Lemma sub_immediate : forall p, is_sub p = true -> P.compared_put p = false.
Proof.
  intros p Sub. unfold NativeUnrTableRangeSteps.subscript in Sub. unfold P.compared_put.
  destruct (snd (snd p)) as [cmd K own h| | |];try discriminate.
  destruct cmd;try discriminate.
  repeat match type of Sub with context [match ?id with _ => _ end] =>
    destruct id;try discriminate Sub end.
  destruct args as [|[ | | ]];reflexivity.
Qed.

Lemma loan_record : forall i init n pre r v d e t w,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  in_text i init n r v -> P.observes i v d ->
  origin_of_loan i init n pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  origin_of_loan i init n (pre ++ [e]) (t,w).
Proof.
  intros * Lt Run Origin View Credit Step. pose proof (one_more _ _ _ _ _ Run Step) as Full.
  unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. pose proof (loan_transition _ _ _ One) as Loan.
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    destruct y as [[[b' seg] z notes replies] m].
    destruct (A.launch_text _ _ _ _ _ _ Loan) as [_ (E & wait & ctx & st & Eq')].
    subst seg. pose proof (text_caller _ _ _ b' E wait ctx st One eq_refl) as Caller.
    change (z = p) in Caller. subst z.
    destruct (segment_step _) as [[ev segment']|] eqn:First;[|discriminate].
    injection Loan as -> <- ->. cbn [origin_of_loan delivered fst snd A.active A.client_point]. reflexivity.
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs u] m];[contradiction| |].
    + assert (Keep : R = fst r).
      { destruct r as [R0 [[[l val]|] mark]];change (Some R0 = Some R) in Do;now injection Do. }
      subst R. cbn [fst A.active loan_step] in Loan.
      destruct (segment_step _) as [[ev segment']|] eqn:Inner;[|discriminate].
      destruct y as [[[b' target] z notes replies] ticks]. injection Loan as -> <- ->.
      change (b = is_sub c) in Credit.
      destruct target as [s p|E' wait' ctx' st'|s p];[exact I| |].
      * pose proof (text_caller _ _ _ _ E' wait' ctx' st' One eq_refl) as Caller.
        change (z = c) in Caller. subst z. exact Credit.
      * destruct (delivered b (AtClient s p)) eqn:Flag;[|exact I].
        assert (Sub : is_sub c = true).
        { rewrite <- Credit. unfold delivered in Flag. destruct (snd (snd p));try discriminate;assumption. }
        rewrite Credit,Sub in Flag.
        pose proof (append_by _ _ _ _ _ _ _ _ Origin Inner) as Launch.
        eexists (fst r),c,p,(pre ++ [j]),_,[]. split;[exact Launch|].
        split;[exact Sub|]. split;[exact Flag|]. split;[now rewrite app_nil_r|].
        split;[exact Full|]. split.
        -- unfold P.stepP,A.stepP in One.
           cbn [A.active] in One. cbn [loan_step] in One. rewrite Inner in One. unfold forward in One. rewrite Credit,Sub,Flag in One.
           injection One as <- <- <- <-. destruct m;[|contradiction]. cbn [P.advance P.duration A.active A.advance A.outside fst snd].
           cbn [A.client_point]. now rewrite (sub_immediate _ Sub).
        -- split.
           { cbn [fst]. erewrite finish_text by reflexivity. reflexivity. }
           split;[constructor|intros l v Bad;exact Bad].
    + pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      destruct y as [[[b' target] z notes replies] ticks].
      destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & Move).
      cbn [fst A.active loan_step] in Loan. rewrite Off,Move in Loan.
      destruct b';[|exact I]. destruct b;[|discriminate].
      assert (No : forall l val, j <> ChangeCell false l val).
      { intros l val ->. destruct (write_through _ _ _);discriminate. }
      assert (Same : s = site).
      { destruct j;try solve [injection Loan as <-;reflexivity].
        destruct b;[now injection Loan|exfalso;exact (No _ _ eq_refl)]. }
      subst site. destruct Credit as
        (heap0 & entry & back & prefix & start & gap & By & Sub & Flag & Cut & Begin & At & Saved & Walk & Quiet).
      exists heap0,entry,back,prefix,start,(gap ++ [j]).
      split;[exact By|]. split;[exact Sub|]. split;[exact Flag|].
      split;[now rewrite Cut,app_assoc|]. split;[exact Begin|]. split;[exact At|]. split;[exact Saved|].
      split.
      * eapply one_more;[exact Walk|]. unfold stepP,select. rewrite Call,One,Do. reflexivity.
      * intros l val Bad. apply in_app_or in Bad. destruct Bad as [Hit|[Hit|Gone]].
        -- exact (Quiet _ _ Hit).
        -- exact (No _ _ Hit).
        -- exact Gone.
Qed.

Lemma loan_prefix : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall es y, List.length es <= n -> runs (initial i init) es y ->
  origin_of_loan i init n es y.
Proof.
  intros i init n Ready Ow Fit Earlier es y Len Run.
  enough (Follow : forall x fs z, runs x fs z -> forall pre,
    runs (initial i init) pre x -> List.length pre + List.length fs <= n ->
    origin_of_loan i init n pre x -> origin_of_loan i init n (pre ++ fs) z)
    by exact (Follow _ _ _ Run [] (Stay _ _ _ _) Len I).
  clear es y Len Run. intros * Path.
  induction Path as [x|[r v] j [t w] fs z Step Tail IH];intros pre Prefix Len Credit.
  - now rewrite app_nil_r.
  - cbn [List.length] in Len.
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i))
      (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia)
      (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & _ & View & _).
    replace (pre ++ j :: fs) with ((pre ++ [j]) ++ fs) by now rewrite <- app_assoc.
    exact (IH _ (one_more _ _ _ _ _ Prefix Step) ltac:(rewrite length_app;cbn [List.length];lia)
      (loan_record i init n pre r v d j t w ltac:(lia) Prefix
        (text_origin _ _ _ Ready Ow Fit Earlier pre r v ltac:(lia) Prefix) View Credit Step)).
Qed.
