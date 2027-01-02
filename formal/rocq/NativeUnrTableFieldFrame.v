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
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require NativeUnrTableCacheOrigin NativeUnrTableBuilder NativeUnrTableStable NativeUnrOpaque NativeCxxOperands NativeUnrBufferAgreement NativeUnrBufferClient.
From CppL Require Import NativeUnrTableRevisit NativeUnrBufferJoin.
From CppL Require Import NativeUnrTableWriteFrame.
From CppL Require Import NativeUnrTableLoanGuard NativeUnrTableChangedStep NativeUnrTableBufferFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).


Lemma loan_separate_from : forall R s p l x t a f q,
  owned_heap R -> term_loan R s p -> memory (node_store s) = store R ->
  write_through s l x = Some t ->
  addresses R (field a f) = Some q -> (f <> F_terms \/ root (receiver s) <> a) -> slot t <> q.
Proof.
  intros * Own (Got & _ & _ & Home) Space Put Addr Apart Same.
  pose proof (directory_owned _ Own) as Unique.
  destruct (receiver_table _ _ _ Unique Got) as (g & tree & Table).
  rewrite <- Space in Table.
  destruct (write_nodes _ _ _ _ _ _ Put Table) as (n & _ & _ & _ & Slot).
  rewrite <- Same, Slot in Addr.
  destruct Apart as [Apart|Away].
  2: { apply Away. exact (same_root _ _ (slot_unique _ _ _ _ Unique Addr Got)). }
  pose proof (place_paths _ _ (slot_unique _ _ _ _ Unique Addr Got)) as Eq.
  change (NativeCxxValue.path (receiver s) = [PField f]) in Eq.
  destruct Home as [Path|Path];rewrite Path in Eq;[discriminate|apply Apart;now injection Eq].
Qed.

Lemma loan_separate : forall R s p l x t a f q,
  owned_heap R -> term_loan R s p -> memory (node_store s) = store R ->
  write_through s l x = Some t ->
  addresses R (field a f) = Some q -> f <> F_terms -> slot t <> q.
Proof.
  intros * Own Loan Space Put Addr Apart.
  exact (loan_separate_from _ _ _ _ _ _ _ _ _ Own Loan Space Put Addr (or_introl Apart)).
Qed.

Definition field_kept a f (v w : P.point) :=
  match snd (A.active (fst v)),snd (A.active (fst w)) with
  | AtText _ _ _ _,AtClient _ back =>
      forall T, keeps_field (client_memory (A.client_point (fst v))) (client_memory back) a f T
  | _,_ => True
  end.

Definition member_saved i sigma n p R (w : P.point) back :=
  exists prefix u v tau own h K id args k site fs returned,
    let cmd := Invoke id args k in let start := at_host i tau own h cmd K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,v) /\ calling v = Some start /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned back) /\
    mutates cmd = true /\ writes_at (memory (src own h)) cmd p /\
    snd (A.active (fst w)) = AtClient returned back /\ R = save (fst u) returned.

Lemma slot_field : forall R p a f q,
  owned_heap R -> addresses R (field a f) = Some q -> addresses R p = Some q ->
  own_object p -> p = field a f.
Proof.
  intros * Owned Addr Other [Plain _].
  pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Other) as Same.
  pose proof (place_paths _ _ Same) as Path. pose proof (same_root _ _ Same) as Root.
  destruct p as [b ver path]. cbn [root version NativeCxxValue.path] in *.
  subst b ver path. reflexivity.
Qed.

Lemma client_or_member : forall r v e t w,
  stepP (r,v) = Some (e,(t,w)) ->
  ((forall a, outside_cache a v w /\ text_preserves a v w) /\ (forall a f, field_kept a f v w) /\ (forall s, writes_site v e w s -> exists old p, A.active (fst v) = (true,AtClient old p))) \/
  exists s, writes_site v e w s /\ fst t = save (fst r) s /\
    (exists b E waiting ctx st, A.active (fst v) = (b,AtText E waiting ctx st)).
Proof.
  intros * Step. unfold outside_cache,text_preserves,preserves_map,field_kept,writes_site.
  destruct (A.active (fst v)) as [b [s p|E waiting ctx st|s p]] eqn:Here.
  1,3: destruct b;(left;split;[intros;exact (conj I I)|];split;[intros;exact I|intros dst (pt & _ & Hit);try contradiction;
      do 2 eexists;reflexivity]).
  destruct (A.active (fst w)) as [b' [u q|E' wait' ctx' st'|u q]] eqn:Next.
  1,2: left;split;[intros;exact (conj I I)|];split;[intros;exact I|intros dst (pt & Hit & _);discriminate].
  right. exists u.
  assert (Pick : select (fst r) v = Some v).
  { unfold select,calling. destruct v as [[active client notes policy] num].
    cbn [fst A.active] in Here. subst active. now destruct num. }
  assert (Prep : prepare r v = Some (fst r)).
  { unfold prepare,copying. rewrite Here. now destruct (fst (snd r)) as [[l x]|]. }
  unfold stepP in Step. rewrite Pick,Prep in Step.
  destruct (P.stepP v) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as -> <- <-. split.
  - exists q. split;[reflexivity|].
    pose proof (loan_transition _ _ _ Move) as Loan.
    rewrite Here,Next in Loan. cbn [loan_step segment_step] in Loan.
    destruct (table_step E ctx st) as [[j final]|] eqn:One;[|discriminate].
    unfold deliver in Loan. destruct (receive E waiting final) as [[x y']|] eqn:Back;[|discriminate].
    injection Loan as -> _ -> ->. destruct b;exists final;now split.
  - split.
    { cbn [fst]. erewrite finish_text by now rewrite Here. unfold commit. now rewrite Here,Next. }
    exists b,E,waiting,ctx,st. reflexivity.
Qed.

(* The member branch retains the caller.  This identifies not just the
   receiver that was saved but the invocation that could have changed it. *)
Definition text_write i a f (v : P.point) :=
  exists b E wait ctx st tau own h K id args k,
    A.active (fst v) = (b,AtText E wait ctx st) /\
    A.client_point (fst v) = at_host i tau own h (Invoke id args k) K /\
    mutates (Invoke id args k) = true /\
    writes_at (memory (src own h)) (Invoke id args k) (field a f).

Theorem field_change_away : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w a f q,
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> addresses (fst r) (field a f) = Some q ->
  (forall s p, A.active (fst v) = (true,AtClient s p) -> f <> F_terms \/ root (receiver s) <> a) ->
  (field_kept a f v w /\ forall s, writes_site v e w s ->
    slot s <> q \/ memory (node_store s) = store (fst r)) \/
  text_write i a f v /\
   exists back, member_saved i sigma n (field a f) (fst t) w back.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w a f q Lt Run Step Start Apart.
  destruct (client_or_member _ _ _ _ _ Step) as [[_ [Kept Client]]|(s & Write & Save & b & E & wait & ctx & st & Text)].
  { left. split;[apply Kept|]. intros s Write. left.
    destruct (Client s Write) as (old & p & On).
    destruct Write as (back & After & How). rewrite On in How.
    destruct How as (l & x & _ & _ & _ & Put).
    assert (Prev : receivers_before i sigma (List.length pre)).
    { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
    destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r v Prev
      (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned Guard].
    rewrite On in Guard. destruct (Guard eq_refl) as [Loan Same].
    exact (loan_separate_from _ _ _ _ _ _ _ _ _ Owned Loan Same Put Start (Apart old p On)). }
  assert (Unique : forall site, writes_site v e w site -> s = site).
  { destruct Write as (back & After & _). intros site (other & End & _).
    rewrite After in End. now injection End. }
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
  destruct Write as (back & After & How).
  unfold in_text in Source. rewrite Text in Source,How.
  assert (Receive : exists final, table_step E ctx st = Some (e,final) /\
         receive E wait final = Some (s,back)) by (destruct b;exact How).
  destruct Receive as (final & One & Back).
  assert (End : segment_step (AtText E wait ctx st) = Some (e,AtClient s back)).
  { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Back. }
  destruct Source as (prefix & u & node & site & events & Short & Head & Mem & Call & Found & Course).
  destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
    as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
  rewrite Caller in Call,Found,Course,Base.
  pose proof (include_return _ _ _ _ _ Course End) as Path.
  rewrite <- Mem in Start,Found,Save.
  pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
  destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (mutates (Invoke id args k)) eqn:Mut.
  - destruct (write_footprint i (fst u) tau own h K M c D _ site events E wait ctx st final s back
      Base Link Mut Found Course Back) as (p & Addr & Obj & Edit & Rest).
    destruct (Nat.eq_dec (slot s) q) as [Eq|Other].
    + rewrite Eq in Addr. pose proof (slot_field _ _ _ _ _ Owned Start Addr Obj) as Same. subst p.
      right. split.
      { exists b,E,wait,ctx,st,tau,own,h,K,id,args,k. rewrite Client.
        exact (conj Text (conj Caller (conj Mut Edit))). }
      exists back,prefix,u,node,tau,own,h,K,id,args,k,site,(events ++ [e]),s.
      cbn zeta. rewrite Client.
      exact (conj Short (conj Head (conj Call (conj Found (conj Path (conj Mut
        (conj Edit (conj After Save)))))))).
    + left. split.
      * unfold field_kept. rewrite Text,After,Caller. cbn [snd client_memory]. rewrite Client.
        intros T. apply Rest. intros Eq. subst p. rewrite Start in Addr. injection Addr as Eq. exact (Other (eq_sym Eq)).
      * intros x Wrote. left. now rewrite <- (Unique _ Wrote).
  - destruct (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Mut Found Path) as [Nodes Keep].
    left. split.
    + unfold field_kept. rewrite Text,After,Caller. cbn [snd client_memory]. rewrite Client,Keep.
      intros T rs H. exact H.
    + intros x Wrote. right. rewrite <- (Unique _ Wrote), <- Mem, Heap. exact Nodes.
Qed.

Theorem field_change_at : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w a f q,
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> addresses (fst r) (field a f) = Some q -> f <> F_terms ->
  (field_kept a f v w /\ forall s, writes_site v e w s ->
    slot s <> q \/ memory (node_store s) = store (fst r)) \/
  text_write i a f v /\
   exists back, member_saved i sigma n (field a f) (fst t) w back.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w a f q Lt Run Step Start Apart.
  exact (field_change_away Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w a f q
    Lt Run Step Start (fun _ _ _ => or_introl Apart)).
Qed.

Theorem field_change : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w a f q,
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> addresses (fst r) (field a f) = Some q -> f <> F_terms ->
  (field_kept a f v w /\ forall s, writes_site v e w s ->
    slot s <> q \/ memory (node_store s) = store (fst r)) \/
  exists back, member_saved i sigma n (field a f) (fst t) w back.
Proof.
  intro Empty. intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step Start Apart.
  destruct (field_change_at Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ Lt Run Step Start Apart)
    as [Kept|[_ Saved]];[now left|now right].
Qed.

Definition field_window a f q x es :=
  passes_table (field a f) q x es /\
  forall pre y j out post, es = pre ++ j :: post -> runs x pre y ->
    stepP y = Some (j,out) -> field_kept a f (snd y) (snd out).

Theorem field_interval_at : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre pi d a f q, runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n ->
  past_to i sigma pi d -> P.observes i (snd x) d ->
  a < count d -> f <> F_terms ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last)) ->
  addresses (fst (fst x)) (field a f) = Some q ->
  field_window a f q x es \/
  (exists trail node later, es = trail ++ later /\ runs x trail node /\ text_write i a f (snd node)) /\
  exists prefix y post back, es = prefix ++ post /\ runs x prefix y /\ runs y post z /\
    addresses (fst (fst y)) (field a f) = Some q /\
    member_saved i sigma n (field a f) (fst (fst y)) (snd y) back /\
    field_window a f q y post.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z Path.
  induction Path as [x|[r v] e [u w] fs z One Tail IH];
    intros pre pi d a f q Prefix Len Past View Old Apart Live Addr.
  - left. split;intros [|] * Eq;discriminate.
  - cbn [List.length] in Len.
    pose proof (Earlier pi pre r v d ltac:(lia) Prefix Past View) as Can.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One Can) as (events & d' & Way & Next & Quiet).
    destruct (continued _ _ _ _ _ _ _ Ready Past Way) as [Le [theta Moved]].
    pose proof (one_more _ _ _ _ _ Prefix One) as Through.
    assert (Bound : List.length (pre ++ [e]) + List.length fs <= n)
      by (rewrite length_app;cbn [List.length];lia).
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Tail _ _ _ Through Bound Moved Next)
      as (rho & last & _ & End & Keep).
    pose proof (proj1 (Keep a (Nat.lt_le_trans _ _ _ Old Le) (Live _ End))) as Alive.
    pose proof (live_step _ _ _ _ _ _ _ _ _ _ _ _ f Ready Past View One Way Quiet Old Alive Apart) as Same.
    assert (Here : addresses (fst u) (field a f) = Some q) by (rewrite Same;exact Addr).
    destruct (IH _ _ _ a f q Through Bound Moved Next (Nat.lt_le_trans _ _ _ Old Le) Apart Live Here)
       as [Safe|[(trail & node & later & Split & Before & Write) (prior & y & post & back & Parts & Part & Rest)]].
    2: { right. split.
         - exists (e::trail),node,later. split;[now rewrite Split|].
           split;[econstructor;eassumption|exact Write].
         - exists (e::prior),y,post,back. split;[now rewrite Parts|].
         split;[econstructor;eassumption|exact Rest]. }
    destruct (field_change_at Empty _ _ _ Ready Ow Fit Earlier Inputs pre r v e u w a f q ltac:(lia)
      Prefix One Addr Apart) as [[Kept Flat]|[Write [back Receipt]]].
    2: { right. split.
         - exists [],(r,v),(e::fs). exact (conj eq_refl (conj (Stay _ _ _ _) Write)).
         - exists [e],(u,w),fs,back.
         exact (conj eq_refl (conj (Move _ _ _ _ _ _ _ _ One (Stay _ _ _ _))
           (conj Tail (conj Here (conj Receipt Safe))))). }
    assert (All : forall before y j out post, e::fs = before ++ j::post -> runs (r,v) before y ->
        stepP y = Some (j,out) ->
        leaves_table (field a f) (fst (fst y)) (snd y) j (fst (fst out)) (snd out) q /\
        field_kept a f (snd y) (snd out)).
    { intros [|first before] y j out post Eq Walk Step.
      - inversion Walk;subst. injection Eq as <- <-. rewrite One in Step. injection Step as <-.
        split;[|exact Kept]. split;[right;exists a,f;exact (conj eq_refl (conj Apart Here))|exact Flat].
      - inversion Walk as [|? j' nextPoint tail ? Step0 Steps];subst. rewrite One in Step0.
        injection Step0 as <- <-. injection Eq as Eq. split.
        + exact (proj1 Safe before y j out post Eq Steps Step).
        + exact (proj2 Safe before y j out post Eq Steps Step). }
    left. split;intros before y j out post Eq Walk Step.
    + exact (proj1 (All _ _ _ _ _ Eq Walk Step)).
    + exact (proj2 (All _ _ _ _ _ Eq Walk Step)).
Qed.

Theorem field_interval : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre pi d a f q, runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n ->
  past_to i sigma pi d -> P.observes i (snd x) d ->
  a < count d -> f <> F_terms ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last)) ->
  addresses (fst (fst x)) (field a f) = Some q ->
  field_window a f q x es \/
  exists prefix y post back, es = prefix ++ post /\ runs x prefix y /\ runs y post z /\
    addresses (fst (fst y)) (field a f) = Some q /\
    member_saved i sigma n (field a f) (fst (fst y)) (snd y) back /\
    field_window a f q y post.
Proof.
  intro Empty. intros * Ready Ow Fit Earlier Inputs. intros * Path. intros * Prefix Len Past View Old Apart Live Addr.
  destruct (field_interval_at Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Path _ _ _ _ _ _
    Prefix Len Past View Old Apart Live Addr) as [Safe|[_ Receipt]];[now left|now right].
Qed.
