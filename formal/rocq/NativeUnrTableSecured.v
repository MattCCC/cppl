From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableChecking
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeCxxLogic NativeUnrBufferSource NativeUnrTableQueries NativeUnrTableNatural
  NativeUnrTableRecorded NativeUnrTableBirth NativeUnrBufferDefinitions.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableRangeSteps NativeUnrTableRegionUpdate NativeUnrTableCopyReceipt.
From CppL Require Import NativeUnrTableLoanGuard.
From CppL Require NativeUnrTableCacheRegions.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Definition promised R b x :=
  forall fs t q, body x fs (AtClient t q) ->
  delivered b (AtClient t q) = true -> term_loan R t q.

Definition secured R active :=
  let '(b,x) := active in
  match x with
  | AtClient s p => b = true ->
      term_loan R s p /\ memory (node_store s) = memory (space R)
  | _ => promised R b x
  end.

Lemma guard_move : forall p e q, guarded p -> B.stepP p = Some (e,q) ->
  (exists l v, e = ChangeCell false l v) \/ (passive e /\ guarded q).
Proof.
  intros * ([|j es] & l & v & last & Run & Quiet) One;
    inversion Run as [|? f a fs ? Step Rest];subst;
    destruct (non_table_step_exact _ _ _ Step) as [_ Act];
    rewrite One in Act;injection Act as Eq To;subst e q.
  - left. now exists l,v.
  - right. inversion Quiet;subst. split;[assumption|].
    exists es,l,v,last. auto.
Qed.

Lemma passive_client : forall r v p e t w,
  stepP (r,v) = Some (e,(t,w)) -> passive e ->
  prepare r v = Some (fst r) /\ client_event (fst r) p e = fst r.
Proof.
  intros * Step Idle. split.
  - unfold prepare. destruct (copying r v) as [[[[[E src] l] z] ds]|] eqn:Copy;[|reflexivity].
    destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step) as [Acquire _]. subst e. contradiction.
  - destruct p as [E [tau [c K own h| | |]]];destruct e;try contradiction;try reflexivity;
      destruct Idle as [x ->];reflexivity.
Qed.

Lemma promise_next : forall R b x e y, promised R b x -> segment_step x = Some (e,y) ->
  secured (match y with AtClient s _ => save R s | _ => R end) (delivered b y,y).
Proof.
  intros * Guard Next. destruct y as [s p|E w ctx st|s p].
  - intros fs t q Run Armed. eapply Guard;[econstructor;eassumption|exact Armed].
  - intros fs t q Run Armed. eapply Guard;[econstructor;eassumption|exact Armed].
  - intro Armed. split;[exact (Guard _ _ _ (Move _ _ _ _ _ _ _ _ Next (Stay _ _ _ _)) Armed)|reflexivity].
Qed.

Lemma promised_before : forall i sigma, ready i ->
  forall pi pre u v d p s,
  forall limit, List.length pre < limit -> receivers_before i sigma limit ->
  runs (initial i sigma) pre (u,v) -> past_to i sigma pi d -> P.observes i v d ->
  earlier i sigma (List.length pre) -> owned_heap (fst u) ->
  calling v = Some p -> locate (fst u) p = Some s ->
  promised (fst u) (subscript p) (AtSite s p).
Proof.
  intros i sigma Ready pi pre u v d p s limit Lt Inputs Run Past View Earlier Owned Call Site.
  unfold promised. intros fs t q Path Armed.
  assert (Sub : subscript p = true).
  { unfold delivered in Armed. destruct (snd (snd q));try discriminate;assumption. }
  destruct (linked_before _ _ _ Ready Inputs _ _ _ _ _ _ Lt Run Past View Earlier Owned Call)
    as (tau & own & h & K & i0 & args & k & -> & -> & Base & Link).
  destruct (src own h) as [M c] eqn:Client.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (space (fst u)) as [D m] eqn:Heap.
  cbn [memory next] in Link. rewrite Sub in Armed.
  exact (subscript_loan i (fst u) tau own h K M c D m _ s fs t q Base Heap Small Link Sub Site Path Armed).
Qed.

Lemma promised_at_call : owned_receivers -> forall i sigma, ready i ->
  forall pi pre u v d p s,
  runs (initial i sigma) pre (u,v) -> past_to i sigma pi d -> P.observes i v d ->
  earlier i sigma (List.length pre) -> owned_heap (fst u) ->
  calling v = Some p -> locate (fst u) p = Some s ->
  promised (fst u) (subscript p) (AtSite s p).
Proof.
  intros Inputs i sigma Ready pi pre u v d p s.
  exact (promised_before _ _ Ready pi pre u v d p s _ (Nat.lt_succ_diag_r _)
    (prior_receivers Inputs _ _ Ready _)).
Qed.

Lemma secured_before_step : forall i sigma, ready i ->
  forall pi pre u v d e t w n0,
  forall limit, List.length pre < limit -> receivers_before i sigma limit ->
  runs (initial i sigma) pre (u,v) -> past_to i sigma pi d -> P.observes i v d ->
  earlier i sigma (List.length pre) -> owned_heap (fst u) ->
  in_text i sigma n0 u v -> secured (fst u) (A.active (fst v)) ->
  stepP (u,v) = Some (e,(t,w)) ->
  secured (fst t) (A.active (fst w)).
Proof.
  intros i sigma Ready pi pre u v d e t w n0 limit Lt Inputs Run Past View Earlier Owned Origin Guard Step.
  pose proof Step as Full. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. pose proof (loan_transition _ _ _ One) as Loan.
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    rewrite (no_copy_at_call u v p Call) in Do. injection Do as <-.
    pose proof (promised_before i sigma Ready pi pre u v d p s limit Lt Inputs Run Past View Earlier Owned Call Found) as Due.
    destruct (called _ _ Call) as (b & old & c & rs & num & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    destruct y as [[[b' seg] z notes replies] m].
    destruct (A.launch_text _ _ _ _ _ _ Loan) as [_ (E & wait & ctx & st & Eq')].
    subst seg. destruct (segment_step _) as [[ev segment']|] eqn:First;[|discriminate].
    injection Loan as -> <- ->. cbn [fst]. rewrite (finish_launch _ _ _ _ _ _ Table).
    exact (promise_next _ _ _ _ _ Due First).
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs num] n];[exact (False_rect _ Origin)| |].
    + assert (Keep : R = fst u).
      { destruct u as [R0 [[[l val]|] mark]];change (Some R0 = Some R) in Do;now injection Do. }
      subst R. cbn [fst A.active loan_step] in Loan.
      destruct (segment_step _) as [[ev segment']|] eqn:Inner;[|discriminate].
      destruct y as [[[b' target] z notes replies] ticks]. injection Loan as -> <- ->.
      cbn [fst]. erewrite finish_text by reflexivity. exact (promise_next _ _ _ _ _ Guard Inner).
    + pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      destruct y as [[[b' target] z notes replies] ticks].
      destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & Move).
      cbn [fst A.active loan_step] in Loan. rewrite Off,Move in Loan.
      destruct b.
      * destruct (Guard eq_refl) as [(Addr & Plain & Protected & Home) Space].
        destruct (guard_move _ _ _ Protected Move) as [(l & x & ->)|[Idle Tail]].
        -- destruct (write_through _ _ _) as [updated|];[|discriminate]. injection Loan as <- <-.
           intros Bad. discriminate.
        -- destruct (passive_client _ _ p _ _ _ Full Idle) as [Prep Still].
           rewrite Prep in Do. injection Do as <-.
           destruct j;try contradiction;injection Loan as <- <-;
             cbn [fst A.active finish_event returning_local commit];rewrite Still;intro;exact (conj (conj Addr (conj Plain (conj Tail Home))) Space).
      * injection Loan as <- <-. intros Bad. discriminate.
Qed.

Lemma secured_step : owned_receivers -> forall i sigma, ready i ->
  forall pi pre u v d e t w n0,
  runs (initial i sigma) pre (u,v) -> past_to i sigma pi d -> P.observes i v d ->
  earlier i sigma (List.length pre) -> owned_heap (fst u) ->
  in_text i sigma n0 u v -> secured (fst u) (A.active (fst v)) ->
  stepP (u,v) = Some (e,(t,w)) ->
  secured (fst t) (A.active (fst w)).
Proof.
  intros Inputs i sigma Ready pi pre u v d e t w n0.
  exact (secured_before_step _ _ Ready pi pre u v d e t w n0 _ (Nat.lt_succ_diag_r _)
    (prior_receivers Inputs _ _ Ready _)).
Qed.

Theorem secured_before : prior_change ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es r v, receivers_before i sigma (List.length es) -> earlier i sigma (List.length es) ->
  runs (initial i sigma) es (r,v) ->
  owned_heap (fst r) /\ secured (fst r) (A.active (fst v)).
Proof.
  intros Changed i sigma Ready Ow Fit es r v Inputs Earlier Run.
  assert (Kept : forall x fs y, runs x fs y -> forall pre pi d,
    runs (initial i sigma) pre x -> List.length pre + List.length fs <= List.length es ->
    past_to i sigma pi d -> P.observes i (snd x) d ->
    in_text i sigma (List.length es) (fst x) (snd x) ->
    owned_heap (fst (fst x)) -> secured (fst (fst x)) (A.active (fst (snd x))) ->
    owned_heap (fst (fst y)) /\ secured (fst (fst y)) (A.active (fst (snd y)))).
  { intros * Path. induction Path as [x|[u a] e [t w] fs y One Tail IH];
      intros pre pi d Prefix Bound Past View Orig Owned Guard;[now split|].
    cbn [List.length] in Bound.
    assert (Lt : List.length pre < List.length es) by lia.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One
      (Earlier pi pre u a d Lt Prefix Past View)) as (events & d' & Body & Seen & _).
    destruct (continued _ _ _ _ _ _ _ Ready Past Body) as [_ [rho Next]].
    apply (IH _ _ _ (one_more _ _ _ _ _ Prefix One)
      ltac:(rewrite length_app;cbn [List.length];lia) Next Seen
      (text_step _ _ _ pre _ _ _ _ _ _ Lt Prefix Orig View One)).
    - pose proof (numbered_run _ _ _ _ _ Prefix) as Numbered.
      destruct (ownership_step _ _ _ _ _ One Owned Numbered)
        as [Done|(s & Wrote & Eq)];[exact Done|].
      change (owned_heap (fst t)). rewrite Eq.
      destruct (saved_from _ _ _ _ _ _ _ _ Orig Wrote) as [[q Origin]|
        (old & p & q & l & z & Armed & _ & _ & _ & Put)].
      + exact (returned_before Changed _ _ _ _ _ _ Ready Ow Fit Inputs Earlier Origin Owned).
      + change (secured (fst u) (A.active (fst a))) in Guard. cbn [snd] in Armed. rewrite Armed in Guard.
        destruct (Guard eq_refl) as [(Addr & Plain & _) Space].
        exact (proj1 (proj1 (write_owned _ _ _ _ _ Owned (proj2 Numbered) Addr Plain Space Put))).
    - exact (secured_before_step i sigma Ready pi pre u a d e t w _ _ Lt Inputs Prefix Past View
        (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Orig Guard One). }
  exact (Kept _ _ _ Run [] (reply_at (actual i)) (begun i sigma) (Stay _ _ _ _) (Nat.le_refl _)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit) I initially_owned ltac:(intro Bad;discriminate)).
Qed.

Theorem secured_prefix : owned_receivers -> prior_change ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es r v, earlier i sigma (List.length es) ->
  runs (initial i sigma) es (r,v) ->
  owned_heap (fst r) /\ secured (fst r) (A.active (fst v)).
Proof.
  intros Inputs Changed i sigma Ready Ow Fit es r v.
  exact (secured_before Changed _ _ Ready Ow Fit es r v (prior_receivers Inputs _ _ Ready _)).
Qed.

Theorem secured_run : owned_receivers -> changed_returns ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es r v, earlier i sigma (List.length es) ->
  runs (initial i sigma) es (r,v) ->
  owned_heap (fst r) /\ secured (fst r) (A.active (fst v)).
Proof. intros Inputs Changed. exact (secured_prefix Inputs (before_change Changed)). Qed.

Theorem written_from_returns : owned_receivers -> changed_returns -> written_refs.
Proof.
  intros Inputs Changed i sigma Ready Ow Fit pre u v old p l x q t w s Run Armed Off Move Write Step Earlier Owned.
  destruct (secured_run Inputs Changed i sigma Ready Ow Fit _ _ _ Earlier Run) as [_ Guard].
  rewrite Armed in Guard. destruct (Guard eq_refl) as [(Addr & Plain & _) Same].
  exact (proj1 (proj1 (write_owned _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Run)) Addr Plain Same Write))).
Qed.

Theorem from_ownership : owned_receivers -> NativeUnrTableCacheRegions.cache_at_put -> m7 host.
Proof.
  intros Inputs Typed.
  exact (NativeUnrTableCacheRegions.from_storage Inputs Typed
    (written_from_returns Inputs (NativeUnrTableTermRegions.changes_from_puts
      (NativeUnrTableCacheRegions.insertion_storage Typed)))).
Qed.

(* Inspect only the empty tables actually launched in this run.
   Once a row is present the physical ownership proof identifies the cache. *)
Definition empty_at_launch := forall i sigma, ready i ->
  forall pi pre u v tau own h K cmd,
  let R := fst u in let p := at_host i tau own h cmd K in
  let state := src own h in let d := (tau,Running cmd K state) in
  runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length pre) -> owned_heap R ->
  linked R (memory state) (next state) (memory (space R)) cmd ->
  NativeUnrTableTermRegions.putting cmd = true ->
  NativeUnrTableCacheRegions.empty_cache (memory state) cmd.

Theorem saved_for : empty_at_launch ->
  forall i sigma, ready i ->
  forall pi pre u v tau own h K cmd s es t q,
  let R := fst u in let p := at_host i tau own h cmd K in
  let state := src own h in let d := (tau,Running cmd K state) in
  runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length pre) ->
  linked R (memory state) (next state) (memory (space R)) cmd ->
  locate R p = Some s -> body (AtSite s p) es (AtClient t q) ->
  owned_heap R -> NativeUnrTableCacheRegions.affects_only R t cmd.
Proof.
  intros Empty i sigma Ready pi pre u v tau own h K cmd s es t q R p state d
    Run Call Past View Earlier Link Found Path Owned.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (mutates cmd) eqn:Change.
  2: { unfold d in View. destruct state as [M c]. unfold R in *.
       destruct (space (fst u)) as [D m] eqn:Mem.
       apply NativeUnrTableCacheRegions.affects_ordinary, unchanged_ordinary;[exact Owned|].
       rewrite Mem. exact (read_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Mem Small Link Change Found Path). }
  destruct (NativeUnrTableTermRegions.putting cmd) eqn:Put.
  - pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Run Call Past View Earlier Owned Link Put) as Typed.
    fold state in Typed. unfold d in View. destruct state as [M c]. unfold R in *.
    destruct (space (fst u)) as [D m] eqn:Mem.
    exact (NativeUnrTableCacheRegions.insert_here _ _ _ _ _ _ M c _ _ _ _ _ _ _
      Typed View Mem Small Link Put Found Path Owned).
  - unfold d in View. destruct state as [M c]. apply NativeUnrTableCacheRegions.affects_ordinary.
    exact (NativeUnrTableTermRegions.terms_or_insert _ _ _ _ _ _ M c _ _ _ _ _
      View Small Link Change Put Found Path Owned).
Qed.

Theorem saved_change : empty_at_launch -> prior_effect (fun R t => saves_except R t (slot t)).
Proof.
  intros Empty i sigma Ready pi pre u v tau own h K cmd s es t q R p state d
    Run Call Past View Earlier Link _ Found Path Owned.
  exact (proj1 (saved_for Empty _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Run Call Past View Earlier
    Link Found Path Owned)).
Qed.

Lemma storage_at_launch : empty_at_launch -> prior_change.
Proof.
  intros Empty i sigma Ready pi pre u v tau own h K cmd s es t q R p state d
    Run Call Past View Earlier Link Change Found Path Owned.
  exact (proj1 (saved_change Empty _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Run Call Past View
    Earlier Link Change Found Path Owned)).
Qed.

Theorem from_launches : owned_receivers -> empty_at_launch -> m7 host.
Proof.
  intros Inputs Empty. apply from_receivers,receiver_induction.
  intros i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier.
  apply (Inputs _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier).
  destruct View as (_ & Ow & Fit & _).
  exact (proj1 (secured_prefix Inputs (storage_at_launch Empty) _ _ Ready Ow Fit _ _ _ Earlier Run)).
Qed.
