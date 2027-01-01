From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableCopiedRows NativeUnrTableRowAccess
  NativeUnrTableSorted NativeUnrTableRouting NativeUnrTableRequests
  NativeUnrTableReceivers NativeUnrTableSecured NativeUnrTableChecking NativeUnrTableAllocation
  NativeUnrTableDonors.
From CppL Require NativeUnrBufferSource.
From CppL Require NativeUnrDefinitionLoads NativeUnrBufferCountOrigin NativeUnrTableCacheTag
  NativeUnrScenarios.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

(* At a first failing request the caller can use the impossibility of
   any valid row origin. Only the finite step/exit test below eliminates
   a double negation. *)
Definition no_failed_request :=
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   ~ row_origin i init n (fst r) cmd s -> False).

Local Lemma receiver_at : no_failed_request ->
  forall i init, ready i -> forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  let d := (tau,Running cmd K s) in let n := List.length es in
  runs (initial i init) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  past_to i init pi d -> B.observes i p d -> earlier i init n -> owned_heap (fst r) ->
  receivers_before i init n -> ~ ~ local_attachment i (fst r) cmd s.
Proof.
  intros Resolve i init Ready pi es r b site u tau cmd K own h p s d n
    Run Past View Earlier Owned Prior Missing.
  pose proof View as (_ & Ow & Fit & _ & G & Lead & _).
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  assert (NoRow : ~ row_origin i init n (fst r) cmd s).
  { intros Source. apply Missing.
    exact (receive_row Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ Past Source). }
  assert (First : forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l).
  { intros l Seen Again.
    pose proof (known_size Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ Again) as Valid.
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Seen Valid) as Link.
    destruct cmd;try discriminate Seen. apply Missing. intros _ _ _ _. exact Link. }
  destruct (request_if_needed i init Ready pi es r b site u tau cmd K own h Run Past View)
    as [Done|Request];[exact (Missing Done)|].
  destruct (NativeUnrDefinitionLoads.open_checks i G tau cmd K s Ow Lead init n (fst r) Request)
    as (ctx & im & Eq & Room). subst i.
  refine (Resolve ctx im init Ready Room pi es r b site u tau cmd K own h
    Run Past View Earlier Owned First Request Prior _ NoRow).
  destruct cmd;cbn [requests_rows] in Request;try contradiction.
  - destruct Request as (v & l & x & ds & k1 & events & data & node & t & w & tick & held & mem & frames &
      _ & _ & _ & Outside & _). exact (Outside I).
  - destruct (classify_request _ _ _ _ Ready Ow Fit Earlier r b site u tau
      (Invoke i args k) K own h Run eq_refl (proj1 Request)) as [Read|Remaining].
    + exfalso. exact (NoRow Read).
    + exact Remaining.
Qed.

Local Lemma same_run : forall x es y, runs x es y ->
  forall fs z, runs x fs z -> List.length es = List.length fs -> y = z.
Proof.
  intros x es y Run. induction Run as [x|x j v es y One Tail IH];intros fs z Other Len;
    inversion Other as [|u e w hs t Step More];subst;try discriminate.
  - reflexivity.
  - rewrite One in Step. injection Step as <- <-.
    exact (IH _ _ More (Nat.succ_inj _ _ Len)).
Qed.

(* At a fixed depth all reachable receiver tests have the same physical
   endpoint. A putative failure on the next prefix therefore refutes one
   particular attachment, even when a read involves higher-order states. *)
Local Lemma prior_cases : no_failed_request -> forall i init,
  ready i -> owed i -> fit (environment i) -> forall n,
  ~ ~ (receivers_before i init n /\ earlier i init n).
Proof.
  intros Resolve i init Ready Ow Fit n. induction n as [|n IH];intros Bad.
  - apply Bad. split;[intros es Lt;lia|intros pi pre r v d Lt;lia].
  - apply IH. intros [Prior Earlier].
    assert (Use : receivers_before i init (S n) -> False).
    { intros All. apply Bad. split;[exact All|].
      intros pi pre r v d Lt Run Past View p Called.
      pose proof (prior_dispatch _ _ _ _ Earlier (le_S_n _ _ Lt)) as Short.
      assert (Before : receivers_before i init (List.length pre)).
      { intros es l. exact (Prior es (Nat.lt_le_trans _ _ _ l (le_S_n _ _ Lt))). }
      pose proof (proj1 (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache)
        _ _ Ready Ow Fit pre r v Before Short Run)) as Owned.
      destruct (linked_before i init _ Ready All pi pre r v d p Lt Run Past View Short Owned Called)
        as (tau & own & mem & K & j & args & k & -> & -> & Base & Link).
      destruct (src own mem) as [M c] eqn:Client.
      pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Low.
      destruct (space (fst r)) as [D m] eqn:Heap. cbn [memory next] in Link.
      exact (dispatch_linked i init pi (fst r) tau own mem K M c D m _ Ready Past Base Heap Low Link). }
    apply Use. intros es Lt pi r b site u tau cmd K own h p d Run Past View Before Owned.
    destruct (Nat.eq_dec (List.length es) n) as [Len|Diff].
    2: { exact (Prior es ltac:(lia) pi r b site u tau cmd K own h Run Past View Before Owned). }
    exfalso. refine (receiver_at Resolve i init Ready pi es r b site u tau cmd K own h
      Run Past View Before Owned ltac:(now rewrite Len) _).
    intros Held. apply Use. intros fs Bound theta t a old v rho code J held mem q z Other Reached Seen Short Heap.
    destruct (Nat.eq_dec (List.length fs) n) as [Eq|Different].
    + pose proof (same_run _ _ _ Run _ _ Other (eq_trans Len (eq_sym Eq))) as Same.
      inversion Same;subst. exact Held.
    + exact (Prior fs ltac:(lia) theta t a old v rho code J held mem Other Reached Seen Short Heap).
Qed.

Theorem command_progress : no_failed_request ->
  forall i init, ready i -> owed i -> fit (environment i) -> forall pi es r v d,
  runs (initial i init) es (r,v) -> past_to i init pi d -> observes i (r,v) d ->
  stepP (r,v) <> None \/ exitP (r,v) <> None.
Proof.
  intros Resolve i init Ready Ow Fit pi es r v d Run Past View.
  destruct (stepP (r,v)) eqn:Stop;[left;discriminate|right].
  intros Bad. apply (prior_cases Resolve i init Ready Ow Fit (S (List.length es))).
  intros [_ Earlier].
  pose proof (Earlier pi es r v d (Nat.lt_succ_diag_r _) Run Past (proj1 View)) as Can.
  destruct (prepare r v) as [t|] eqn:Prepared.
  - destruct (stops_exit _ _ _ _ (proj1 View) Stop Can (ex_intro _ t Prepared)
      (stored_reference v (proj2 View))) as [o Exit]. change (exitP (r,v) = Some o) in Exit. rewrite Bad in Exit. discriminate.
  - destruct (before_last _ _ _ Run) as [Eq|(pre & [a b] & e & Path & Step)].
    + inversion Eq;subst. discriminate Prepared.
    + apply (prior_cases Resolve i init Ready Ow Fit (S (List.length pre))). intros [Prior Before].
      assert (Supply : supplied_copy r v).
      { intros E mem l x ds Copy.
        destruct (before_copy NativeUnrTableCacheTag.launched_cache i init _ Ready Ow Fit Before Prior
          pre a b e r v E mem l x ds (Nat.lt_succ_diag_r _) Path Step Copy)
          as (rows & Read & Owner & Many & Cost).
        exact (located_donor _ _ _ _ _ _ (run_shape _ _ _ _ _ Run)
          (proj2 (numbered_run _ _ _ _ _ Run)) Read Owner Many Cost). }
      destruct (prepared _ _ Supply) as [t Done]. rewrite Prepared in Done. discriminate.
Qed.

From CppL Require Import NativeSourceOctets KernelEntry NativeKernelSourceDispatch NativeUnrAnswering
  NativeUnrBufferJoin NativeUnrTableInput.
From CppL Require NativeUnrClosed NativeUnrHostWithin NativeUnrIntegrated NativeUnrBufferClosed
  NativeUnrBufferDefinitions.

Local Lemma matched_exit : no_failed_request -> forall f s, start sorted_table source_octets f s ->
  exists es r v o, NativeUnrTarget.path sorted_table s es (Within point (r,v)) /\
    observe_exit sorted_table (Within point (r,v)) = Some o.
Proof.
  intros Resolve f s Start.
  pose proof Start as (checker & i & init & pi & _ & _ & Ow & Fit & M & Match & ->).
  pose proof (NativeUnrIntegrated.matching_history point stepP exitP initial observes clock
    policy below reflects fit (fun i y d o View => P.exits i (snd y) d o (proj1 View)) _ M) as Made.
  pose proof (NativeUnrHostWithin.owed_history _ Ow Made) as Ready.
  destruct (finishes point stepP _ (proj1 Match)) as (es & [r v] & Run & Stop).
  destruct (proj2 Match _ _ Run) as (gs & d & View & Reached & _).
  destruct (command_progress Resolve _ _ Ready Ow Fit pi es r v d Run Reached View)
    as [Bad|Exit];[contradiction|].
  destruct (exitP (r,v)) as [o|] eqn:End;[|contradiction].
  exists (NativeUnrTarget.Action Control :: es),r,v,o. split;[|exact End].
  apply (proj2 (same_table_paths _ _ Start _ _)).
  exact (call_path point stepP exitP initial observes clock policy below reflects fit i init pi es (r,v) Run).
Qed.

(* Supply the two public labels. Definition and gap calls have no
   OrderedTable launch. All matched starts, including ordinary checks,
   are covered independently by matched_exit. *)
Local Lemma first_label : forall i, owed i -> fit (environment i) ->
  (forall c im, i <> Check c im) -> ready i ->
  context_given i = NativeKernelEncoding.enc_context [] None ->
  exists s, start sorted_table source_octets (symbol i) s.
Proof.
  intros i Ow Fit Other Ready FreshContext.
  set (init := fun _ : nat => 0).
  assert (SomeLabel : exists pi,
    matching point stepP initial observes clock policy below reflects i init pi).
  { refine (adaptive_shadow drawing reply event count (stepping i) (amiss strays) point event stepP
      (observes i) clock policy below reflects (local strays i) below_ends
      (fun y d View => P.on_time i (snd y) d (proj1 View)) (initial i init) (begun i init)
      _ _ (fun pi => proj1 (call_paces i init Ready pi)) _).
    - intros pi es [r v] d e [t w] Run Past View Step.
      assert (Can : launchable i (fst r) v d).
      { intros p Called.
        destruct (called _ _ Called) as (b & s & a & rs & u & -> & Table).
        pose proof (proj1 View) as Seen.
        change (B.observes i a d /\ a = p /\ rs = []) in Seen.
        destruct Seen as [Base [-> ->]].
        pose proof (calls_on_checks i p d Base Table) as Check.
        destruct p as [E [tau raw]]. destruct raw as [c K own h| | |];try discriminate.
        destruct c;try discriminate.
        pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
        pose proof (running_source i tau own h (Invoke i0 args k) K _ Base) as Eq. subst d.
        destruct (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past Base Table Check) as [Form Search].
        pose proof Base as (_ & _ & _ & _ & G & Lead & _).
        destruct (NativeUnrDefinitionLoads.open_checks i G tau (Invoke i0 args k) K (src own h)
          Ow Lead init (List.length es) (fst r) (conj Table (conj Check (conj Form Search))))
          as (ctx & im & Eq & _). exfalso. exact (Other ctx im Eq). }
      pose proof (carry_loan i r v d e t w View Step Can) as Paid.
      destruct (simulated _ _ _ _ _ _ _ (proj1 View) Step Can)
        as [Bad|[[End Less]|(fs & d' & More & Text & Back & Same)]].
      + left. exact Bad.
      + right. left. exact (conj (conj End Paid) Less).
      + right. right. exists fs,d'. exact (conj More (conj Text (conj (conj Back Paid) Same))).
    - split;[apply P.first;assumption|intros Bad;discriminate].
    - intros pi d Re [L|S];[exact (proj2 (call_paces i init Ready pi) d Re L)|].
      exact (NativeUnrBufferClosed.buffer_stays i init pi d Ready Re S). }
  destruct SomeLabel as [pi Match].
  exists (Calling point i init pi).
  refine (may_enter point stepP exitP initial observes clock policy below reflects fit
    i init pi Ow Fit _ Match).
  rewrite FreshContext. constructor.
Qed.

Theorem table_by_progress : no_failed_request -> m7 sorted_table.
Proof.
  intro Resolve. split.
  - intros f Public. split.
    + destruct Public as [->| ->].
      * destruct NativeUnrScenarios.gap_in_goal_refused as (_ & _ & im & es & t & v & Start & _).
        destruct (NativeUnrClosed.beginnings _ _ (Start (fun _ => 0))) as (i & sigma & Eq & _ & Ow & _).
        unfold NativeUnrClosed.before_call in Eq. inversion Eq; subst.
        apply (first_label (CheckGap NativeUnrScenarios.gap_in_goal im) Ow plain_fit);
          [intros;discriminate|apply owed_ready;[assumption|constructor]|reflexivity].
      * apply (first_label (Define NativeUnrClosed.offer) NativeUnrClosed.offer_owed plain_fit);
          [intros;discriminate|apply owed_ready;[exact NativeUnrClosed.offer_owed|constructor]|reflexivity].
    + intros s Start. destruct (matched_exit Resolve _ _ Start) as (es & r & v & o & Path & Exit).
      exact (proj1 (entry_at_exit _ _ _ _ _ _ Start Path Exit)).
  - split;intros c im s Start Args Call;
      destruct (matched_exit Resolve _ _ Start) as (es & r & v & o & Path & Exit);
      destruct (entry_at_exit _ _ _ _ _ _ Start Path Exit) as (_ & Checks & Gaps & _).
    + exact (Checks c im Args Call).
    + exact (Gaps c im Args Call).
Qed.
