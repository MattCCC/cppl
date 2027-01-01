(* The first check after a definition. Age is recovered from the
   actual checking caller. The receiver can also be passed by value. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelObjects NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelPublicStack
  NativeKernelLent NativeKernelLentDefine NativeKernelLentCheck NativeKernelReachedTokens
  NativeKernelCallPoints NativeKernelCapabilityMembers NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrHost NativeUnrClosed NativeUnrRevisionHistory
  NativeUnrLocation NativeUnrMemberHistory NativeUnrPublicationHistory NativeUnrRepeatedPublication
  NativeUnrImportedHistory NativeUnrFreshHost NativeUnrIntegrated.
From CppL Require NativeUnrOwnedPublication NativeUnrPublicationReturn NativeUnrCallerHistory.
Module Hist := NativeUnrCallerHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Lemma stack_age : forall M n, stacked n M -> aged n (map fst M).
Proof.
  induction M as [|[a c] M IH]; intros n H; [exact I|].
  exact (conj (proj1 H) (IH a (proj2 H))).
Qed.

(* Freshness was established at the reserved clock, even if the
   incoming clock was reset. A later live stack gives its object order
   back to the earlier store, whose top address is already bounded. *)
Lemma earlier_stack : forall s t prior, below (next s) (memory s) ->
  store_objects t = store_objects s -> live t -> reached (bring_in s prior).
Proof.
  intros s t prior Low Frame Live.
  pose proof (stack_age _ _ Live) as Age. change (aged (next t) (store_objects t)) in Age.
  rewrite Frame in Age. destruct (includes_tokens s prior) as (Time & Tokens & _).
  apply reached_iff. split; [exact Tokens|].
  change (aged (next (bring_in s prior)) (store_objects s)).
  refine (aged_later _ _ _ _ Time). unfold store_objects in *.
  destruct (memory s) as [|[a c] M]; [exact I|].
  split; [apply (Low a c); cbn [lookup]; now rewrite Nat.eqb_refl|exact (proj2 Age)].
Qed.

Local Lemma after_definition : forall prior x s es u t, let H := integrated prior in
  start H source_octets define_point s -> observe_arguments H s = Some (Define x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some (Returned t success) ->
  live t -> publication_history (imported x prior) None t.
Proof.
  intros prior x s es u t H Begin Args Path End Live.
  destruct (project_exit prior _ _ _ _ _ _ Begin Args Path End)
    as (a & gs & b & S & Read & Run & Exit).
  destruct (issued_fresh prior _ _ _ _ _ S Read Run Exit) as (_ & Frame & _).
  set (y := imported x prior).
  assert (A : observe_arguments source_host (ready prior a) = Some (Define y)).
  { destruct a; [injection Read as ->; reflexivity|discriminate]. }
  pose proof (launch prior _ _ S) as Start.
  destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ Start)
    as (i & R & _ & Input & _). rewrite A in R. injection R as <-.
  change (extendable y) in Input.
  assert (Reached : reached (store_before y)).
  { destruct (original prior _ _ Begin) as (j & J & _ & Raw & _).
    change (observe_arguments H s = Some j) in J. rewrite Args in J. injection J as <-.
    exact (earlier_stack _ t prior (proj1 Raw) Frame Live). }
  pose proof (proj2 (live_exit prior _ _ _ _ _ _ S Read Run Exit eq_refl)) as Well.
  refine (installed_history y None F_definitions t Reached Input (direct_install y t Input Well) _).
  refine (NativeUnrRevisionHistory.source_history (Define y) _ _ _ (Returned t success) t Start A
    (paths prior _ _ _ Run) _ eq_refl Reached).
  destruct b; exact Exit.
Qed.

(* The successful comparison is the actual member call. It exposes
   exactly this publication after any history of special members. *)
Definition authentic c result v t :=
  publication c result v /\ NativeUnrOwnedPublication.owned c result v t /\
  NativeUnrPublicationReturn.returned_publication c result v t /\
  exists cap, result = accepted_result cap /\ claim cap = Some (v,revision c) /\
    unique_origin t cap v (revision c) /\
    forall u E a g p token valid b j ds,
      member_history (born cap t) u ->
      lookup a (memory u) = Some (Cell g (acceptance_object p token valid)) ->
      lookup b (memory u) = Some (Cell j (enc_context ds (revision c))) ->
      exists z ok, comes E kernel_enter kernel_open
        (member_start u (NativeKernelCapabilityMembers.acceptance_member "Acceptance::matches_context" 0)
          [RLoc (at_cell a); RLoc (at_cell b)]) (Stopped (Returned z (RVal (VBool ok)))) /\
        memory z = memory u /\ next u <= next z /\ (ok = true -> reads_publication E z a v).

(* The log uses the physical trace. Discard, rejection and unwind never
   require a Context location. For a retained capability the argument
   itself gives the location, except when the caller supplied a copy. *)
Definition recorded_checks prior i s :=
  forall c im, i = Check c im -> forall es u o,
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some o ->
    exists t, ends_on o t /\ forall a seen, checked_since a seen (before c) ->
      let log := (c,es,o) :: seen in
      checked_since a log t /\
      forall w, o = Returned t (accepted_result w) ->
        (forall v, context_argument c = RVal v -> exists p h,
          fetch (memory (before c)) p = Some (under h (context_held c))) ->
        checked_since a log (born w t).

Theorem record : forall prior i s,
  start (integrated prior) source_octets (symbol i) s ->
  observe_arguments (integrated prior) s = Some i -> recorded_checks prior i s.
Proof.
  intros prior i s Begin Args c im -> es u o Path Exit.
  pose proof (proj1 (integrated_refined prior)) as M.
  destruct (proj2 (M _ (or_introl eq_refl)) _ Begin) as (j & A & _ & Input & _ & Done).
  rewrite Args in A. injection A as <-.
  destruct (Done _ _ Path) as [_ Post]. rewrite Exit in Post.
  assert (End : exists t, ends_on o t).
  { destruct Post as [_ [_ [Exact _]]]. destruct o; try contradiction; eexists; reflexivity. }
  destruct End as (t & End). exists t. split; [exact End|]. intros a seen History.
  assert (Run : ran_check c es o).
  { right. exists (integrated prior), im, s, u. exact (conj M (conj Begin (conj Args (conj Path Exit)))). }
  pose proof (fun z => Logged _ _ _ _ _ t z History Run End) as Add.
  split; [apply Add; now left|]. intros w Kept Copy. apply Add. right.
  destruct (caller_supplied _ _ (proj1 Input)) as (_ & Read & _).
  destruct (context_argument c) as [v|p|p] eqn:Arg.
  - destruct (Copy _ eq_refl) as (p & h & F). exists w,p,h. auto.
  - exists w,p,F_definitions. split; [exact Kept|]. split; [reflexivity|]. apply argument_reads. now left.
  - exists w,p,F_definitions. split; [exact Kept|]. split; [reflexivity|]. apply argument_reads. now right.
Qed.

(* In particular, several checks on the same revision can have
   different goals. Each matching read recovers its own check. *)
Definition later_reads c :=
  exists token, revision c = Some token /\
    forall seen u, checked_since (before c) seen u ->
      forall E a g p r valid b j other,
        lookup a (memory u) = Some (Cell g (acceptance_object p r valid)) ->
        lookup b (memory u) = Some (Cell j (enc_context other (Some token))) ->
        other = definitions c /\
        exists z ok, comes E kernel_enter kernel_open
          (member_start u (NativeKernelCapabilityMembers.acceptance_member "Acceptance::matches_context" 0)
            [RLoc (at_cell a); RLoc (at_cell b)]) (Stopped (Returned z (RVal (VBool ok)))) /\
          memory z = memory u /\ next u <= next z /\ (ok = true ->
            NativeUnrPublicationReturn.traced (definitions c) token seen (acceptance_object p r valid) p /\
            reads_publication E z a p).

(* At a successful in-place commit the receipt is at the original
   place and generation under its renewed field name. The next check
   can read a copy, including one supplied by value. *)
Definition checked_at x g c :=
  forall later im a gs b, let H := integrated later in
    start H source_octets entry_point a -> observe_arguments H a = Some (Check c im) ->
    NativeUnrTarget.path H a gs b ->
    publication_history x g (before c) /\ later_reads c /\
    (forall t w, observe_exit H b = Some (Returned t (accepted_result w)) ->
      checked_since (before c) [(c,gs,Returned t (accepted_result w))] (born w t)) /\
    forall t r v, observe_exit H b = Some (Returned t r) -> verdict_of r = Publishes v ->
      authentic c r v t.

Definition check_after x g t :=
  forall c name, before c = t ->
    fetch (memory t) (reached_by x g) = Some (under name (context_held c)) ->
    checked_at x g c.

Theorem following : forall x g t,
  (live t -> publication_history x g t) -> check_after x g t.
Proof.
  intros x g t Installed c name <- Get later im a gs b H CheckStart A CheckPath.
  destruct (original later _ _ CheckStart) as (j & Read & _ & Input & _).
  change (observe_arguments H a = Some j) in Read. rewrite A in Read. injection Read as <-.
  pose proof (proj1 (proj1 (caller_exact c im) (proj1 Input))) as Stack.
  pose proof (Installed Stack) as History.
  split; [exact History|].
  destruct History as (d & h & token & _ & At & [[_ Bound] _] & All).
  destruct (All [] _ (Start _)) as [Before Linked].
  change (fetch (memory (before c)) (reached_by x g) =
    Some (under h (enc_context (context_definitions x ++ [d]) (Some token)))) in At.
  rewrite Get in At. apply some_same in At.
  pose proof (same_context name h (definitions c) (context_definitions x ++ [d])
    (revision c) (Some token) At) as Same.
  destruct (context_unique _ _ _ _ Same) as [Defs Rev].
  split.
  { exists token. split; [exact Rev|]. intros seen z Hs.
    destruct (All _ _ Hs) as [Ru Link].
    change (linked (context_definitions x ++ [d]) token seen (memory z)) in Link.
    rewrite <- Defs in Link.
    intros E a0 g0 p r valid b0 j other Accept Context.
    destruct (matching_history_reads _ _ _ _ E _ _ _ _ _ _ _ _ Ru Link Accept Context)
      as (Eq & z0 & ok & Run & M & Le & Result).
    split; [exact Eq|]. exists z0,ok. split; [exact Run|]. split; [exact M|]. split; [exact Le|].
    intro Yes. destruct (Result Yes) as [Pub ReadBack].
    exact (conj (NativeUnrPublicationReturn.history_return _ _ _ _ _ Pub) ReadBack). }
  split.
  { intros t w End.
    destruct (record later (Check c im) _ CheckStart A c im eq_refl _ _ _ CheckPath End) as (u & Eq & Log).
    cbn [ends_on] in Eq. subst u.
    apply (proj2 (Log _ _ (Start _)) w eq_refl). intros. now exists (reached_by x g),name. }
  intros t r v Return Verdict.
  destruct (check_storage later c im _ _ _ _ CheckStart A CheckPath Return)
    as ([_ [[_ [Mem [Le _]]] (_ & _ & _ & _ & Publishes)]] & Ret).
  pose proof (Publishes v Verdict) as Pub. destruct (Ret v Verdict) as [Own Back].
  split; [exact Pub|]. split; [exact Own|]. split; [exact Back|].
  assert (No : forall a obj w, lookup a (memory t) = Some obj ->
    claim (contents obj) <> Some (w,revision c)).
  { intros loc obj w L Claim. rewrite Mem in L. rewrite Rev in Claim.
    destruct (proj2 (Linked _ _ L) _ Claim) as (q & log & final & Empty & _). exact Empty. }
  destruct (only_publication c r v t token Pub Rev (Nat.lt_le_trans _ _ _ Bound Le)
    (proj1 (resume_unchanged _ _ Before Mem Le)) No) as (cap & Result & Claim & Unique).
  exists cap. split; [exact Result|]. split; [exact Claim|]. split; [exact Unique|].
  assert (PropV : proposition_object v).
  { destruct Pub as (P & _ & _ & _ & _ & -> & _). apply encoded_proposition_object. }
  intros. eapply matching_member_reads; eassumption.
Qed.

Definition first_check prior i s :=
  forall x es u c, i = Define x ->
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some (Returned (before c) success) ->
    fetch (memory (before c)) (context_place x) = Some (context_held c) ->
    checked_at (imported x prior) None c.

Theorem origin : forall prior i s,
  start (integrated prior) source_octets (symbol i) s ->
  observe_arguments (integrated prior) s = Some i -> first_check prior i s.
Proof.
  intros prior i s Begin Args x es u c -> Path End Get.
  exact (following _ _ _ (after_definition prior x s es u (before c) Begin Args Path End)
    c F_definitions eq_refl Get).
Qed.

From CppL Require Import NativeCxxSemantics NativeCxxTokens NativeCxxCallPoints
  NativeKernelArgumentImage NativeKernelProgram NativeKernelLentCalls NativeKernelLentCallers
  NativeUnrInPlace NativeUnrNestedHistory.
From CppL Require NativeUnrCallerHistory NativeUnrInPlaceCalls NativeUnrLentMachine.

From CppL Require NativeUnrPublishedHeap NativeUnrTableLogic NativeUnrBufferEndpoint
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrStaleAcceptance.
Module ExitHeap := NativeUnrPublishedHeap.

(* Save one clock even if the caller retires the entire heap. Include
   incoming temporaries and the returned object before either is destroyed. *)
Definition saved_inputs s args (o : outcome state rv) prior :=
  let sent := match o with Returned _ r => temporaries r | _ => [] end in
  incoming s (sent ++ flat_map temporaries args ++ prior).

Definition next_definition s args o t prior :=
  let saved := saved_inputs s args o prior in
  let n := next (bring_in t saved) in
  forall extra x b es u z,
    let additions := watermark n :: extra in let H := integrated additions in
    start H source_octets define_point b -> observe_arguments H b = Some (Define x) ->
    NativeUnrTarget.path H b es u -> observe_exit H u = Some (Returned z success) ->
    exists fs E picks own h d token,
      es = fs ++ [NativeUnrTarget.Action Control] /\
      NativeUnrTarget.path H b fs (NativeUnrAnswering.Within NativeUnrBufferEndpoint.point
        (ExitHeap.leaving E picks own h (NativeUnrTableLogic.Normal success))) /\
      z = NativeUnrBufferMachine.client h /\
      denoted x d /\ n <= token < next z /\
      earlier_than (store_before x) (extra ++ incoming t saved) token /\
      ExitHeap.context_operations z h (context_place x) (context_definitions x ++ [d]) (Some token) /\
      forall p r valid, o = Returned t (accepted_result (acceptance_object p r valid)) ->
        NativeUnrStaleAcceptance.refuses_match token r.

Theorem carried : forall s args o t prior, next_definition s args o t prior.
Proof.
  intros s args o t prior. unfold next_definition. cbv zeta.
  intros extra x b es u z Begin Arg Run End.
  set (saved := saved_inputs s args o prior) in *.
  set (n := next (bring_in t saved)) in *.
  set (additions := watermark n :: extra) in *.
  set (H := integrated additions) in *.
  destruct (ExitHeap.caller_exit additions _ _ _ _ _ Begin Run End)
    as (i & Read & _ & y & [r|ex] & Last & fs & E & picks & own & h &
      Events & Prefix & Names & Store & Low & _); [|discriminate Last].
  injection Last as <- <-. change (observe_arguments H b = Some i) in Read.
  rewrite Arg in Read. injection Read as <-.
  pose proof (ExitHeap.transfer_exit additions _ _ _ _ _ _ (NativeUnrTableLogic.Normal success)
    _ _ _ _ _ Begin Arg Run End Events Prefix Names Store Low) as Both.
  destruct (proj2 Both x eq_refl eq_refl) as (_ & (d & token & D & [Lo Hi] & _ & Ops) & _).
  assert (B : values_under n (incoming t saved)) by
    exact (proj2 (proj1 (least_clock t saved n) (le_n n))).
  destruct (remembers (store_before x) n _ extra token B Lo) as [Min Bound].
  pose proof (reserved _ _ _ Bound) as Old.
  exists fs,E,picks,own,h,d,token. split; [exact Events|]. split; [exact Prefix|].
  split; [exact Store|]. split; [exact D|]. split; [exact (conj Min Hi)|].
  split; [exact Old|]. split; [exact Ops|].
  intros p r valid Result.
  refine (proj2 Old (VExp (RClass C_Acceptance) (RClass C_Rejection) true
    (acceptance_object p r valid)) _ [PSome] p r valid eq_refl).
  unfold saved, saved_inputs, incoming. rewrite Result. do 4 (apply in_or_app; right).
  now left.
Qed.

Lemma reserve_inputs : forall initial s prior, Hist.follows initial s ->
  Hist.follows initial (bring_in s prior).
Proof.
  intros initial s prior Past.
  exact (Hist.Reserve initial s (incoming s prior) _ Past (least_clock s prior)).
Qed.

(* The next program may bring its own by-value arguments and objects
   retired before entry. Reserve both before any intervening calls. *)
Definition programs a := forall moving x g f N global layout T functions above i args d extra s k e o u,
  functions define_point = None -> token_free N global layout ->
  let prior := flat_map temporaries args ++ extra in
  Hist.follows (bring_in a prior) s ->
  let E := host x in let route := NativeUnrInPlaceCalls.dispatch E in
  let run := caller_at E N global layout T functions route in
  let bs := [NativeUnrInPlaceCalls.object_at moving (reached_by x g); definition_argument x] in
  makes_call (fun call => caller_above E N global layout T functions route
    (S k) call above i args d s) (run (S k)) define_point bs e (store_before x) ->
  run (above + S k) i args d s = Some o -> ends_on o u ->
  (below (next (store_before x)) (memory (store_before x)) -> lendable x g f) -> f <> F_revision ->
  (forall initial, Hist.follows initial a -> Hist.follows initial u) /\
  next_definition s args o u (incoming a extra) /\ next s <= next u /\
  reached u /\ reached (store_before x) /\ next s <= next (store_before x) /\
  exists reply t, route k define_point bs e (store_before x) = Some reply /\
    ends_on reply t /\ NativeUnrLentMachine.define_result kernel_beyond x g f reply /\
    revision_exit x g t /\
    (reply = Returned t success -> issued kernel_beyond x g f t /\ publication_history x g t /\
      check_after x g t /\
      exists d h token, denoted x d /\
        fetch (memory t) (reached_by x g) =
          Some (under h (enc_context (context_definitions x ++ [d]) (Some token))) /\
        earlier_than a prior token /\ fresh_for_history (store_before x) t token).

Lemma programs_at : forall a, aged (next a) (store_objects a) -> programs a.
Proof.
  intros a Age.
  intros moving x g f N global layout T functions above i args d extra s k e o u
    External Free prior Trace E route run bs Call Done End Ready Name.
  destruct (includes_tokens a prior) as (L & Below & Bound).
  assert (Start : reached (bring_in a prior)).
  { apply reached_iff. exact (conj Below (aged_later _ _ _ Age L)). }
  destruct (Hist.mixed_history _ _ Start Trace) as [Rs Later].
  assert (Pass : Forall (passes_below (next s)) args).
  { apply (proj2 (passed_under _ _)). eapply rvs_mono; [exact Later|].
    unfold prior, values_under in Bound. apply Forall_app in Bound as [Passed _].
    apply Forall_forall. intros [v|q|q] Arg; try exact I.
    apply (proj1 (Forall_forall _ _) Passed). apply in_flat_map.
    exists (RVal v). split; [exact Arg|now left]. }
  destruct (NativeUnrInPlaceCalls.nested_member moving x g f N global layout T functions above
    i args d s k e o u External Free Rs Pass Call Done End Ready Name)
    as (Ru & Rx & Time & reply & t & Answer & Ended & W & Revision & Install).
  assert (Extend : forall initial, Hist.follows initial s -> Hist.follows initial u).
  { intros initial Prefix.
    eapply Hist.Called; [exact Prefix|exact Free|right; right; reflexivity|exact (fun _ => Pass)|exact Done|exact End]. }
  split.
  { intros initial Past. apply Extend. exact (Hist.follow_on _ _ _ (reserve_inputs _ _ prior Past) Trace). }
  split; [apply carried|].
  split; [exact (proj2 (Hist.mixed_history _ _ Rs (Extend s (Hist.Here s))))|].
  split; [exact Ru|]. split; [exact Rx|]. split; [exact Time|].
  exists reply,t. split; [exact Answer|]. split; [exact Ended|].
  split; [exact W|]. split; [exact Revision|]. intro Yes.
  destruct (Install Yes) as [Issued History]. split; [exact Issued|]. split; [exact History|].
  split; [exact (following _ _ _ (fun _ => History))|].
  destruct History as (def & h & token & D & Read & Fresh & _).
  exists def,h,token. split; [exact D|]. split; [exact Read|]. split; [|exact Fresh].
  exact (reserved _ _ _ (Nat.le_trans _ _ _ Later (Nat.le_trans _ _ _ Time (proj1 (proj1 Fresh))))).
Qed.

Theorem resume_program : forall j es r a, post j es r -> ends_on r a ->
  symbol j = entry_point -> programs a.
Proof.
  intros j es r a [_ Ok] Exit Sym.
  assert (Live : live a).
  { destruct j as [c im|x|c im|x]; try discriminate Sym;
      destruct r; try contradiction Exit; cbn [ends_on] in Exit; subst a;
      unfold check_exit, gap_exit, advances_store in Ok; tauto. }
  exact (programs_at a (stack_age _ _ Live)).
Qed.

(* The projected run uses the reserved clock of this call. In
   particular a fresh entry need not be run again on the old clock. *)
Lemma entered_call : forall prior i s es u o,
  start (fresh_host prior) source_octets (symbol i) s ->
  observe_arguments (fresh_host prior) s = Some i ->
  NativeUnrTarget.path (fresh_host prior) s es u -> observe_exit (fresh_host prior) u = Some o ->
  Hist.observed (prepare prior i) es o.
Proof.
  intros prior i s es u o Start Arg Path Exit.
  exists (ready prior s), (ready prior u).
  split; [replace (symbol (prepare prior i)) with (symbol i) by (destruct i; reflexivity);
    exact (launch prior _ _ Start)|].
  split; [destruct s; [injection Arg as ->; reflexivity|discriminate]|].
  split; [exact (paths prior _ _ _ Path)|]. destruct u; exact Exit.
Qed.

(* Composable even when the next call changes the allocator or the
   argument order. A reached prefix supplies the next caller's ages. *)
Definition continues s t :=
  forall initial, Hist.follows initial s ->
    Hist.follows initial t /\ (reached initial -> reached t /\ next s <= next t /\ programs t).

Lemma continue_call : forall s t,
  (forall initial, Hist.follows initial s -> Hist.follows initial t) -> continues s t.
Proof.
  intros s t Add initial Trace. split; [exact (Add _ Trace)|]. intro Start.
  pose proof (proj1 (Hist.mixed_history _ _ Start Trace)) as Rs.
  destruct (Hist.mixed_history _ _ Rs (Add s (Hist.Here s))) as [Rt Time].
  exact (conj Rt (conj Time (programs_at t (reached_aged t Rt)))).
Qed.

Theorem exit_history : forall prior i s es u o t,
  let H := integrated prior in
  start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o -> ends_on o t ->
  continues (store_at i) t /\ next_definition (store_at i) (arguments i) o t prior.
Proof.
  intros prior i s es u o t H Begin Arg Path Exit End.
  destruct (project_exit prior _ _ _ _ _ _ Begin Arg Path Exit)
    as (a & gs & b & S & Read & Run & Done).
  split; [|apply carried]. apply continue_call. intros initial Trace.
  eapply Hist.Calls; [|exact (entered_call prior i _ _ _ _ S Read Run Done)|exact End].
  destruct i; try exact Trace. exact (reserve_inputs _ _ prior Trace).
Qed.
