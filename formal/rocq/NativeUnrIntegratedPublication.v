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
From CppL Require Import ContextAdmission NativeCxxTokens.
From CppL Require NativeUnrOwnedPublication NativeUnrPublicationReturn NativeUnrCallerHistory.
Module Hist := NativeUnrCallerHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma stack_age : forall M n, stacked n M -> aged n (map fst M).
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
  rewrite Frame in Age. apply imported_reached. unfold store_objects in *.
  destruct (memory s) as [|[a c] M]; [exact I|].
  split; [apply (Low a c); cbn [lookup]; now rewrite Nat.eqb_refl|exact (proj2 Age)].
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

(* A saved value can outlive the place it came from. A reference
   supplies its own source. Discard and unwind need no source. *)
Definition recorded_checks prior i s :=
  forall c im, i = Check c im -> forall es u o,
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some o ->
    exists t, ends_on o t /\ forall a seen, checked_since a seen (before c) ->
      let log := (c,es,o) :: seen in
      checked_since a log t /\
      forall w, o = Returned t (accepted_result w) ->
        (forall v, context_argument c = RVal v -> context_source a c) ->
        checked_since a log (born w t) /\ checked_since a log (born (wrapped_acceptance w) t).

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
  split; [apply Add; now left|]. intros w Kept Copy.
  assert (Source : context_source a c).
  { destruct (caller_supplied _ _ (proj1 Input)) as (_ & Read & _).
    destruct (context_argument c) as [v|p|p] eqn:Arg.
    - exact (Copy _ eq_refl).
    - apply (supplied_at _ _ p F_definitions), argument_reads. now left.
    - apply (supplied_at _ _ p F_definitions), argument_reads. now right. }
  split; apply Add; right; exists w; auto.
Qed.

(* In particular, several checks on the same revision can have
   different goals. Each matching read recovers its own check. *)
Definition matching_log (observes : list NativeCxxValue.step -> Prop) ds token seen u :=
  forall E a p r valid b f other,
    observes (NativeCxxValue.path a) ->
    fetch (memory u) a = Some (acceptance_object p r valid) ->
    fetch (memory u) b = Some (under f (enc_context other (Some token))) -> f <> F_revision ->
    other = ds /\
    exists z ok, comes E kernel_enter kernel_open
      (member_start u (NativeKernelCapabilityMembers.acceptance_member "Acceptance::matches_context" 0)
        [RLoc a; RLoc b]) (Stopped (Returned z (RVal (VBool ok)))) /\
      memory z = memory u /\ next u <= next z /\ (ok = true ->
        NativeUnrPublicationReturn.traced ds token seen (acceptance_object p r valid) p /\
        reads_at_place E z a p).

Lemma read_log : forall observes ds token seen u, below (next u) (memory u) ->
  linked_at observes ds token seen (memory u) -> matching_log observes ds token seen u.
Proof.
  intros observes ds token seen u Low Link E a p r valid b f other At Accept Context Name.
  destruct (matching_history_reads _ _ _ _ _ E _ _ _ _ _ _ _ Low Link At Accept Context Name)
    as (Eq & z & ok & Run & M & Le & Result).
  split; [exact Eq|]. exists z,ok. split; [exact Run|]. split; [exact M|]. split; [exact Le|].
  intro Yes. destruct (Result Yes) as [Pub ReadBack].
  exact (conj (NativeUnrPublicationReturn.history_return _ _ _ _ _ Pub) ReadBack).
Qed.

Definition later_reads c :=
  exists token, revision c = Some token /\
    forall seen u, checked_since (before c) seen u -> matching_log (fun q => q = []) (definitions c) token seen u.

Definition logged_reads ds token t :=
  forall seen u, checked_since t seen u ->
    preserves_store (provenance (fun _ => True) ds token seen) t u /\ matching_log (fun _ => True) ds token seen u.

(* This form also covers unordered stacks and cells hidden by another
   object with the same address. A release must expose an old value,
   never a second publication of the new token. *)
Definition stored_publications x g t :=
  exists d h token,
    let ds := context_definitions x ++ [d] in
    denoted x d /\
    fetch (memory t) (reached_by x g) = Some (under h (enc_context ds (Some token))) /\
    fresh_for_history (store_before x) t token /\
    logged_reads ds token t.

Theorem stored_install : forall x g t,
  admitted (rows_of (context_definitions x)) ->
  stored_values (value_under (next (store_before x))) (store_before x) ->
  later (store_before x) t ->
  installed_with x g (heap_under (next (store_before x))) t ->
  stored_publications x g t.
Proof.
  intros x g t Rows All Lt (d & token & h & M & D & A & Prior & Put & F & Lo).
  exists d, h, token. split; [exact D|]. split; [exact F|].
  split; [exact (under_interval _ _ _ _ _ _ (proj1 Lt) F Lo)|].
  set (ds := context_definitions x ++ [d]).
  assert (Ready : admitted (rows_of ds)).
  { unfold ds, rows_of. rewrite map_app. exact (admitted_more _ _ Rows A). }
  assert (Begin : stored_values (provenance (fun _ => True) ds token []) t).
  { refine (proj1 (stored_later _ (provenance (fun _ => True) ds token []) _ _ All Lt _
      (initial_links _ (store_before x) _ _ _ _ _ _ Prior Lo Put F))).
    intros v V. exact (linked_free _ _ _ _ v (under_mono _ _ _ Lo V)). }
  intros seen u Run. pose proof (stored_checks _ _ _ _ Ready Begin seen u Run) as Kept.
  split; [exact Kept|].
  exact (read_log _ _ _ _ _ (proj1 (proj1 Kept)) (visible_links _ _ _ _ _ (proj1 Kept))).
Qed.

Lemma reached_publications : forall x g t,
  stored_publications x g t -> aged (next t) (store_objects t) -> publication_history x g t.
Proof.
  intros x g t (d & h & token & D & F & Fresh & All) Age.
  assert (R : reached t).
  { apply reached_iff. split; [|exact Age]. apply NativeKernelTokens.tokens_below_under.
    exact (stored_under _ _ (proj1 (proj1 (All [] t (Start t))))). }
  exists d,h,token. split; [exact D|]. split; [exact F|]. split; [exact Fresh|].
  intros seen u Run. destruct (proj1 (All _ _ Run)) as (Store & _ & Reach).
  split; [exact (Reach R)|]. intros a obj L.
  destruct (visible_links _ _ _ _ _ Store _ _ L) as [Id Read]. split; [exact Id|].
  intros q v _. exact (Read q v I).
Qed.

Lemma reserved_values : forall s prior, let t := bring_in s prior in below (next t) (memory t) ->
  stored_values (value_under (next t)) t.
Proof.
  intros s prior t Low. split; [exact Low|].
  destruct (proj1 (least_clock s prior _) (le_n _)) as [_ All].
  unfold incoming, values_under in All. apply Forall_app in All as [B _].
  eapply Forall_impl; [|exact B]. intros v V. exact (conj V V).
Qed.

Lemma parameter_bound : forall x, state_under (store_before x) ->
  forall M, handed_over x M -> heap_under (next (store_before x)) M.
Proof.
  intros x B M Pass.
  exact (proj2 (proj2 (passed_frame (store_before x) (State M (next (store_before x)))
    (definition_argument x) Pass (le_n _))) _ (le_n _) B).
Qed.

Theorem after_definition : forall prior x s es u t, let H := integrated prior in
  start H source_octets define_point s -> observe_arguments H s = Some (Define x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some (Returned t success) ->
  stored_publications (imported x prior) None t.
Proof.
  intros prior x s es u t H Begin Args Path End.
  destruct (project_exit prior _ _ _ _ _ _ Begin Args Path End)
    as (a & gs & b & S & Read & Run & Exit).
  set (y := imported x prior).
  assert (A : observe_arguments source_host (ready prior a) = Some (Define y)).
  { destruct a; [injection Read as ->; reflexivity|discriminate]. }
  pose proof (launch prior _ _ S) as Start.
  destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ Start)
    as (i & R & _ & Input & _). rewrite A in R. injection R as <-.
  change (extendable y) in Input.
  destruct (live_exit prior _ _ _ _ _ _ S Read Run Exit eq_refl) as [Lt Well].
  pose proof (reserved_values (store_before x) prior (proj1 Input)) as All.
  refine (stored_install y None t (proj1 (proj2 (proj2 Input))) All Lt (direct_write _ _ _ Well _)).
  intros M j v k Pass L.
  pose proof (parameter_bound y (stored_under _ _ All) M Pass) as B.
  exact (heap_update _ (context_cell y) (Cell k v) M B (B _ _ L)).
Qed.

(* At a successful in-place commit the receipt is at the original
   place and generation under its renewed field name. The next check
   can read a copy, including one supplied by value. *)
Definition checked_at x g c :=
  forall later im a gs b, let H := integrated later in
    start H source_octets entry_point a -> observe_arguments H a = Some (Check c im) ->
    NativeUnrTarget.path H a gs b ->
    publication_history x g (before c) /\ later_reads c /\
    (forall t w, observe_exit H b = Some (Returned t (accepted_result w)) ->
      checked_since (before c) [(c,gs,Returned t (accepted_result w))] (born w t) /\
      checked_since (before c) [(c,gs,Returned t (accepted_result w))] (born (wrapped_acceptance w) t)) /\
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
    exact (read_log _ _ _ _ _ (reached_cells_below _ Ru) Link). }
  split.
  { intros t w End.
    destruct (record later (Check c im) _ CheckStart A c im eq_refl _ _ _ CheckPath End) as (u & Eq & Log).
    cbn [ends_on] in Eq. subst u.
    apply (proj2 (Log _ _ (Start _)) w eq_refl). intros. exact (supplied_at _ _ _ _ Get). }
  intros t r v Return Verdict.
  destruct (check_storage later c im _ _ _ _ CheckStart A CheckPath Return)
    as ([_ [[_ [Mem [Le _]]] (_ & _ & _ & _ & Publishes)]] & Ret).
  pose proof (Publishes v Verdict) as Pub. destruct (Ret v Verdict) as [Own Back].
  split; [exact Pub|]. split; [exact Own|]. split; [exact Back|].
  assert (No : forall a obj w, lookup a (memory t) = Some obj ->
    claim (contents obj) <> Some (w,revision c)).
  { intros loc obj w L Claim. rewrite Mem in L. rewrite Rev in Claim.
    apply claim_shape in Claim.
    destruct (proj2 (Linked _ _ L) [] w eq_refl (f_equal (@Some value) Claim))
      as (q & log & final & Empty & _). exact Empty. }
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
  refine (following (imported x prior) None (before c) _ c F_definitions eq_refl Get). intro Live.
  exact (reached_publications _ _ _ (after_definition prior x s es u (before c) Begin Args Path End)
    (stack_age _ _ Live)).
Qed.

From CppL Require Import NativeCxxSemantics NativeCxxCallPoints
  NativeKernelArgumentImage NativeKernelProgram NativeKernelLentCalls NativeKernelLentCallers
  NativeUnrInPlace NativeUnrNestedHistory.
From CppL Require NativeUnrCallerHistory NativeUnrInPlaceCalls NativeUnrLentMachine.

From CppL Require NativeUnrPublishedHeap NativeUnrTableLogic NativeUnrBufferEndpoint
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrStaleAcceptance.
Module ExitHeap := NativeUnrPublishedHeap.

(* The old caller need only keep the higher of its input reservation
   and the returned clock. Even a hidden cell is already covered. *)
Theorem exit_clock : forall s t supplied, kept_frame s t ->
  next (bring_in t (incoming s supplied)) = Nat.max (next t) (next (bring_in s supplied)).
Proof.
  intros s t supplied (Time & Cells & Keep). apply Nat.le_antisymm.
  - apply least_clock. split; [apply Nat.le_max_l|].
    set (k := Nat.max (next t) (next (bring_in s supplied))).
    assert (Input : values_under k (incoming s supplied))
      by exact (proj2 (proj1 (least_clock s supplied k) (Nat.le_max_r _ _))).
    unfold incoming, values_under in Input |- *. apply Forall_app. split; [|exact Input].
    apply (all_cells (value_under k) _ _ [] Cells); [|exact (proj1 (proj1 (Forall_app _ _ _) Input))].
    intros a c _ Read. refine (Keep k (Nat.le_max_l _ _) _ _ _ Read).
    intros b d At. apply (proj1 (Forall_forall _ _) Input). apply in_or_app. left.
    exact (NativeKernelStackOwners.present_owner _ _ _ At).
  - destruct (proj1 (least_clock t (incoming s supplied) _) (le_n _)) as [L Bound].
    apply Nat.max_lub; [exact L|]. apply least_clock. split; [exact (Nat.le_trans _ _ _ Time L)|].
    unfold incoming, values_under in Bound. now apply Forall_app in Bound as [_ Bound].
Qed.

Lemma imported_frame : forall s prior t, NativeCxxTokens.later (bring_in s prior) t -> kept_frame s t.
Proof.
  intros s prior t (Bound & Time & Cells). split.
  - exact (Nat.le_trans _ _ _ (proj1 (includes_tokens s prior)) Time).
  - split; [exact Cells|]. intros n Le _. exact (heap_mono _ _ _ Le Bound).
Qed.

(* Save one clock even if the caller retires the entire heap. Include
   incoming temporaries and the returned object before either is destroyed. *)
Definition saved_inputs s args (o : outcome state rv) prior :=
  let sent := match o with Returned _ r => temporaries r | _ => [] end in
  incoming s (sent ++ flat_map temporaries args ++ prior).

(* The caller can lend a versioned location to a checked definition.
   Record the actual cells before the field rename and after the
   corresponding write back, including a refused definition. *)
Definition receiver_input i s p f arg :=
  symbol i = define_point /\ f <> F_revision /\
  arguments i = [RLoc (local_place p);local_argument (memory s) p f arg] /\
  next (store_at i) = next s /\
  exists ds r, context_given i = enc_context ds r /\
    fetch (memory s) p = Some (under f (enc_context ds r)) /\
    assign false (memory s) p (enc_context ds r) = Some (memory (store_at i)).

(* Only the watermark is supplied to the next invocation. The second
   index keeps the values from both sides of each actual call, including
   discarded results, arguments passed by value and shadowed cells. *)
Inductive previous_calls : list value -> list value -> Prop :=
| CallsBegin prior : previous_calls prior []
| CallsReturn prior past i s es u o t extra :
    previous_calls prior past ->
    start (integrated prior) source_octets (symbol i) s ->
    observe_arguments (integrated prior) s = Some i ->
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some o -> ends_on o t ->
    let saved := saved_inputs (store_at i) (arguments i) o prior in
    previous_calls (watermark (next (bring_in t saved)) :: extra) (incoming t saved ++ past)
| CallsAt prior past i s es u o a p f arg t extra :
    previous_calls prior past ->
    start (integrated prior) source_octets (symbol i) s ->
    observe_arguments (integrated prior) s = Some i ->
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some o -> receiver_input i a p f arg ->
    let out := resume kernel_beyond (memory a) p f o in
    ends_on out t ->
    let saved := saved_inputs a [RLoc p;arg] out prior in
    previous_calls (watermark (next (bring_in t saved)) :: extra) (incoming t saved ++ past).

Local Lemma previous_bound : forall prior past, previous_calls prior past ->
  forall n, values_under n prior -> values_under n past.
Proof.
  intros prior past Calls. induction Calls as [prior
    |prior past i s es u o t extra _ IH Begin Args Run Exit End saved
    |prior past i s es u o a p f arg t extra _ IH Begin Args Run Exit View out End saved];
    intros n Bound; [constructor| |].
  all: pose proof (proj2 (exact_limit _ _) (Forall_inv Bound)) as Le.
  all: assert (Time : next (bring_in t saved) <= n) by (destruct (next (bring_in t saved)); exact Le).
  all: pose proof (proj2 (proj1 (least_clock t saved n) Time)) as Stock.
  all: apply Forall_app; split; [exact Stock|apply IH].
  all: unfold saved, saved_inputs, incoming, values_under in Stock.
  all: repeat apply Forall_app in Stock as [_ Stock]; exact Stock.
Qed.

Local Lemma same_import : forall prior past, previous_calls prior past ->
  forall a, bring_in a (prior ++ past) = bring_in a prior.
Proof.
  intros prior past Calls a.
  assert (Eq : next (bring_in a (prior ++ past)) = next (bring_in a prior)).
  { apply Nat.le_antisymm; apply least_clock.
    - destruct (proj1 (least_clock a prior _) (le_n _)) as [Time Stock].
      split; [exact Time|]. unfold incoming, values_under in Stock |- *. rewrite app_assoc.
      apply Forall_app. split; [exact Stock|]. apply (previous_bound _ _ Calls).
      now apply Forall_app in Stock as [_ Stock].
    - destruct (proj1 (least_clock a (prior ++ past) _) (le_n _)) as [Time Stock].
      split; [exact Time|]. unfold incoming, values_under in Stock |- *. rewrite app_assoc in Stock.
      now apply Forall_app in Stock as [Stock _]. }
  unfold bring_in in Eq |- *. cbn [next] in Eq. now rewrite Eq.
Qed.

Local Lemma same_reservation : forall prior past, previous_calls prior past ->
  forall s, reserve (prior ++ past) s = reserve prior s.
Proof.
  intros prior past Calls [i sigma pi|y]; [destruct i as [|x| |]|]; try reflexivity.
  cbn [reserve prepare]. unfold imported. now rewrite (same_import _ _ Calls).
Qed.

Local Lemma same_trace : forall a b, (forall s, reserve a s = reserve b s) ->
  forall s es u, NativeUnrTarget.path (integrated a) s es u ->
    NativeUnrTarget.path (integrated b) s es u.
Proof.
  intros a b Same s es u Run. induction Run as [s|s t u e es Step _ Tail]; [constructor|].
  eapply More; [|exact Tail].
  change (transition NativeUnrBufferSorted.sorted_buffer (reserve b s) e t).
  rewrite <- Same. exact Step.
Qed.

Definition mixed_session prior i s :=
  forall past, previous_calls prior past ->
  let H := integrated prior in let G := integrated (prior ++ past) in
  start G source_octets (symbol i) s /\ observe_arguments G s = Some i /\
  forall es u, (NativeUnrTarget.path H s es u <-> NativeUnrTarget.path G s es u) /\
    (NativeUnrTarget.path H s es u ->
    forall o t, observe_exit H u = Some o -> ends_on o t ->
      let saved := saved_inputs (store_at i) (arguments i) o prior in
      observe_exit G u = Some o /\
      (forall extra, previous_calls (watermark (next (bring_in t saved)) :: extra)
        (incoming t saved ++ past)) /\
      forall x, i = Define x -> o = Returned t success ->
        exists d token, denoted x d /\
          fetch (memory t) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some token)) /\
          token < next t /\ earlier_than (store_before x) (prior ++ past) token).

Theorem session_trace : forall prior i s,
  start (integrated prior) source_octets (symbol i) s ->
  observe_arguments (integrated prior) s = Some i -> mixed_session prior i s.
Proof.
  intros prior i s Begin Args past Calls H G.
  pose proof (same_reservation _ _ Calls) as Same.
  assert (Start : start G source_octets (symbol i) s).
  { change (enters (prior ++ past) source_octets (symbol i) s). unfold enters. now rewrite Same. }
  split; [exact Start|]. split; [exact Args|]. intros es u.
  pose proof (same_trace _ _ (fun z => eq_sym (Same z)) s es u) as Forward.
  split; [exact (conj Forward (same_trace _ _ Same s es u))|].
  intros Run o t Exit End saved. split; [exact Exit|]. split.
  { intro extra. exact (CallsReturn prior past i s es u o t extra Calls Begin Args Run Exit End). }
  intros x Id Ok. subst i o.
  destruct (project_exit (prior ++ past) _ _ _ _ _ _ Start Args (Forward Run) Exit)
    as (a & gs & b & S & Read & Path & Done).
  destruct (issued_fresh _ _ _ _ _ _ S Read Path Done) as (_ & _ & d & token & D & ReadAt & [_ Hi] & Old).
  exists d,token. exact (conj D (conj ReadAt (conj Hi Old))).
Qed.

(* A check or a caller program can advance the clock between definitions.
   Carry every earlier prefix by the watermark it left, including when
   the next caller has replaced all the objects on its stack. *)
Definition next_definition s args o t prior :=
  let saved := saved_inputs s args o prior in
  let n := next (bring_in t saved) in
  let stock := incoming t saved in
  values_under n stock /\
  (forall k past, values_under k past -> In (watermark k) stock ->
    values_under n (stock ++ past)) /\
  forall extra x b es u,
    let additions := watermark n :: extra in let H := integrated additions in
    start H source_octets define_point b -> observe_arguments H b = Some (Define x) ->
    NativeUnrTarget.path H b es u ->
    (forall r z, observe_exit H u = Some r -> ends_on r z ->
      NativeCxxTokens.later (bring_in (store_before x) additions) z /\
      extends_well (imported x additions) (Some r) /\
      n <= next z /\ next (bring_in z (incoming (store_before x) (extra ++ stock))) = next z /\
      (forall past, values_under n past ->
        values_under (next z) (incoming z (incoming (store_before x) (extra ++ past)))) /\
      (forall past, NativeUnrFreshHost.history n past ->
        NativeUnrFreshHost.history (next z) (exit_context x z ++ incoming (store_before x) extra ++ past))) /\
    forall z, observe_exit H u = Some (Returned z success) ->
    NativeUnrDefinitionParameter.delivered (host x) (NativeUnrBufferHost.bare (store_before (imported x additions)))
      (context_place x) (context_before x) (definition_argument x) (given_definition x) /\
    extends_well (imported x additions) (Some (Returned z success)) /\
    stored_publications (imported x additions) None z /\
    exists fs E picks own h d token,
      es = fs ++ [NativeUnrTarget.Action Control] /\
      NativeUnrTarget.path H b fs (NativeUnrAnswering.Within NativeUnrBufferEndpoint.point
        (ExitHeap.leaving E picks own h (NativeUnrTableLogic.Normal success))) /\
      NativeUnrTableNames.numbered h /\ z = NativeUnrBufferMachine.client h /\
      below (next z) (memory z) /\
      denoted x d /\ n <= token < next z /\
      earlier_than (store_before x) (extra ++ stock) token /\
      ExitHeap.context_operations z h (context_place x) (context_definitions x ++ [d]) (Some token) /\
      (forall past, values_under n past ->
        earlier_than (store_before x) (extra ++ past) token) /\
      forall p r valid, o = Returned t (accepted_result (acceptance_object p r valid)) ->
        NativeUnrStaleAcceptance.refuses_match token r.

Theorem carried : forall s args o t prior, next_definition s args o t prior.
Proof.
  intros s args o t prior. unfold next_definition. cbv zeta.
  set (saved := saved_inputs s args o prior).
  set (n := next (bring_in t saved)).
  set (stock := incoming t saved).
  assert (Current : values_under n stock) by exact (proj2 (proj1 (least_clock t saved n) (le_n n))).
  split; [exact Current|]. split.
  { intros k past Earlier At.
    pose proof (proj2 (exact_limit _ _) (proj1 (Forall_forall _ _) Current _ At)) as L.
    apply Forall_app. split; [exact Current|].
    apply (values_mono k n); [destruct k; exact L|exact Earlier]. }
  intros extra x b es u Begin Arg Run.
  set (additions := watermark n :: extra) in *.
  set (H := integrated additions) in *. split.
  { intros r z End At.
    destruct (project_exit additions _ _ _ _ _ _ Begin Arg Run End)
      as (a & gs & y & S & A & Path & Exit).
    destruct (live_exit additions _ _ _ _ _ _ S A Path Exit At) as [Body Result].
    split; [exact Body|]. split; [exact Result|].
    assert (Kept : forall past, values_under n past ->
      next (bring_in z (incoming (store_before x) (extra ++ past))) = next z).
    { intros past Held. rewrite (exit_clock _ _ _ (imported_frame _ _ _ Body)).
      apply Nat.max_l. exact (proj2 (remembers _ _ _ extra _ Held (proj1 (proj2 Body)))). }
    split; [exact (proj1 (remembers _ _ _ extra _ Current (proj1 (proj2 Body))))|].
    split; [exact (Kept stock Current)|]. split.
    - intros past Held. exact (proj2 (proj1 (least_clock _ _ _) (Nat.eq_le_incl _ _ (Kept past Held)))).
    - intros past Earlier. exact (NativeUnrFreshHost.After n past extra x a gs y r z Earlier S A Path Exit At). }
  intros z End.
  destruct (ExitHeap.caller_exit additions _ _ _ _ _ Begin Run End)
    as (i & Read & _ & y & [r|ex] & Last & fs & E & picks & own & h &
      Events & Prefix & Names & Store & Low & _ & Delivery & _); [|discriminate Last].
  injection Last as <- <-. change (observe_arguments H b = Some i) in Read.
  rewrite Arg in Read. injection Read as <-.
  pose proof (ExitHeap.transfer_exit additions _ _ _ _ _ _ (NativeUnrTableLogic.Normal success)
    _ _ _ _ _ Begin Arg Run End Events Prefix Names Store Low) as Both.
  destruct (proj2 Both x eq_refl eq_refl) as (Extended & (d & token & D & [Lo Hi] & _ & Ops) & _).
  destruct (remembers (store_before x) n _ extra token Current Lo) as [Min Bound].
  pose proof (reserved _ _ _ Bound) as Old.
  split; [exact (Delivery (NativeUnrBufferHost.bare (store_before (imported x additions)))
    eq_refl (NativeUnrTableNames.numbered_none _ _ _ _ _))|].
  split; [exact Extended|]. split; [exact (after_definition additions x _ _ _ z Begin Arg Run End)|].
  exists fs,E,picks,own,h,d,token. split; [exact Events|]. split; [exact Prefix|].
  split; [exact Names|]. split; [exact Store|]. split; [exact Low|].
  split; [exact D|]. split; [exact (conj Min Hi)|]. split; [exact Old|]. split; [exact Ops|]. split.
  { intros past Earlier.
    exact (reserved _ _ _ (proj2 (remembers _ _ _ extra _ Earlier Lo))). }
  intros p r valid Result.
  refine (proj2 Old (VExp (RClass C_Acceptance) (RClass C_Rejection) true
    (acceptance_object p r valid)) _ [PSome] p r valid eq_refl).
  unfold stock, saved, saved_inputs, incoming. rewrite Result. do 4 (apply in_or_app; right).
  now left.
Qed.

Lemma reserve_inputs : forall initial s prior, Hist.follows initial s ->
  Hist.follows initial (bring_in s prior).
Proof.
  intros initial s prior Past.
  exact (Hist.Reserve initial s (incoming s prior) _ Past (least_clock s prior)).
Qed.

Definition program_after a N global layout args extra :=
  forall moving x g f T functions above i d s k e,
  functions define_point = None ->
  let prior := flat_map temporaries args ++ extra in
  Hist.follows (bring_in a prior) s ->
  let E := host x in let route := NativeUnrInPlaceCalls.dispatch E in
  let run := caller_at E N global layout T functions route in
  let bs := [NativeUnrInPlaceCalls.object_at moving (reached_by x g); definition_argument x] in
  makes_call (fun call => caller_above E N global layout T functions route
    (S k) call above i args d s) (run (S k)) define_point bs e (store_before x) ->
  reached (store_before x) /\ next s <= next (store_before x) /\
  (forall o u, run (above + S k) i args d s = Some o -> ends_on o u ->
    (forall initial, Hist.follows initial a -> Hist.follows initial u) /\
    bring_in u (saved_inputs s args o (incoming a extra)) = u /\
    next_definition s args o u (incoming a extra) /\ NativeCxxTokens.later s u /\ reached u) /\
  let program := run (above + S k) i args d s in
  let result := NativeUnrInPlaceCalls.response (store_before x)
    (route k define_point bs e (store_before x)) program in
  (fetch (memory (store_before x)) (reached_by x g) = None -> program = Some Undefined) /\
  (forall bad, NativeUnrInPlaceCalls.gap_input x g f bad -> f <> F_revision ->
     result (NativeUnrInPlaceCalls.rejected_at x g f bad)) /\
  ((below (next (store_before x)) (memory (store_before x)) -> lendable x g f) -> f <> F_revision ->
   result (fun reply t =>
    NativeUnrLentMachine.define_result kernel_beyond x g f reply /\
    revision_exit x g t /\
    (reply = Returned t success -> issued kernel_beyond x g f t /\ publication_history x g t /\
      check_after x g t /\
      exists d h token, denoted x d /\
        fetch (memory t) (reached_by x g) =
          Some (under h (enc_context (context_definitions x ++ [d]) (Some token))) /\
        earlier_than a prior token /\
        (forall past, values_under (next s) past -> earlier_than s past token) /\
        fresh_for_history (store_before x) t token /\
        logged_reads (context_definitions x ++ [d]) token t))).

Local Lemma program_at : forall a N global layout args extra, aged (next a) (store_objects a) ->
  tables_at (next (bring_in a (flat_map temporaries args ++ extra))) N global layout ->
  program_after a N global layout args extra.
Proof.
  intros a N global layout args extra Age Tables.
  intros moving x g f T functions above i d s k e External.
  intros prior Trace E route run bs Call.
  pose proof (proj2 (proj2 (includes_tokens a prior))) as Bound.
  destruct (Hist.mixed_history _ _ (imported_reached a prior Age) Trace) as [Rs Later].
  pose proof (tables_later _ _ _ _ _ Later Tables) as Free.
  assert (Pass : Forall (passes_below (next s)) args).
  { apply (proj2 (passed_under _ _)). eapply rvs_mono; [exact Later|].
    unfold prior, values_under in Bound. apply Forall_app in Bound as [Passed _].
    apply Forall_forall. intros [v|q|q] Arg; try exact I.
    apply (proj1 (Forall_forall _ _) Passed). apply in_flat_map.
    exists (RVal v). split; [exact Arg|now left]. }
  destruct (NativeUnrInPlaceCalls.nested_member moving x g f N global layout T functions above
    i args d s k e External Free Rs Pass Call)
    as (Rx & Time & Outer & Expired & Whole & Gap).
  split; [exact Rx|]. split; [exact Time|]. split.
  { intros o u Done End. destruct (Outer o u Done End) as [[Ru LaterRun] Result].
    split.
    { intros initial Past.
      eapply Hist.Called; [|exact Free|right; right; reflexivity|exact (fun _ => Pass)|exact Done|exact End].
      exact (Hist.follow_on _ _ _ (reserve_inputs _ _ prior Past) Trace). }
    split; [|exact (conj (carried _ _ _ _ _) (conj LaterRun Ru))].
    apply clock_unchanged; [exact Ru|].
    assert (Held : values_under (next s) (flat_map temporaries args ++ incoming a extra)).
    { eapply values_mono; [exact Later|].
      pose proof (proj2 (proj1 (least_clock a prior _) (le_n _))) as All.
      unfold prior, incoming, values_under in All |- *. rewrite !Forall_app in All |- *. tauto. }
    pose proof (proj2 (proj1 (least_clock s _ _)
      (Nat.eq_le_incl _ _ (f_equal next (clock_unchanged _ _ Rs Held))))) as Live.
    pose proof (values_mono _ _ _ (proj1 (proj2 LaterRun)) Live) as Inputs.
    unfold saved_inputs, incoming, values_under in Inputs |- *.
    rewrite Forall_app in Inputs. rewrite Forall_app. split; [exact (proj1 Inputs)|].
    apply Forall_app. split; [|exact (proj2 Inputs)].
    destruct o as [t [v|p|p]| | |]; try constructor; [|constructor].
    cbn [ends_on] in End. subst t. exact (Result (RVal v) eq_refl). }
  intros program result. split; [exact Expired|]. split; [exact Gap|]. intros Ready Name.
  specialize (Ready (reached_cells_below _ Rx)).
  destruct (Whole Ready Name) as [Stop|(reply & t & Answer & Ended & Inner & W & Revision & Install)].
  - now left.
  - right. exists reply,t. split; [exact Answer|]. split; [exact Ended|]. split; [exact Inner|].
    split; [exact W|]. split; [exact Revision|]. intro Yes.
    destruct (Install Yes) as [Issued History]. split; [exact Issued|]. split; [exact History|].
    split; [exact (following _ _ _ (fun _ => History))|].
    assert (Stored : stored_publications x g t).
    { refine (stored_install x g t (proj1 (proj2 (proj2 Ready))) (stored_reached _ _ Rx
        (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Rx))) Inner _).
      rewrite Yes in W.
      destruct (installed_reply _ _ _ _ _ Ready Name W)
        as (d' & token & h & M & D & Adm & [_ Prev] & Write & Read & Lo).
      exists d',token,h,M. split; [exact D|]. split; [exact Adm|]. split.
      - exact (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ (Prev Rx))).
      - exact (conj Write (conj Read Lo)). }
    destruct Stored as (def & h & token & D & Read & Fresh & Logs).
    exists def,h,token. split; [exact D|]. split; [exact Read|].
    pose proof (Nat.le_trans _ _ _ Time (proj1 (proj1 Fresh))) as Before.
    split; [exact (reserved _ _ _ (Nat.le_trans _ _ _ Later Before))|].
    split; [|exact (conj Fresh Logs)].
    intros past Held. apply reserved. now rewrite (clock_unchanged s past Rs Held).
Qed.

(* Arbitrary table providers can use a prior reservation. For the
   program's actual dictionaries and field tables, compute it here. *)
Definition programs a := forall N args extra,
  (forall global layout,
    tables_at (next (bring_in a (flat_map temporaries args ++ extra))) N global layout ->
    program_after a N global layout args extra) /\
  (forall gs layouts,
    program_after a N (look gs) (fun c => table_lookup c layouts) args
      (table_values N gs layouts ++ extra)).

Lemma programs_at : forall a, aged (next a) (store_objects a) -> programs a.
Proof.
  intros a Age N args extra. split.
  - intros global layout Tables. exact (program_at _ _ _ _ _ _ Age Tables).
  - intros gs layouts. apply program_at; [exact Age|]. apply listed_tables.
    pose proof (proj2 (proj2 (includes_tokens a
      (flat_map temporaries args ++ (table_values N gs layouts ++ extra))))) as Held.
    unfold values_under in Held. rewrite !Forall_app in Held. exact (proj1 (proj2 Held)).
Qed.

(* Keep the caller's original exit and the restart that reserves its
   result, arguments, retired objects and all saved inputs. *)
Definition reserved_programs a saved :=
  let ready := bring_in a saved in programs a /\ reached ready /\ programs ready.

Lemma reserve_programs : forall a saved, aged (next a) (store_objects a) ->
  reserved_programs a saved.
Proof.
  intros a saved Age. pose proof (imported_reached a saved Age) as R.
  exact (conj (programs_at a Age) (conj R (programs_at _ (reached_aged _ R)))).
Qed.

Theorem resume_program : forall j es r a, post j es r -> ends_on r a ->
  symbol j = entry_point -> forall prior,
    reserved_programs a (saved_inputs (store_at j) (arguments j) r prior).
Proof.
  intros j es r a [_ Ok] Exit Sym.
  assert (Live : live a).
  { destruct j as [c im|x|c im|x]; try discriminate Sym;
      destruct r; try contradiction Exit; cbn [ends_on] in Exit; subst a;
      unfold check_exit, gap_exit, advances_store in Ok; tauto. }
  intro prior. exact (reserve_programs a _ (stack_age _ _ Live)).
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

Definition after_call s args o t prior :=
  kept_frame s t /\ continues s t /\ next_definition s args o t prior /\
  let saved := saved_inputs s args o prior in
  (forall initial, Hist.follows initial s -> Hist.follows initial (bring_in t saved)) /\
  (aged (next s) (store_objects s) -> reserved_programs t saved).

Lemma carry_call : forall s args o t prior, kept_frame s t ->
  (forall initial, Hist.follows initial s -> Hist.follows initial t) ->
  after_call s args o t prior.
Proof.
  intros s args o t prior Frame Add.
  split; [exact Frame|]. split; [exact (continue_call s t Add)|]. split; [apply carried|]. split.
  - intros initial Past. apply reserve_inputs. exact (Add _ Past).
  - intro Age. apply reserve_programs. destruct Frame as [Time [Same _]].
    rewrite (NativeKernelTokens.frame_objects s t Same). exact (aged_later _ _ _ Age Time).
Qed.

Theorem exit_history : forall prior i s es u o t,
  let H := integrated prior in
  start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o -> ends_on o t ->
  after_call (store_at i) (arguments i) o t prior.
Proof.
  intros prior i s es u o t H Begin Arg Path Exit End.
  destruct (project_exit prior _ _ _ _ _ _ Begin Arg Path Exit)
    as (a & gs & b & S & Read & Run & Done).
  apply carry_call.
  { destruct (ExitHeap.caller_exit prior _ _ _ _ _ Begin Path Exit) as (j & A & Ok & _).
    change (observe_arguments H s = Some j) in A. rewrite Arg in A. injection A as <-.
    pose proof (nondefining_frame _ _ _ _ Ok End) as Simple.
    destruct i as [|x| |]; try exact Simple.
    exact (imported_frame _ _ _ (proj1 (live_exit prior x _ _ _ _ _ S Read Run Done End))). }
  intros initial Trace.
  eapply Hist.Calls; [|exact (entered_call prior i _ _ _ _ S Read Run Done)|exact End].
  destruct i; try exact Trace. exact (reserve_inputs _ _ prior Trace).
Qed.
