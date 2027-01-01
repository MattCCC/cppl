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
From CppL Require NativeUnrOwnedPublication NativeUnrPublicationReturn.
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
Local Lemma earlier_stack : forall s t prior, below (next s) (memory s) ->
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

Definition first_check prior i s :=
  forall x es u c, i = Define x ->
    NativeUnrTarget.path (integrated prior) s es u ->
    observe_exit (integrated prior) u = Some (Returned (before c) success) ->
    fetch (memory (before c)) (context_place x) = Some (context_held c) ->
    forall later im a gs b, let H := integrated later in
      start H source_octets entry_point a -> observe_arguments H a = Some (Check c im) ->
      NativeUnrTarget.path H a gs b ->
      publication_history (imported x prior) None (before c) /\
      forall t r v, observe_exit H b = Some (Returned t r) -> verdict_of r = Publishes v ->
        authentic c r v t.

Theorem origin : forall prior i s,
  start (integrated prior) source_octets (symbol i) s ->
  observe_arguments (integrated prior) s = Some i -> first_check prior i s.
Proof.
  intros prior i s Begin Args x es u c -> Path End Get later im a gs b H CheckStart A CheckPath.
  destruct (original later _ _ CheckStart) as (j & Read & _ & Input & _).
  change (observe_arguments H a = Some j) in Read. rewrite A in Read. injection Read as <-.
  pose proof (proj1 (proj1 (caller_exact c im) (proj1 Input))) as Stack.
  pose proof (after_definition prior x s es u (before c) Begin Args Path End Stack) as History.
  split; [exact History|]. intros t r v Return Verdict.
  destruct (check_storage later c im _ _ _ _ CheckStart A CheckPath Return)
    as ([_ [[_ [Mem [Le _]]] (_ & _ & _ & _ & Publishes)]] & Ret).
  pose proof (Publishes v Verdict) as Pub. destruct (Ret v Verdict) as [Own Back].
  split; [exact Pub|]. split; [exact Own|]. split; [exact Back|].
  destruct History as (d & h & token & _ & At & [[_ Bound] _] & All).
  destruct (All [] _ (Start _)) as [Before Linked].
  change (fetch (memory (before c)) (context_place x) =
    Some (under h (enc_context (context_definitions x ++ [d]) (Some token)))) in At.
  rewrite Get in At. apply some_same in At.
  pose proof (same_context F_definitions h (definitions c) (context_definitions x ++ [d])
    (revision c) (Some token) At) as Same.
  pose proof (proj2 (context_unique _ _ _ _ Same)) as Rev.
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
