(* The same cell, generation and allocator label carry the caller's
   Context through the checked entry and back to the caller. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation
  NativeKernelArgumentOwners NativeKernelReachedTokens
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine NativeKernelLentCalls
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine
  NativeUnrHost NativeUnrScope NativeUnrEveryPlatform NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrContextPlace NativeUnrInPlace NativeUnrInPlaceHost NativeUnrGapHost
  NativeUnrPublicationHistory NativeUnrImportedHistory NativeUnrFreshHost NativeUnrIntegrated.
From CppL Require NativeUnrIntegratedPublication NativeKernelCallPoints NativeUnrNestedHistory NativeUnrRepeatedPublication.
From CppL Require NativeUnrIntegratedLimits NativeUnrIntegratedExecution NativeUnrPlatforms NativeUnrBufferEndpoint
  NativeUnrLent NativeUnrCallerHistory NativeKernelTokens NativeCxxTokens NativeUnrRevisionHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module B := NativeUnrBufferEndpoint.

Local Abbreviation real := (made_plainly B.point B.stepP B.exitP B.initial fit).
Local Abbreviation caller x pi := (on_host x (NativeUnrPlatforms.replying (host x) pi)).

Local Definition same_result E es (o out : outcome state rv) :=
  match o,out with
  | Returned _ a, Returned _ b => b = a
  | Raised _ e, Raised _ z => z = e /\ caused E es z
  | _, _ => False
  end.

(* Failure must be witnessed on the concrete trace even if an internal
   member took more steps than its projected library operation. *)
Local Lemma concrete_result : forall H i s es z o gs out,
  completes H i s -> NativeUnrTarget.path H s es z -> observe_exit H z = Some o ->
  same_result (environment i) gs o out -> same_result (environment i) es o out.
Proof.
  intros * [_ Done] Path Exit Same. destruct (Done _ _ Path) as [_ Post].
  rewrite Exit in Post. destruct Post as [_ [Cause _]].
  destruct o as [t r|t e| |]; try exact Same.
  destruct out as [|u w| |]; try contradiction. destruct Same as [-> _]. exact (conj eq_refl Cause).
Qed.

Definition whole_place_result prior x g f :=
  exists N, assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
  forall sigma, exists pi, let H := integrated prior in
    let i := Define (in_cell x g f N) in
    let s := Calling B.point i sigma pi in
    let y := imported (caller x pi) prior in
    start H source_octets define_point s /\ completes H (answered i pi) s /\
    NativeUnrIntegratedLimits.capacity prior define_point i sigma pi /\
    (forall es u, NativeUnrTarget.path H s es u ->
      NativeUnrIntegratedExecution.finished prior define_point i sigma pi es u) /\
    forall es z o, NativeUnrTarget.path H s es z -> observe_exit H z = Some o ->
      (forall t, ends_on (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t ->
        NativeCxxTokens.later (store_before y) t /\
        NativeUnrIntegratedPublication.next_definition (store_before x)
          [RLoc (reached_by x g);definition_argument x]
          (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t prior /\
        NativeUnrIntegratedPublication.continues (store_before x) t) /\
      in_place_exit y g f es o /\
      (forall n past extra, prior = watermark n :: extra ->
        NativeUnrFreshHost.history n past ->
        let input := in_cell (caller x pi) g f N in
        exists t u, ends_on o t /\
          ends_on (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) u /\
          next u = next t /\
          NativeUnrFreshHost.history (next u)
            (exit_context input t ++ incoming (store_before input) extra ++ past)) /\
      forall t, resume kernel_beyond (memory (store_before x)) (reached_by x g) f o = Returned t success ->
        committed kernel_beyond y g f t /\
        NativeUnrNestedHistory.issued kernel_beyond y g f t /\
        NativeUnrIntegratedPublication.stored_publications y g t /\
        (NativeKernelCallPoints.aged (next (store_before x)) (store_objects (store_before x)) ->
          NativeUnrRepeatedPublication.publication_history y g t) /\
        NativeUnrIntegratedPublication.check_after y g t /\
        exists d token, denoted x d /\
          fetch (memory t) (reached_by x g) =
            Some (under (renewed kernel_beyond f) (enc_context (context_definitions x ++ [d]) (Some token))) /\
          earlier_than (store_before x) prior token.

Theorem define_in_cell : forall prior x g f owners,
  lendable x g f -> f <> F_revision ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  NativeUnrLent.of_the_context x (definition_argument x) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  fit (host x) -> real (context_before x) ->
  whole_place_result prior x g f.
Proof.
  intros prior x g f owners Hx Name Layout Given Fit Made.
  destruct (in_cell_owed _ _ _ _ Hx Name Layout Given) as (N & Put & Owed).
  exists N. split; [exact Put|]. intros sigma.
  destruct (ready_call prior _ sigma Owed Fit Made) as (pi & Begin & Done).
  exists pi. cbv zeta.
  split; [exact Begin|]. split; [exact Done|].
  split; [exact (NativeUnrIntegratedLimits.stack prior _ _ _ _ Begin)|].
  split; [intros es u Path; exact (proj2 (NativeUnrIntegratedExecution.execute prior) _ _ _ _ _ _ Begin Path)|].
  intros es z o Path Exit.
  destruct (project_exit prior _ _ (Define (in_cell (caller x pi) g f N)) _ _ _ Begin eq_refl Path Exit)
    as (a & gs & b & S & Read & Run & End).
  destruct (fresh_in_cell prior (caller x pi) g f N a gs b o Hx Put S Read Run End)
    as [[Well [Same History]] Fresh].
  set (y := imported (caller x pi) prior).
  pose proof (fun t At => resumed_frame prior (caller x pi) g f N a gs b o t Hx Put S Read Run End At)
    as Frame.
  pose proof (imported_ready (caller x pi) g f prior Hx) as Ready.
  assert (Call : forall t, ends_on
    (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t ->
    NativeUnrCallerHistory.invoked y g f gs o t).
  { intros t At. right. split; [exact Ready|]. split; [exact Name|].
    exists N. split; [exact Put|]. split; [|exact At].
    unfold y. rewrite <- (prepared_cell prior (caller x pi) g f N Hx Put).
    exact (NativeUnrIntegratedPublication.entered_call prior (Define (in_cell (caller x pi) g f N))
      _ _ _ _ S Read Run End). }
  split.
  { intros t At. split; [exact (proj1 (Frame t At))|].
    split; [apply NativeUnrIntegratedPublication.carried|].
    apply NativeUnrIntegratedPublication.continue_call. intros initial Past.
    eapply NativeUnrCallerHistory.DefineAt; [|exact (Call t At)].
    exact (NativeUnrIntegratedPublication.reserve_inputs _ _ prior Past). }
  split.
  - split; [exact Well|]. split; [|exact History].
    exact (concrete_result _ _ _ _ _ _ gs (resume kernel_beyond (memory (store_before x))
      (reached_by x g) f o) Done Path Exit Same).
  - split.
    + intros n past extra Eq Previous. subst prior. set (input := in_cell (caller x pi) g f N).
      destruct History as (u & At & _).
      change (ends_on (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) u) in At.
      destruct (proj2 (Frame u At)) as (t & Final & Time). exists t,u. split; [exact Final|].
      split; [exact At|]. split; [exact Time|]. rewrite Time.
      exact (NativeUnrFreshHost.After n past extra input a gs b o t Previous S Read Run End Final).
    + intros t Ok.
      change (extends_in_place kernel_beyond y g f
        (Some (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o))) in Well.
      rewrite Ok in Well. pose proof (commit_named _ _ _ _ _ kernel_beyond_past Ready Name Well) as Commit.
      assert (At : ends_on
          (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t) by now rewrite Ok.
      pose proof (proj1 (Frame t At)) as Later.
      split; [exact Commit|]. split.
      { exact (NativeUnrNestedHistory.installed_issued _ _ _ _ _ (proj1 Later)
          (fun _ => Commit) (installed_in_cell _ _ _ _ Ready Well)). }
      pose proof (NativeUnrIntegratedPublication.reserved_values (store_before x) prior (proj1 Ready)) as All.
      assert (Publish : NativeUnrIntegratedPublication.stored_publications y g t).
      { refine (NativeUnrIntegratedPublication.stored_install y g t (proj1 (proj2 (proj2 Ready))) All Later _).
        exact (NativeUnrLocation.cell_write _ _ _ _ _ _ Well
          (NativeUnrIntegratedPublication.parameter_bound y (NativeUnrMemberHistory.stored_under _ _ All))). }
      split; [exact Publish|]. split.
      * intro Age. apply (NativeUnrIntegratedPublication.reached_publications _ _ _ Publish).
        rewrite (NativeKernelTokens.frame_objects (store_before y) t (proj2 (proj2 Later))).
        apply (NativeKernelCallPoints.aged_later _ (next (store_before x)) _ Age).
        exact (Nat.le_trans _ _ _ (proj1 (includes_tokens (store_before x) prior)) (proj1 (proj2 Later))).
      * split; [|exact (Fresh _ Ok)].
        apply NativeUnrIntegratedPublication.following. intro Live.
        apply (NativeUnrIntegratedPublication.reached_publications _ _ _ Publish).
        exact (NativeUnrIntegratedPublication.stack_age _ _ Live).
Qed.

Definition gap_place_result prior E low dep s p f ds r arg d :=
  exists N, assign false (memory s) p (enc_context ds r) = Some N /\
    forall sigma, exists pi, let H := integrated prior in
      let i := DefineGap (gap_cell E low dep s p f ds r arg d N) in
      let b := Calling B.point i sigma pi in
      start H source_octets define_point b /\ completes H (answered i pi) b /\
      NativeUnrIntegratedLimits.capacity prior define_point i sigma pi /\
      (forall es u, NativeUnrTarget.path H b es u ->
        NativeUnrIntegratedExecution.finished prior define_point i sigma pi es u) /\
      forall es z o, NativeUnrTarget.path H b es z -> observe_exit H z = Some o ->
        (forall t, ends_on (resume kernel_beyond (memory s) p f o) t ->
          NativeUnrRevisionHistory.kept_frame s t /\
          (exists v, ends_on o v /\ next t = next v) /\
          NativeUnrIntegratedPublication.next_definition s [RLoc p;arg]
            (resume kernel_beyond (memory s) p f o) t prior /\
          NativeUnrIntegratedPublication.continues s t) /\
        gap_exit_at (NativeUnrPlatforms.replying E pi) s p f ds r arg d es o.

Theorem gap_in_cell : forall prior E low dep s p f ds r arg d owners,
  below (next s) (memory s) -> fetch (memory s) p = Some (under f (enc_context ds r)) ->
  f <> F_revision -> argument_is s (enc_any_definition d) arg ->
  (forall q, arg = RMove q -> apart q p) -> walk_definition d = false ->
  native E low kernel_underlying (enc_context ds r :: owners) ->
  (exists q rest, arg = RLoc q /\ root q = root p /\
     NativeCxxValue.path q = NativeCxxValue.path p ++ rest) \/
    exposes (memory s) owners arg (enc_any_definition d) ->
  fit E -> real (enc_context ds r) ->
  gap_place_result prior E low dep s p f ds r arg d.
Proof.
  intros prior E low dep s p f ds r arg d owners Below F Name Arg Ap Gap Layout Given Fit Made.
  destruct (gap_owed E low dep s p f ds r arg d owners Below F Name Arg Ap Gap Layout Given)
    as (N & A & Owed).
  exists N. split; [exact A|]. intros sigma.
  destruct (ready_call prior _ sigma Owed Fit Made) as (pi & Begin & Done).
  exists pi. cbv zeta.
  set (j := DefineGap (gap_cell (NativeUnrPlatforms.replying E pi) low dep s p f ds r arg d N)).
  split; [exact Begin|]. split; [exact Done|].
  split; [exact (NativeUnrIntegratedLimits.stack prior _ _ _ _ Begin)|].
  split; [intros es u Path; exact (proj2 (NativeUnrIntegratedExecution.execute prior) _ _ _ _ _ _ Begin Path)|].
  intros es z o Path Exit.
  destruct (project_exit prior _ _ j _ _ _ Begin eq_refl Path Exit)
    as (a & gs & b & S & Read & Run & End).
  pose proof (NativeUnrIntegratedPublication.entered_call prior j _ _ _ _ S Read Run End) as Obs.
  destruct (observed_gap _ _ _ _ _ _ _ _ _ _ _ _ _ F Name Arg Ap A Obs) as [Refused [Same Hist]].
  split.
  { intros t At. split.
    { apply (NativeUnrRevisionHistory.passed_frame _ _ arg);
        destruct (resume kernel_beyond (memory s) p f o); try contradiction At;
        cbn [ends_on] in At; subst t;
        first [exact (proj1 Refused)|exact (proj1 (proj2 (proj2 Refused)))]. }
    split.
    { destruct (resumed_store _ _ _ _ _ At) as (v & h & Last & Clock & _). exists v. now split. }
    split; [apply NativeUnrIntegratedPublication.carried|].
    apply NativeUnrIntegratedPublication.continue_call.
    destruct Hist as (u & Last & Keep).
    assert (u = t) by (destruct (resume kernel_beyond (memory s) p f o); try contradiction;
      exact (eq_trans (eq_sym Last) At)). now subst u. }
  split; [exact Refused|]. split; [|exact Hist].
  exact (concrete_result _ _ _ _ _ _ gs (resume kernel_beyond (memory s) p f o) Done Path Exit Same).
Qed.
