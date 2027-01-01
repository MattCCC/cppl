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
From CppL Require NativeUnrIntegratedContinuation NativeUnrClosed.
From CppL Require NativeUnrIntegratedPublication NativeKernelCallPoints NativeUnrNestedHistory NativeUnrRepeatedPublication.
From CppL Require NativeUnrIntegratedLimits NativeUnrIntegratedExecution NativeUnrPlatforms NativeUnrBufferEndpoint
  NativeUnrLent NativeUnrCallerHistory NativeKernelTokens NativeCxxTokens NativeUnrRevisionHistory.
From CppL Require NativeKernelArgumentImage NativeUnrBoundPublication NativeCxxFrames NativeCxxHeapLogic
  NativeKernelDefine NativeUnrPublishedHeap NativeUnrContextAssignment NativeUnrContextLifetime
  NativeUnrDefinitionParameter NativeUnrReturnCopies NativeUnrTableLogic NativeUnrBufferMachine
  NativeUnrTableNames NativeUnrTableLibrary.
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

(* The outer field may have a different name. The Context it exposes
   is the one the call made, also on rejection or unwind. *)
Definition returned_context t p :=
  forall name ds rev, fetch (memory t) p = Some (under name (enc_context ds rev)) ->
    real (enc_context ds rev).

Local Lemma resumed_context : forall prior i s es z o M p f t,
  let H := integrated prior in
  start H source_octets define_point s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es z -> observe_exit H z = Some o ->
  (forall v, NativeUnrIntegratedContinuation.retained i v = fetch (memory v) (local_place p)) ->
  ends_on (resume kernel_beyond M p f o) t -> returned_context t p.
Proof.
  intros prior i s es z o M p f t H Begin Arg Path Exit At Ends.
  destruct (NativeUnrIntegratedContinuation.continue_after prior _ _ _ _ _ _ Begin Arg Path Exit)
    as (Post & v & w & Store & Get & Made & _).
  destruct (NativeUnrIntegratedContinuation.stored_context _ _ _ Post)
    as (v' & ds & rev & Final & Read).
  rewrite Store in Final. injection Final as <-.
  rewrite Read in Get. injection Get as <-.
  destruct (resumed_store _ _ _ _ _ Ends) as (u & h & Last & _ & Put).
  assert (v = u) by (destruct o; try contradiction; cbn [ends_on] in Last; subst u; now injection Store).
  subst u. rewrite At in Read.
  intros name other r F.
  pose proof (proj2 (exposed_context _ _ _ _ _ _ _ Read Put) _ _ _ F) as Same.
  rewrite Read in Same. now rewrite <- (some_same _ _ Same).
Qed.

Local Lemma ready_session : forall prior i sigma, owed i -> fit (environment i) ->
  real (context_given i) ->
  exists pi, let G := integrated prior in let b := Calling B.point i sigma pi in
    start G source_octets (symbol i) b /\ completes G (answered i pi) b /\
    NativeUnrIntegratedPublication.mixed_session prior (answered i pi) b.
Proof.
  intros prior i sigma O Fit Made.
  destruct (ready_call prior i sigma O Fit Made) as (pi & Begin & Done).
  exists pi. split; [exact Begin|]. split; [exact Done|].
  apply NativeUnrIntegratedPublication.session_trace; [now rewrite symbol_answered|reflexivity].
Qed.

(* An observed revision suffices to start the next call after any
   sequence of checked reads, copies, moves and releases. *)
Definition after_copies t p :=
  forall name ds token, fetch (memory t) p = Some (under name (enc_context ds (Some token))) ->
  forall seen u, NativeUnrRepeatedPublication.checked_since t seen u ->
  forall q h other, fetch (memory u) q = Some (under h (enc_context other (Some token))) ->
    other = ds /\ below (next u) (memory u) /\ real (enc_context other (Some token)) /\
    forall prior j sigma, context_given j = enc_context other (Some token) ->
      owed j -> fit (environment j) ->
      exists pi, let G := integrated prior in let b := Calling B.point j sigma pi in
        start G source_octets (symbol j) b /\ completes G (answered j pi) b /\
        NativeUnrIntegratedPublication.mixed_session prior (answered j pi) b.

Lemma copies_ready : forall x g t, returned_context t (reached_by x g) ->
  NativeUnrIntegratedPublication.stored_publications x g t -> after_copies t (reached_by x g).
Proof.
  intros x g t Made (d & f & issued & _ & Orig & _ & Logs) name ds token At seen u Trace q h other Get.
  pose proof (Made _ _ _ At) as Context.
  rewrite At in Orig.
  destruct (NativeUnrClosed.context_unique _ _ _ _
    (same_context _ _ _ _ _ _ (some_same _ _ Orig))) as [Eq Tokens].
  injection Tokens as <-. subst ds.
  pose proof (proj1 (proj1 (Logs _ _ Trace))) as All.
  pose proof (NativeUnrRepeatedPublication.visible_links _ _ _ _ _ All) as Linked.
  pose proof (NativeUnrRepeatedPublication.linked_read _ _ _ _ _ _ _ _ Linked Get) as Same.
  subst other. split; [reflexivity|]. split; [exact (proj1 All)|]. split; [exact Context|].
  intros prior j sigma Eq O Fit. apply ready_session; [exact O|exact Fit|now rewrite Eq].
Qed.

Module Pub := NativeUnrIntegratedPublication.

(* The real receiver and the local one reserve the same identities.
   A field rename has an inverse even inside a versioned element. *)
Local Lemma receiver_clock : forall i a p f arg,
  Pub.receiver_input i a p f arg ->
  forall extra, next (bring_in (store_at i) extra) = next (bring_in a extra).
Proof.
  intros i [M n] p f arg (_ & _ & _ & Clock & ds & r & _ & Read & Put) extra.
  destruct (store_at i) as [N k]. cbn [memory next] in *. subst k.
  apply Nat.le_antisymm.
  - exact (renamed_clock extra _ _ n p _ F_definitions Read Put).
  - assert (Shape : forall x y, under f (enc_context ds r) <> VPair x y) by discriminate.
    pose proof (written_place _ _ _ _ _ Read Shape Put) as Written.
    apply (renamed_clock extra _ _ n p _ f Written).
    rewrite (NativeUnrBoundPublication.overwrite _ _ _ _ _ Read Shape Put).
    exact (same_write _ _ _ Read).
Qed.

Module Published := NativeUnrPublishedHeap.

(* The retained receiver supplies the two assignments and both named
   returns on the same member heap. *)
Definition members_at d p w :=
  (exists ds rev, w = enc_context ds rev /\ Published.context_operations (NativeUnrBufferMachine.client d) d p ds rev /\
     NativeUnrContextAssignment.destinations d p ds rev /\
     NativeUnrContextLifetime.temporary d p ds rev) /\
  let q := NativeUnrTableLibrary.spot_place (NativeUnrDefinitionParameter.local_view p) in
  NativeUnrReturnCopies.physical_copy d q (RClass C_Context) w w []
    (fun _ u cells => u = w /\ cells = []) (NativeUnrReturnCopies.recorded (NativeUnrBufferMachine.client d) w) /\
  NativeUnrReturnCopies.const_return d q (RClass C_Context) w w [] (fun _ u cells => u = w /\ cells = []).

Local Lemma use_members : forall h p ds rev, NativeUnrTableNames.numbered h ->
  below (next (NativeUnrBufferMachine.client h)) (memory (NativeUnrBufferMachine.client h)) ->
  Published.context_operations (NativeUnrBufferMachine.client h) h p ds rev ->
  members_at h p (enc_context ds rev).
Proof.
  intros h p ds rev Names Fresh Ops.
  split.
  - exists ds,rev. split; [reflexivity|]. split; [exact Ops|].
    split.
    + apply NativeUnrContextAssignment.assign_retained; [exact Names|exact Fresh|exact (proj1 Ops)].
    + apply NativeUnrContextLifetime.automatic_context; [exact Names|exact Fresh|exact (proj1 Ops)].
  - pose proof (proj1 (proj2 Ops)) as Here.
    destruct (NativeUnrReturnCopies.copy_context
      h _ ds rev Names (proj1 Here)) as [Copy Local].
    exact (conj Copy (Local Here)).
Qed.

(* The generation in the caller's cell survives both private writes.
   The unversioned local place alone would not justify a caller read. *)
Local Lemma restored_receiver : forall M p v N ds r name L k,
  fetch M p = Some v -> fetch N (local_place p) = Some (enc_context ds r) ->
  expose_field M p name N = Some L -> below k N ->
  fetch L p = Some (under name (enc_context ds r)) /\ below k L.
Proof.
  intros * Before Now Back Low. unfold expose_field in Back. rewrite Now in Back.
  unfold write_field, stamp in Back. unfold fetch in Before, Now |- *.
  cbn [local_place root] in Now.
  destruct (lookup (root p) M) as [[j x]|]; [|discriminate].
  destruct (current p (Cell j x)) eqn:Live; [|discriminate].
  destruct (lookup (root p) N) as [[g y]|] eqn:At; [|discriminate].
  cbn [current local_place version NativeCxxValue.path contents] in Now.
  cbn [generation contents] in Back.
  destruct (path_set _ _ _) as [z|] eqn:Write; [|discriminate]. injection Back as <-.
  split; [|now apply NativeCxxHeapLogic.below_update].
  rewrite (NativeCxxFrames.update_same _ _ _ _ At).
  change (current p (Cell j z) = true) in Live. rewrite Live.
  exact (NativeKernelDefine.path_get_set _ _ _ _ _ Now ltac:(discriminate) Write).
Qed.

Definition returned_members prior s es o a p t :=
  exists result fs E picks own h,
    let actual := NativeUnrBufferMachine.client h in
    o = Published.observed actual result /\ es = fs ++ [Published.last_action result] /\
    NativeUnrTarget.path (integrated prior) s fs (Within B.point (Published.leaving E picks own h result)) /\
    NativeUnrTableNames.numbered h /\ next t = next actual /\
    exists ds rev name N, let v := enc_context ds rev in
      fetch (memory actual) (local_place p) = Some v /\
      expose_field (memory a) p name (memory actual) = Some (memory t) /\
      fetch (memory t) p = Some (under name v) /\
      assign false (memory t) p v = Some N /\
      members_at (NativeUnrTableLogic.with_client (State N (next t)) h) p v.

Local Lemma after_restore : forall prior i a p f arg s es u o t,
  let H := integrated prior in
  start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
  Pub.receiver_input i a p f arg ->
  ends_on (resume kernel_beyond (memory a) p f o) t -> returned_members prior s es o a p t.
Proof.
  intros prior i a p f arg s es u o t H Begin Args Path Exit
    (_ & _ & Params & _ & defs & old & _ & Before & _) Done.
  destruct (Published.caller_exit prior _ _ _ _ _ Begin Path Exit)
    as (k & Read & Post & last & result & Last & fs & E & picks & own & h &
      Events & Prefix & Names & Store & Low & _).
  change (observe_arguments H s = Some k) in Read. rewrite Args in Read. injection Read as <-.
  destruct (resumed_store _ _ _ _ _ Done) as (v & name & Final & Time & Back).
  rewrite Last in Post, Final.
  assert (Equal : last = v) by (destruct result; exact Final). subst v.
  destruct (Published.receiver_value _ _ _ _ Post) as (ds & rev & _ & Found).
  assert (Here : fetch (memory last) (local_place p) = Some (enc_context ds rev)).
  { assert (Receiver : Published.receiver i = RLoc (local_place p)).
    { transitivity (List.hd (RVal VUnit) (arguments i)); [destruct i; reflexivity|now rewrite Params]. }
    rewrite Receiver in Found. exact Found. }
  destruct (restored_receiver _ _ _ _ _ _ _ _ _ Before Here Back Low) as [Get Fresh].
  rewrite <- Time in Fresh.
  destruct (NativeKernelDefine.assign_some false _ _ _ (enc_context ds rev) Get ltac:(discriminate))
    as (c & Open).
  exists result,fs,E,picks,own,h. cbv zeta. rewrite <- Store.
  split; [exact Last|]. split; [exact Events|]. split; [exact Prefix|].
  split; [exact Names|]. split; [exact Time|].
  exists ds,rev,name,(update (root p) c (memory t)). split; [exact Here|]. split; [exact Back|].
  split; [exact Get|]. split; [exact Open|].
  pose proof (NativeCxxHeapLogic.below_assign _ _ _ _ _ Fresh Open) as Safe.
  apply use_members; [exact Names|exact Safe|].
  apply Published.use_context; [exact Names|reflexivity|exact Safe|].
  exact (written_place _ _ _ _ _ Get ltac:(discriminate) Open).
Qed.

Definition visible_session prior i a p f arg s es o t :=
  let out := resume kernel_beyond (memory a) p f o in
  let saved := Pub.saved_inputs a [RLoc p;arg] out prior in
  returned_members prior s es o a p t /\
  (forall v, ends_on o v ->
    next (bring_in v (Pub.saved_inputs (store_at i) (arguments i) o prior)) =
      next (bring_in t saved)) /\
  forall past extra, Pub.previous_calls prior past ->
    Pub.previous_calls (watermark (next (bring_in t saved)) :: extra) (incoming t saved ++ past).

Local Lemma visible : forall prior i a p f arg s es u o t,
  let H := integrated prior in let out := resume kernel_beyond (memory a) p f o in
  start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
  Pub.receiver_input i a p f arg -> ends_on out t ->
  NativeUnrRevisionHistory.kept_frame a t -> visible_session prior i a p f arg s es o t.
Proof.
  intros prior i a p f arg s es u o t H out Start Args Run Exit View End Frame.
  split; [exact (after_restore prior i a p f arg s es u o t Start Args Run Exit View End)|].
  split.
  - intros v Last.
    pose proof (proj1 (Pub.exit_history prior i s es u o v Start Args Run Exit Last)) as Inner.
    pose proof (receiver_clock _ _ _ _ _ View) as Clock.
    destruct View as (_ & _ & Params & _).
    unfold Pub.saved_inputs. rewrite (Pub.exit_clock _ _ _ Inner), (Pub.exit_clock _ _ _ Frame).
    rewrite Clock, Params.
    assert (Passed : flat_map NativeKernelArgumentImage.temporaries
        [RLoc (local_place p);local_argument (memory a) p f arg] =
        flat_map NativeKernelArgumentImage.temporaries [RLoc p;arg]) by (destruct arg; reflexivity).
    rewrite Passed.
    unfold out, resume, finish_at in End. destruct o; try contradiction Last;
      cbn [ends_on] in Last; subst v; cbn zeta in End;
      destruct (expose_field _ _ _ _) as [N|] eqn:Back; try contradiction End;
      cbn [ends_on] in End; subst t; unfold resume, finish_at; cbn zeta; rewrite Back; reflexivity.
  - intros past extra Prev.
    exact (Pub.CallsAt prior past i s es u o a p f arg t extra Prev Start Args Run Exit View End).
Qed.

Definition whole_place_result prior x g f :=
  exists N, assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
  forall sigma, exists pi, let H := integrated prior in
    let i := Define (in_cell x g f N) in
    let s := Calling B.point i sigma pi in
    let y := imported (caller x pi) prior in
    start H source_octets define_point s /\ completes H (answered i pi) s /\
    NativeUnrIntegratedPublication.mixed_session prior (answered i pi) s /\
    NativeUnrIntegratedLimits.capacity prior define_point i sigma pi /\
    (forall es u, NativeUnrTarget.path H s es u ->
      NativeUnrIntegratedExecution.finished prior define_point i sigma pi es u) /\
    forall es z o, NativeUnrTarget.path H s es z -> observe_exit H z = Some o ->
      (forall t, ends_on (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t ->
        returned_context t (reached_by x g) /\
        NativeCxxTokens.later (store_before y) t /\
        visible_session prior (answered i pi) (store_before x) (reached_by x g) f (definition_argument x) s es o t /\
        NativeUnrIntegratedPublication.after_call (store_before x)
          [RLoc (reached_by x g);definition_argument x]
          (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t prior) /\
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
        after_copies t (reached_by x g) /\
        (NativeKernelCallPoints.aged (next (store_before x)) (store_objects (store_before x)) ->
          NativeUnrRepeatedPublication.publication_history y g t) /\
        NativeUnrIntegratedPublication.check_after y g t /\
        exists d token, denoted x d /\
          fetch (memory t) (reached_by x g) =
            Some (under (renewed kernel_beyond f) (enc_context (context_definitions x ++ [d]) (Some token))) /\
          earlier_than (store_before x) prior token /\
          forall past, Pub.previous_calls prior past ->
            earlier_than (store_before x) (prior ++ past) token.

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
  destruct (ready_session prior _ sigma Owed Fit Made) as (pi & Begin & Done & Session).
  exists pi. cbv zeta.
  split; [exact Begin|]. split; [exact Done|]. split; [exact Session|].
  split; [exact (NativeUnrIntegratedLimits.stack prior _ _ _ _ Begin)|].
  split; [intros es u Path; exact (proj2 (NativeUnrIntegratedExecution.execute prior) _ _ _ _ _ _ Begin Path)|].
  intros es z o Path Exit.
  destruct (project_exit prior _ _ (Define (in_cell (caller x pi) g f N)) _ _ _ Begin eq_refl Path Exit)
    as (a & gs & b & S & Read & Run & End).
  destruct (fresh_in_cell prior (caller x pi) g f N a gs b o Hx Put S Read Run End)
    as [[Well [Same History]] _].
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
  assert (Kept : forall t, ends_on
    (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t ->
    returned_context t (reached_by x g)).
  { intros t At. exact (resumed_context prior (Define (in_cell (caller x pi) g f N)) _ _ _ _
      _ (reached_by x g) f t Begin eq_refl Path Exit (fun _ => eq_refl) At). }
  split.
  { intros t At. split; [exact (Kept _ At)|]. split; [exact (proj1 (Frame t At))|].
    pose proof (Pub.imported_frame (store_before x) prior t (proj1 (Frame t At))) as Preserved.
    split.
    { refine (visible prior (Define (in_cell (caller x pi) g f N)) _ _ _ _ _ _ _ _ _ Begin eq_refl
        Path Exit _ At Preserved).
      split; [reflexivity|]. split; [exact Name|]. split; [reflexivity|]. split; [reflexivity|].
      exists (context_definitions x), (context_revision x).
      exact (conj eq_refl (conj (proj1 (proj2 Hx)) Put)). }
    apply Pub.carry_call; [exact Preserved|].
    intros initial Past.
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
      split; [exact Publish|]. split; [exact (copies_ready y g t (Kept t At) Publish)|]. split.
      * intro Age. apply (NativeUnrIntegratedPublication.reached_publications _ _ _ Publish).
        rewrite (NativeKernelTokens.frame_objects (store_before y) t (proj2 (proj2 Later))).
        apply (NativeKernelCallPoints.aged_later _ (next (store_before x)) _ Age).
        exact (Nat.le_trans _ _ _ (proj1 (includes_tokens (store_before x) prior)) (proj1 (proj2 Later))).
      * split.
        { apply Pub.following. intro Live. apply (Pub.reached_publications _ _ _ Publish).
          exact (Pub.stack_age _ _ Live). }
        destruct Well as (_ & _ & _ & [(d & token & _ & D & _ & _ & F & Lo)|(e & Bad & _)]); [|discriminate].
        exists d,token. split; [exact D|]. split; [exact F|]. split; [exact (reserved _ _ _ Lo)|].
        intros past Prev. apply reserved. rewrite (Pub.same_import _ _ Prev). exact Lo.
Qed.

Definition gap_place_result prior E low dep s p f ds r arg d :=
  exists N, assign false (memory s) p (enc_context ds r) = Some N /\
    forall sigma, exists pi, let H := integrated prior in
      let i := DefineGap (gap_cell E low dep s p f ds r arg d N) in
      let b := Calling B.point i sigma pi in
      start H source_octets define_point b /\ completes H (answered i pi) b /\
      NativeUnrIntegratedPublication.mixed_session prior (answered i pi) b /\
      NativeUnrIntegratedLimits.capacity prior define_point i sigma pi /\
      (forall es u, NativeUnrTarget.path H b es u ->
        NativeUnrIntegratedExecution.finished prior define_point i sigma pi es u) /\
      forall es z o, NativeUnrTarget.path H b es z -> observe_exit H z = Some o ->
        (forall t, ends_on (resume kernel_beyond (memory s) p f o) t ->
          returned_context t p /\ (exists v, ends_on o v /\ next t = next v) /\
          visible_session prior (answered i pi) s p f arg b es o t /\
          NativeUnrIntegratedPublication.after_call s [RLoc p;arg]
            (resume kernel_beyond (memory s) p f o) t prior) /\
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
  destruct (ready_session prior _ sigma Owed Fit Made) as (pi & Begin & Done & Session).
  exists pi. cbv zeta.
  set (j := DefineGap (gap_cell (NativeUnrPlatforms.replying E pi) low dep s p f ds r arg d N)).
  split; [exact Begin|]. split; [exact Done|]. split; [exact Session|].
  split; [exact (NativeUnrIntegratedLimits.stack prior _ _ _ _ Begin)|].
  split; [intros es u Path; exact (proj2 (NativeUnrIntegratedExecution.execute prior) _ _ _ _ _ _ Begin Path)|].
  intros es z o Path Exit.
  destruct (project_exit prior _ _ j _ _ _ Begin eq_refl Path Exit)
    as (a & gs & b & S & Read & Run & End).
  pose proof (NativeUnrIntegratedPublication.entered_call prior j _ _ _ _ S Read Run End) as Obs.
  destruct (observed_gap _ _ _ _ _ _ _ _ _ _ _ _ _ F Name Arg Ap A Obs) as [Refused [Same Hist]].
  split.
  { intros t At. split; [exact (resumed_context prior j _ _ _ _ _ p f t Begin eq_refl Path Exit
        (fun _ => eq_refl) At)|]. split.
    { destruct (resumed_store _ _ _ _ _ At) as (v & h & Last & Clock & _). exists v. now split. }
    assert (Frame : NativeUnrRevisionHistory.kept_frame s t).
    { apply (NativeUnrRevisionHistory.passed_frame _ _ arg);
        destruct (resume kernel_beyond (memory s) p f o); try contradiction At;
        cbn [ends_on] in At; subst t;
        first [exact (proj1 Refused)|exact (proj1 (proj2 (proj2 Refused)))]. }
    split.
    { refine (visible prior j _ _ _ _ _ _ _ _ _ Begin eq_refl Path Exit _ At Frame).
      split; [reflexivity|]. split; [exact Name|]. split; [reflexivity|]. split; [reflexivity|].
      exists ds,r. exact (conj eq_refl (conj F A)). }
    apply Pub.carry_call; [exact Frame|].
    destruct Hist as (u & Last & Keep).
    assert (u = t) by (destruct (resume kernel_beyond (memory s) p f o); try contradiction;
      exact (eq_trans (eq_sym Last) At)). now subst u. }
  split; [exact Refused|]. split; [|exact Hist].
  exact (concrete_result _ _ _ _ _ _ gs (resume kernel_beyond (memory s) p f o) Done Path Exit Same).
Qed.
