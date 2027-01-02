(* Member operations on the last heap, including exceptional exits.
   Previously saved values can be carried through the very same call
   when its initial clock already accounts for them. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelEncoding NativeKernelReachedTokens NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrHost
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableLogic NativeCxxTokens.
From CppL Require NativeUnrFreshHost NativeUnrImportedHistory NativeUnrPublicationHistory
  NativeUnrIntegratedPublication NativeUnrIntegratedContinuation NativeUnrCallerHistory
  NativeUnrRevisionHistory NativeUnrMemberHistory NativeUnrLocation
  NativeUnrPublishedHeap NativeUnrIntegratedPlace NativeUnrAcceptanceAssignment NativeUnrInputBoxes.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module L := NativeUnrPublishedHeap.
Module F := NativeUnrFreshHost.
Module I := NativeUnrImportedHistory.
Module R := NativeUnrRevisionHistory.
Module Session := NativeUnrIntegratedPublication.
Module Hist := NativeUnrCallerHistory.
Local Abbreviation success := NativeUnrPublicationHistory.success.
Local Abbreviation retained := NativeUnrIntegratedContinuation.retained.

Definition counted i prior :=
  match i with
  | Define x => I.bring_in (store_before x) prior = store_before x
  | _ => True end.

Definition saved i t r h prior :=
  let o := L.observed t r in
  L.transfers prior i t r h /\
  Session.after_call (store_at i) (arguments i) o t prior /\
  (forall x, i = Define x -> r = Normal success -> Session.stored_publications x None t).

Local Lemma defining : forall prior x gs t r h,
  Hist.observed (Define x) gs (L.observed t r) ->
  extendable x -> numbered h -> t = client h -> below (next t) (memory t) ->
  counted (Define x) prior ->
  R.kept_frame (store_before x) t /\
  (r = Normal success ->
   (extends_well (I.imported x prior) (Some (Returned t success)) /\
    L.installed_on (next (I.bring_in (store_before x) prior)) prior x t h /\
    forall n past extra, prior = F.watermark n :: extra -> F.history n past ->
      F.history (next t) (F.exit_context x t ++ I.incoming (store_before x) extra ++ past) /\
      L.installed_on n (extra ++ past) x t h) /\
   Session.stored_publications x None t).
Proof.
  intros prior x gs t r h (s & u & Begin & Arg & Trace & End) Input Names State Low Same.
  change (I.bring_in (store_before x) prior = store_before x) in Same.
  assert (Fixed : F.ready prior s = s).
  { destruct s as [d f i sigma|]; [injection Arg as ->|discriminate].
    cbn [F.ready F.prepare]. unfold I.imported. rewrite Same. destruct x. reflexivity. }
  pose proof (proj2 (F.body_paths prior _ Fixed _ _) Trace) as Path.
  assert (Ends : ends_on (L.observed t r) t) by (destruct r; reflexivity).
  destruct (F.live_exit prior x s gs u _ t Begin Arg Path End Ends) as [Later Well].
  split; [exact (Session.imported_frame _ _ _ Later)|]. intros ->. split.
  - split; [exact Well|]. split.
    + destruct (F.issued_fresh prior x s gs u t Begin Arg Path End) as (_ & _ & Grant).
      exact (L.install _ _ _ _ _ Names State Low Grant).
    + intros n past extra -> History. split.
      * exact (F.After n past extra x s gs u _ t History Begin Arg Path End Ends).
      * exact (L.install _ _ _ _ _ Names State Low
          (F.session_fresh _ _ _ _ _ _ _ _ History Begin Arg Path End)).
  - assert (All : NativeUnrMemberHistory.stored_values
      (value_under (next (store_before x))) (store_before x)).
    { rewrite <- Same. apply Session.reserved_values. rewrite Same. exact (proj1 Input). }
    rewrite Same in Later.
    assert (Original : I.imported x prior = x).
    { unfold I.imported. rewrite Same. destruct x. reflexivity. }
    rewrite Original in Well.
    refine (Session.stored_install x None t (proj1 (proj2 (proj2 Input))) All Later
      (NativeUnrLocation.direct_write _ _ _ Well _)).
    intros M j v k Pass Look.
    pose proof (Session.parameter_bound x (NativeUnrMemberHistory.stored_under _ _ All) M Pass) as Bound.
    exact (heap_update _ (context_cell x) (Cell k v) M Bound (Bound _ _ Look)).
Qed.

Definition usable i t r h :=
  let loc := NativeUnrInputBoxes.located t (L.receiver i) in
  (forall w, retained i t = Some w ->
    NativeUnrIntegratedPlace.members_at (with_client (fst loc) h) (snd loc) w) /\
  NativeUnrAcceptanceAssignment.on_exit i t r h /\
  forall prior,
    (symbol i = entry_point ->
      Session.reserved_programs t (Session.saved_inputs (store_at i) (arguments i) (L.observed t r) prior)) /\
    (reached (store_at i) -> values_under (next (store_at i)) prior -> counted i prior) /\
    (counted i prior -> saved i t r h prior).

Lemma resume : forall i es gs t r h, represented i -> post i es (L.observed t r) ->
  Hist.observed i gs (L.observed t r) ->
  numbered h -> t = client h -> below (next t) (memory t) -> L.retained_on i t h ->
  (forall c im result v, i = Check c im -> r = Normal result -> verdict_of result = Publishes v ->
    L.published_on c t result v h) ->
  usable i t r h.
Proof.
  intros i es gs t r h Rep Post Run Names State Low Retained Published.
  assert (End : ends_on (L.observed t r) t) by (destruct r; reflexivity).
  assert (Calls : forall prior, counted i prior -> saved i t r h prior).
  { intros prior Ready.
    assert (Add : forall initial, Hist.follows initial (store_at i) -> Hist.follows initial t).
    { intros initial Past. exact (Hist.Calls _ _ _ _ _ Past Run End). }
    assert (Advance : R.kept_frame (store_at i) t ->
      Session.after_call (store_at i) (arguments i) (L.observed t r) t prior).
    { intro Frame. exact (Session.carry_call _ _ _ _ _ Frame Add). }
    pose proof (R.nondefining_frame _ _ _ _ Post End) as Simple.
    destruct i as [c im|x|c im|x].
    1,3,4: split; [split; [exact Published|intros y Bad; discriminate]|];
      split; [exact (Advance Simple)|intros y Bad; discriminate].
    destruct (defining prior x gs t r h Run Rep Names State Low Ready) as [Frame Success].
    split.
    - split; [exact Published|]. intros y Eq Yes. injection Eq as <-. exact (proj1 (Success Yes)).
    - split; [exact (Advance Frame)|]. intros y Eq Yes. injection Eq as <-. exact (proj2 (Success Yes)). }
  split.
  - intros w Found. destruct Retained as (ds & rev & Saved & Ops).
    rewrite Saved in Found. injection Found as <-.
    destruct (L.receiver_value _ _ _ _ Post) as (other & token & _ & Read).
    pose proof (proj1 (NativeUnrInputBoxes.live_location t _ _ Low Read)) as Fresh.
    apply NativeUnrIntegratedPlace.use_members; [exact Names|exact Fresh|exact Ops].
  - split.
    + destruct i as [c im|x|c im|x]; try (intros a b z v Bad; discriminate).
      exact (NativeUnrAcceptanceAssignment.assign_published [] _ _ _ _ _ Rep Post (proj1 (Calls [] I))).
    + intro prior. split; [intro Check; exact (Session.resume_program _ _ _ _ Post End Check prior)|].
      split; [|exact (Calls prior)]. intros Reached Values.
      destruct i; try exact I. exact (I.clock_unchanged _ _ Reached Values).
Qed.
