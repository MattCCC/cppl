(* The caller resumes on the last client store of the same routed
   execution. Replay the result against the allocator that served it. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelReachedTokens NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering
  NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrScope NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableLogic NativeUnrTableRouting.
From CppL Require NativeUnrFramePolicy NativeUnrFrameReturn NativeUnrFrameAddresses NativeUnrFrameImages NativeUnrFrameExit
  NativeUnrTableSorted NativeUnrPublishedHeap NativeUnrInputBoxes NativeUnrIntegratedExecution
  NativeUnrReturnMoves NativeUnrPublicationReturn NativeUnrOwnedPublication NativeUnrHistory
  NativeUnrIntegratedContinuation NativeUnrCallerHistory NativeUnrRevisionHistory
  NativeUnrImportedHistory NativeUnrIntegratedPublication.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module X := NativeUnrIntegratedExecution.
Module L := NativeUnrPublishedHeap.
Module Hist := NativeUnrCallerHistory.
Module Revision := NativeUnrRevisionHistory.
Module Session := NativeUnrIntegratedPublication.
Module Resume := NativeUnrIntegratedContinuation.
Module Inputs := NativeUnrInputBoxes.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation path s es y := (NativeUnrTarget.path G s es (Within Q.point y)).
Local Abbreviation ended z o := (observe_exit G (Within Q.point z) = Some o).
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation created := (made_here Q.point Q.stepP Q.exitP Q.initial Q.observes
  Q.clock Q.policy Q.below Q.reflects fit).

Local Lemma projected : forall sym i init pi es z o, let s := launch i init pi in
  start G source_octets sym s -> path s es z -> ended z o ->
  let j := NativeUnrEveryPlatform.answered i pi in
  represented j /\ post j es o /\ exists gs, Hist.observed j gs o.
Proof.
  intros sym i init pi es [r v] o s Start Run End.
  destruct (T.entry_at_exit _ _ _ _ _ _ Start Run End) as
    [(j & Args & Sym & Represented & _ & All) (_ & _ & _ & boot & gs & last & Enter & Read & Trace & Exit)].
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Args. injection Args as <-.
  split; [exact Represented|]. split.
  - destruct (All _ _ Run) as [_ Result]. rewrite End in Result. exact (proj2 Result).
  - exists gs,boot,last. rewrite Sym. exact (conj Enter (conj Read (conj Trace Exit))).
Qed.

Definition histories j t r :=
  let s := store_at j in let o := L.observed t r in
  (exists gs, Hist.observed j gs o) /\
  Session.continues s t /\ (reached s -> Revision.history_after j t) /\
  forall prior,
    Session.next_definition s (arguments j) o t prior /\
    forall initial, Hist.follows initial s ->
      Hist.follows initial (NativeUnrImportedHistory.bring_in t (Session.saved_inputs s (arguments j) o prior)).

Local Lemma history : forall j t r gs, Hist.observed j gs (L.observed t r) -> histories j t r.
Proof.
  intros j t r gs Observed.
  assert (End : ends_on (L.observed t r) t) by (destruct r; reflexivity).
  assert (Add : forall initial, Hist.follows initial (store_at j) -> Hist.follows initial t).
  { intros initial Past. exact (Hist.Calls _ _ _ _ _ Past Observed End). }
  split; [now exists gs|]. split; [exact (Session.continue_call _ _ Add)|]. split.
  - destruct Observed as (s & u & Start & Args & Path & Exit).
    exact (Revision.source_history _ _ _ _ _ _ Start Args Path Exit End).
  - intro prior. split; [apply Session.carried|].
    intros initial Past. apply Session.reserve_inputs. exact (Add initial Past).
Qed.

Definition returned j t r h :=
  Inputs.inputs j h /\ L.retained_on j t h /\
  forall c im result v, j = Check c im -> r = Normal result -> verdict_of result = Publishes v ->
    NativeUnrOwnedPublication.owned c result v t /\ L.published_on c t result v h.

Local Lemma exposed : forall j es t r h, represented j -> post j es (L.observed t r) ->
  numbered h -> t = client h -> NativeCxxLogic.below (next t) (memory t) -> returned j t r h.
Proof.
  intros j es t r h Rep Post Names State Low. split.
  - apply Inputs.from_image; [exact Names|exact Rep|].
    destruct j,r; try exact I; rewrite <- State; exact (proj1 (proj2 (proj2 Post))).
  - split; [exact (L.retained_context _ _ _ _ _ Post Names Low)|].
    intros c im result v -> -> Verdict.
    destruct (proj2 (proj2 Post)) as (_ & _ & _ & _ & Published).
    pose proof (Published _ Verdict) as Pub.
    split; [exact (NativeUnrOwnedPublication.publication_owned _ _ _ Pub t)|].
    exact (L.publication_at _ _ _ _ _ _ _ Rep Post Verdict
      (NativeUnrPublicationReturn.return_then_recover _ _ _ _ (NativeUnrReturnMoves.publication_return _ _ _ Pub))
      Names State).
Qed.

Local Lemma reusable : forall sym i init pi es z t r,
  let j := NativeUnrEveryPlatform.answered i pi in
  start G source_octets sym (launch i init pi) ->
  path (launch i init pi) es z -> ended z (L.observed t r) ->
  post j es (L.observed t r) ->
  exists v, Resume.retained j t = Some v /\ created v.
Proof.
  intros sym i init pi es z t r j Start Run End Post.
  destruct (Resume.stored_context _ _ _ Post) as (u & ds & rev & Store & Get).
  assert (Eq : t = u) by (destruct r; now injection Store). subst u.
  remember (NativeKernelEncoding.enc_context ds rev) as v in Get.
  exists v. split; [exact Get|].
  destruct (NativeUnrFrameAddresses.prefix _ _ _ _ Start Run) as (a & sigma & policy & fs & First & -> & Walk & _).
  injection First as <- <- <-.
  destruct Start as (checker & b & rho & plan & _ & _ & Ow & Fit & Made & Match & Eq).
  injection Eq as <- <- <-. unfold j in Get. destruct i as [c im|x|c im|x].
  - injection Get as <-. exact Made.
  - exact (Extended Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy Q.below Q.reflects
      fit x init pi fs z (L.observed t r) t v Made Ow Fit Match Walk End Store Get).
  - injection Get as <-. exact Made.
  - exact (Declined Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy Q.below Q.reflects
      fit x init pi fs z (L.observed t r) t v Made Ow Fit Match Walk End Store Get).
Qed.

Definition ready_after sym i init pi es z t r :=
  let rho := NativeUnrFramePolicy.answers i pi in let j := NativeUnrEveryPlatform.answered i rho in
  let s := launch i init rho in let o := L.observed t r in
  start G source_octets sym s /\ path s es z /\ ended z o /\
  post (NativeUnrEveryPlatform.answered i pi) es o /\ post j es o /\ histories j t r /\
  (exists v, Resume.retained j t = Some v /\ created v) /\
  exists fs x tau own h, es = fs ++ [L.last_action r] /\
    path s fs x /\ Q.stepP x = Some (L.last_action r,z) /\
    NativeUnrFrameAddresses.project x = L.leaving (actual i) tau own h r /\ numbered h /\
    t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
    (forall a cl, In (a,cl) (memory t) -> own a = false) /\ returned j t r h /\
    NativeUnrFrameReturn.usable j t r h /\
    match r with
    | Normal _ => True
    | Thrown ex => X.refused_at (actual i) (environment j) fs ex
    end.

Theorem exit : forall sym i init pi es z t r,
  start G source_octets sym (launch i init pi) ->
  path (launch i init pi) es z -> ended z (L.observed t r) ->
  ready_after sym i init pi es z t r.
Proof.
  intros * Start Run End.
  destruct (NativeUnrFramePolicy.allocator_label _ _ _ _ Start) as (Begin & _ & Refusal & _ & _ & _ & Paths).
  pose proof (proj1 (Paths es z) Run) as Trace.
  pose proof (proj1 (proj2 (projected _ _ _ _ _ _ _ Start Run End))) as Original.
  destruct (projected _ _ _ _ _ _ _ Begin Trace End) as (Rep & Post & gs & Source).
  split; [exact Begin|]. split; [exact Trace|]. split; [exact End|].
  split; [exact Original|]. split; [exact Post|]. split; [exact (history _ _ _ _ Source)|].
  split; [exact (reusable _ _ _ _ _ _ _ _ Begin Trace End Post)|].
  destruct (NativeUnrFrameExit.returned _ _ _ _ _ _ Begin Trace End)
    as (fs & x & E & tau & own & h & Cut & Prefix & Step & Last & Names & State & Low & Free).
  pose proof (NativeUnrFrameImages.hardware _ _ _ _ _ _ Begin Prefix) as Eq.
  rewrite Last in Eq. change (E = actual i) in Eq. subst E.
  exists fs,x,tau,own,h. split; [exact Cut|]. split; [exact Prefix|]. split; [exact Step|].
  split; [exact Last|]. split; [exact Names|]. split; [exact State|]. split; [exact Low|].
  pose proof (exposed _ _ _ _ _ Rep Post Names State Low) as Visible.
  split; [exact Free|]. split; [exact Visible|]. split.
  { destruct Visible as (_ & Receiver & Published).
    refine (NativeUnrFrameReturn.resume _ _ _ _ _ _ Rep Post Source Names State Low Receiver _).
    intros c im result v Check Success Verdict. exact (proj2 (Published c im result v Check Success Verdict)). }
  destruct r as [v|ex]; [exact I|]. apply (X.physical_failure _ _ _ _ Refusal).
  destruct (proj1 Post) as (op & part & ds & Request & Refused).
  exists op,part,ds. split; [|exact Refused].
  rewrite Cut in Request. apply in_app_or in Request as [First|[Bad|Bad]];
    [exact First|discriminate Bad|contradiction].
Qed.
