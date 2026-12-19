(* A completed admission schedule has the same guarantees as the other
   checked runs. Failure to decode either input prevents publication.
   The logical context matters only when interpreting a successful check. *)
From Stdlib Require Import List Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelUniversalPublication
  NativeKernelLivePublication NativeKernelCallerLifetime NativeKernelCallerHistory
  NativeKernelArgumentOwners NativeKernelMemoryEntry NativeKernelPublicHistory
  NativeKernelObservedInputs NativeKernelImagePublication.
Import ListNotations.
Local Open Scope nat_scope.

Theorem system_observation : forall n owners im c,
  history (State [] n) (before c) -> observed_inputs c owners im ->
  forall linear pick tables traversal choices queries inner validate bind types,
  let op := system_check (Some linear) pick tables traversal choices queries inner validate bind types c in
  exists o, ends op (before c) o /\
    (forall z, ends op (before c) z -> z = o) /\
    event_safe (c,o) /\ advances_store (before c) (exit_state (before c) o) /\
    inputs_at c owners (memory (exit_state (before c) o)).
Proof.
  intros n owners im c Hist View linear pick tables traversal choices queries inner validate bind types op.
  destruct (system_supplied c (observed_supply _ _ _ _ Hist View)
    (Some linear) pick tables traversal choices queries inner validate bind types) as [o [Run Safe]].
  pose proof (SystemEnd c o _ _ _ _ _ _ _ _ _ _ Run) as Done.
  assert (Back : backed c owners) by (apply inputs_exact; now exists im).
  destruct (check_event c o owners (proj1 (caller_clock _ _ Hist)) Back Done) as [Event Progress].
  exists o. split; [exact Run|]. split.
  - intros z [d Z]. destruct Run as [j R]. specialize (Z (d+j) ltac:(lia)).
    unfold op in Z. rewrite R in Z by lia. now injection Z.
  - split; [exact Event|]. split; [exact Progress|].
    destruct Event as (_ & _ & _ & _ & [Same _] & _). rewrite Same. exact (proj2 View).
Qed.

(* This statement covers a scheduled return even if the captured execution
   fails to obtain storage or returns a rejection. *)
Theorem system_publication : forall n owners im c linear pick tables traversal choices queries inner
    validate bind types t r p,
  history (State [] n) (before c) -> observed_inputs c owners im ->
  ends (system_check (Some linear) pick tables traversal choices queries inner validate bind types c)
    (before c) (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\
    forall u v q, checked_run c (Returned u v) -> verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros n owners im c linear pick tables traversal choices queries inner validate bind types t r p H V R P.
  pose proof (observed_supply _ _ _ _ H V) as S.
  pose proof (SystemEnd c _ _ _ _ _ _ _ _ _ _ _ R) as Done.
  split; [exact (run_publication _ _ _ _ S Done P)|].
  intros u v q Other Q. destruct (publications_identical _ _ _ _ _ _ _ S Done P Other Q)
    as [Same [Goal _]]. auto.
Qed.

Lemma returned_verdict : forall c t r, public_exit c (Returned t r) ->
  verdict_of r = Refuses \/ verdict_of r = Publishes (enc_prop (goal c)).
Proof.
  intros c t r [_ [_ [No|(P & k & v & _ & _ & _ & _ & Published & _)]]]; auto.
Qed.

Theorem malformed_refused : forall c t r,
  supplied c -> checked_run c (Returned t r) ->
  prop_of_native (goal c) = None \/ evid_of_native (evidence c) = None ->
  verdict_of r = Refuses.
Proof.
  intros c t r S Run Bad. destruct (returned_verdict _ _ _ (proj1 (run_safe _ _ S Run))) as [No|Yes]; [exact No|].
  destruct (run_publication _ _ _ _ S Run Yes) as (_ & _ & _ & P & k & G & K & _).
  rewrite G, K, <- evidence_entry, prop_of_encoded, evid_of_encoded in Bad.
  destruct Bad; discriminate.
Qed.

Theorem countermodel_refused : forall c t r C (M : model C) P,
  supplied c -> checked_run c (Returned t r) -> context_of (definitions c) C ->
  goal c = native_of_prop P ->
  ~ Semantics.holds (m_carrier _ M) (m_interp _ M) [] P ->
  verdict_of r = Refuses.
Proof.
  intros c t r C M P S Run Context G FalseInM.
  destruct (returned_verdict _ _ _ (proj1 (run_safe _ _ S Run))) as [No|Yes]; [exact No|].
  destruct (run_publication _ _ _ _ S Run Yes) as (_ & _ & _ & Q & k & Goal & _ & Replay).
  rewrite G in Goal. apply (f_equal prop_of_native) in Goal.
  rewrite !prop_of_encoded in Goal. injection Goal as ->.
  exfalso. exact (FalseInM (proj2 (Replay C Context) M)).
Qed.

Theorem trace_refuses_false : forall n events after c t r C (M : model C),
  observations (State [] n) events after -> In (c,Returned t r) events ->
  context_of (definitions c) C -> goal c = NFalse -> verdict_of r = Refuses.
Proof.
  intros n events after c t r C M Obs Member Context G.
  apply observation_exact in Obs.
  destruct (observed_call _ _ _ _ _ Obs Member) as (_ & Safe & _).
  destruct (returned_verdict _ _ _ Safe) as [No|Yes]; [exact No|].
  destruct (trace_publication _ _ _ _ _ _ _ _ Obs Member Yes Context)
    as (_ & _ & P & k & Goal & _ & _ & Truth).
  rewrite G in Goal. pose proof (native_false P (eq_sym Goal)) as ->. exact (False_rect _ (Truth M)).
Qed.
