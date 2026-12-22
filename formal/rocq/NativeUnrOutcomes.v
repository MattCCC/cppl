(* Eliminate the typed cuts. No premise about the validity of the
   proposition, the checker verdict, or any particular model. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel
  EvidenceReplay ContextAdmission ContextModels NativeExecution NativeCxxValue
  NativeCxxMachine NativeCxxPlatform NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelEvidence NativeKernelChecker NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelArgumentOwners NativeKernelCallerLifetime
  NativeKernelImageStorage NativeKernelPublicStack NativeKernelSoundness NativeUnrTarget.
Import ListNotations.
Local Open Scope nat_scope.

Lemma interpreted : forall ds L P k,
  admitted (rows_of ds) -> valid (signature_of ds) [] P = true -> checks ds L [] [] P k ->
  forall C, context_of ds C ->
    inhabited (model C) /\
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth L)) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * Rows Valid Test C Tables.
  pose proof (checked_in_context _ _ _ _ Valid Test C Tables) as Check.
  split; [exact (admitted_models _ _ Rows (proj1 Tables) (proj2 Tables))|].
  split; [exact Check|]. destruct Check as [l Later]. intro M.
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact (Later l (le_n l))].
Qed.

Definition replay c := replayable (definitions c) (revision c) (limits c) (goal c) (evidence c).

Theorem replay_result : forall c im r, represented (Check c im) -> replay c r ->
  ((exists P v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
      accepted P (revision c) v /\ model_accepts c P) \/
   (exists e, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false e))) /\
  forall v, verdict_of r = Publishes v -> publication c r v.
Proof.
  intros c im r [_ [Rows Tables]] [(v & P & k & -> & Cap & Goal & Decode & Valid & Proof & Bound)|[v ->]].
  2: { split;[right; now exists v|discriminate]. }
  assert (Evidence : evidence c = KernelEntry.native_of_evid k).
  { rewrite <- evidence_entry. symmetry. now apply encoded_evid. }
  pose proof (interpreted _ _ _ _ Rows Valid Proof) as All.
  destruct (All _ Tables) as [[M] [[l Later] Truth]].
  split.
  - left. exists P,v. split;[reflexivity|]. split;[exact Cap|].
    split;[exact Goal|]. exists k,(S (max_term_depth (limits c))),l.
    exact (conj Evidence (Later _ (le_n _))).
  - intros w Pub. rewrite (verdict_accepted _ _ _ _ _ Cap) in Pub. injection Pub as <-.
    exists P,k,v. split;[reflexivity|]. split;[exact Cap|]. split;[reflexivity|].
    split;[exact Goal|]. split;[exact Evidence|]. split;[exact Bound|]. split;[|exact All].
    intros Eq. pose proof (native_false _ (enc_prop_false _ Eq)) as ->. exact (Truth M).
Qed.

Definition restored c t := memory t = memory (before c) /\ next (before c) <= next t.

Lemma restore_caller : forall c im t, represented (Check c im) -> restored c t ->
  left_as_it_was c t /\ check_caller c im t = true /\ caller_intact c t /\
  advances_store (before c) t /\ (forall p, expired (before c) p -> expired t p).
Proof.
  intros c im t [Image [_ Tables]] [Mem Time].
  pose proof (caller_supplied _ _ Image) as Ready.
  pose proof (proj2 (split_call c) (conj Ready Tables)) as Call.
  pose proof (same_store _ _ (proj1 (proj1 (caller_exact _ _) Image)) Mem Time) as Progress.
  split.
  - destruct Ready as (_ & A & B & C & D & _).
    split; [exact Mem|]. split;[exact Time|].
    symmetry in Mem. repeat split; eapply argument_kept; eassumption.
  - split;[exact (check_after_clock _ _ _ _ Image Mem Time)|].
    split;[exact (retained_all _ _ Call Mem)|].
    split;[exact Progress|]. intros p. exact (expired_later _ _ _ Progress).
Qed.

Theorem returned_check : forall c im es t r, represented (Check c im) ->
  restored c t -> replay c r -> post (Check c im) es (Returned t r).
Proof.
  intros * Ready Store Run.
  destruct (restore_caller _ _ _ Ready Store) as [Left [Image [Keep [Advance Old]]]].
  destruct (replay_result _ _ _ Ready Run) as [Verdict Truth].
  split;[exact I|]. split.
  - split;[|exact Left]. destruct Verdict as [(P & v & Eq & Cap & Accepted)|No].
    + left. exists P. unfold accepted in Cap. subst v. now split.
    + now right.
  - exact (conj Image (conj Keep (conj Advance (conj Old Truth)))).
Qed.

(* This is stronger than an existential platform refusal. A failure at
   an unrelated site or in a different execution cannot pay this debt. *)
Theorem raised_check : forall c im es t x, represented (Check c im) ->
  restored c t -> caused (machine c) es x -> post (Check c im) es (Raised t x).
Proof.
  intros * Ready Store Cause.
  destruct (restore_caller _ _ _ Ready Store) as [Left [Image [Keep [Advance Old]]]].
  split;[exact Cause|]. destruct Cause as (op & part & ds & _ & Failed).
  split.
  - split;[exact Left|]. split;[exact (serve_kind _ _ _ _ _ Failed)|].
    split;[now exists op,part,ds|exact (serve_failure _ _ _ _ _ Failed)].
  - exact (conj Image (conj Keep (conj Advance (conj Old I)))).
Qed.

Theorem no_missing_request : forall c im t x,
  ~ post (Check c im) [] (Raised t x).
Proof. intros c im t x [(op & part & ds & [] & _) _]. Qed.
