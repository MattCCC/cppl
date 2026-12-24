(* The separate callable guarantee in NativeObligations does not ask
   that a Context has a construction history, its store is stacked, or
   that a model exists. Preserve that quantification at the exit cut. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel
  EvidenceReplay NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelArgumentOwners NativeKernelSoundness
  NativeKernelCheckRefinement NativeSourceOctets NativeKernelOpenCaller NativeUnrTarget NativeUnrProgress
  NativeUnrOutcomes NativeUnrCheck NativeUnrGap NativeUnrCompose NativeUnrHistory.
Import ListNotations.
Local Open Scope nat_scope.

Definition checked_publication c r v :=
  exists P k payload,
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true payload) /\
    accepted P (revision c) payload /\ v = enc_of_prop P /\
    goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z /\
    forall C, context_of (definitions c) C ->
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, v <> enc_of_prop PFalse /\
        Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Definition callable_post c es o :=
  ends_exactly c (Some o) /\
  match o with
  | Returned t r => caller_intact c t /\
      forall v, verdict_of r = Publishes v -> checked_publication c r v
  | Raised t x => caller_intact c t /\ caused (machine c) es x
  | _ => False
  end.

Definition every_callable H :=
  forall c im s, start H source_octets entry_point s ->
    observe_arguments H s = Some (Check c im) -> callable c ->
    Acc (successor H) s /\
    forall es u, NativeUnrTarget.path H s es u ->
      Forall defined es /\
      match observe_exit H u with
      | None => exists t, successor H t u
      | Some o => (forall t, ~ successor H t u) /\ callable_post c es o
      end.

(* The same for a call that was given a goal or an evidence with a gap: it
   ends, and it is refused or gets no storage. *)
Definition every_gap H :=
  forall c im s, start H source_octets entry_point s ->
    observe_arguments H s = Some (CheckGap c im) -> open_callable c ->
    Acc (successor H) s /\
    forall es u, NativeUnrTarget.path H s es u ->
      Forall defined es /\
      match observe_exit H u with
      | None => exists t, successor H t u
      | Some o => (forall t, ~ successor H t u) /\ refuses_gap c (Some o) /\
          match o with Raised _ x => caused (open_machine c) es x | _ => True end
      end.

Lemma caller_restored : forall c t, callable c -> restored c t ->
  left_as_it_was c t /\ caller_intact c t.
Proof.
  intros c t Call [Mem Time]. split;[|exact (retained_all _ _ Call Mem)].
  destruct Call as (_ & _ & A & B & C & D & _).
  split;[exact Mem|]. split;[exact Time|].
  symmetry in Mem. repeat split; eapply argument_kept; eassumption.
Qed.

Theorem any_context : forall c es o,
  callable c -> check_facts c es o -> callable_post c es o.
Proof.
  intros c es o Call Facts. destruct (proj1 (split_call c) Call) as [Raw Tables].
  destruct o as [t r|t x| |]; try contradiction; destruct Facts as [Store Result];
    destruct (caller_restored _ _ Call Store) as [Left Intact].
  - destruct Result as [(v & P & k & -> & Cap & Goal & Decode & Valid & Proof & Bound)|[v ->]].
    2: { split;[split;[right; now exists v|exact Left]|split;[exact Intact|discriminate]]. }
    assert (Evidence : evidence c = KernelEntry.native_of_evid k).
    { rewrite <- evidence_entry. symmetry. now apply encoded_evid. }
    pose proof (checked_in_context _ _ _ _ Valid Proof) as All.
    split.
    + split;[left|exact Left]. exists P. split;[unfold accepted in Cap;now subst|].
      split;[exact Goal|]. destruct (All _ Tables) as [l Later].
      exists k,(S (max_term_depth (limits c))),l. exact (conj Evidence (Later _ (le_n _))).
    + split;[exact Intact|]. intros w Pub.
      rewrite (verdict_accepted _ _ _ _ _ Cap) in Pub. injection Pub as <-.
      exists P,k,v. split;[reflexivity|]. split;[exact Cap|]. split;[reflexivity|].
      split;[exact Goal|]. split;[exact Evidence|]. split;[exact Bound|].
      intros C Sig. split;[exact (All _ Sig)|]. intros M.
      destruct (All _ Sig) as [l Later].
      assert (Holds : Semantics.holds (m_carrier _ M) (m_interp _ M) [] P).
      { eapply kernel_check_at_normal_sound;[exact check_certificate_sound|exact (Later l (le_n l))]. }
      split;[|exact Holds]. intro Eq.
      pose proof (native_false _ (enc_prop_false _ Eq)) as ->. exact Holds.
  - split;[|exact (conj Intact Result)].
    destruct Result as (op & part & ds & _ & Failed).
    split;[exact Left|]. split;[exact (serve_kind _ _ _ _ _ Failed)|].
    split;[now exists op,part,ds|exact (serve_failure _ _ _ _ _ Failed)].
Qed.

Theorem all_starts : forall H, native_transition_simulation H -> every_callable H.
Proof.
  intros H Steps c im s Start Args Call.
  destruct (Steps (Check c im) s Start Args (proj1 (proj1 (split_call c) Call)))
    as (inv & W & lt & rank & WF & Init & Each).
  split;[exact (descent H _ _ _ _ _ WF Each _ _ Init)|].
  intros es u Walk.
  destruct (preserve H _ _ _ _ _ Each _ _ _ Walk [] Init) as [Safe At].
  split;[exact Safe|]. specialize (Each _ _ At). destruct (observe_exit H u).
  - exact (conj (proj1 Each) (any_context _ _ _ Call (proj2 Each))).
  - exact (proj1 Each).
Qed.

(* That the objects of such a start have a gap is the word of the entry. *)
Theorem all_gaps : forall H, native_entry_contract H -> native_transition_simulation H -> every_gap H.
Proof.
  intros H Entries Steps c im s Start Args Call.
  destruct (proj2 (Entries _ (or_introl eq_refl)) _ Start) as (i & Shown & _ & Raw & _).
  rewrite Args in Shown. injection Shown as <-. destruct Raw as (_ & Gap & _).
  destruct (Steps (CheckGap c im) s Start Args (conj (proj1 (proj1 (split_open_call c) Call)) Gap))
    as (inv & W & lt & rank & WF & Init & Each).
  split;[exact (descent H _ _ _ _ _ WF Each _ _ Init)|].
  intros es u Walk.
  destruct (preserve H _ _ _ _ _ Each _ _ _ Walk [] Init) as [Safe At].
  split;[exact Safe|]. specialize (Each _ _ At). destruct (observe_exit H u).
  - exact (conj (proj1 Each) (gap_facts_refuse _ _ _ (proj2 Each))).
  - exact (proj1 Each).
Qed.

(* One host, both public entries, with the extra guarantee for
   arbitrary callable checks even without a history of definitions, whether
   the goal and the evidence are whole or have a gap. *)
Definition m7 H := universal_native_refinement H /\ every_callable H /\ every_gap H.

Theorem m7_from_local_rules : forall H,
  native_entry_contract H -> native_transition_simulation H -> m7 H.
Proof.
  intros H Entries Steps.
  exact (conj (refinement_from_history H Entries Steps) (conj (all_starts H Steps) (all_gaps H Entries Steps))).
Qed.
