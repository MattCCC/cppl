(* Failure of bounded mathematical replay is sufficient to rule
   out publication. The empty system has a solution for every
   certificate, independently of any interpretation of C++ types. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelUniversalPublication
  NativeKernelLivePublication NativeKernelCallerLifetime NativeKernelCallerHistory
  NativeKernelArgumentOwners NativeKernelMemoryEntry NativeKernelPublicHistory
  NativeKernelObservedInputs NativeKernelImagePublication NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelPublicSlices NativeKernelStackExecution NativeKernelStackSeries
  NativeKernelPlatforms NativeKernelPublicStackCases NativeKernelSeriesJudgment.
Import ListNotations.
Local Open Scope nat_scope.

Theorem replay_required : forall c im s plans events last actual t r p C P k,
  series c im s plans events last -> In (actual,Returned t r) events ->
  verdict_of r = Publishes p -> context_of (definitions c) C ->
  goal c = native_of_prop P -> evidence c = native_of_evid k ->
  exists l, forall l', l <= l' ->
    kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true.
Proof.
  intros * Run Member Yes Context Goal ProofTerm.
  destruct (series_publication _ _ _ _ _ _ _ _ _ _ Run Member Yes)
    as (_ & _ & _ & Q & e & G & K & Replay).
  change (goal c = native_of_prop Q) in G.
  change (evidence c = native_of_evid e) in K.
  rewrite Goal in G. apply (f_equal prop_of_native) in G.
  rewrite !prop_of_encoded in G. injection G as ->.
  rewrite ProofTerm in K. apply (f_equal evid_of_native) in K.
  rewrite !evid_of_encoded in K. injection K as ->.
  exact (proj1 (Replay _ Context)).
Qed.

Theorem replay_failure : forall c im s plans events last actual t r C P k,
  series c im s plans events last -> In (actual,Returned t r) events ->
  context_of (definitions c) C ->
  goal c = native_of_prop P -> evidence c = native_of_evid k ->
  (forall l, exists l', l <= l' /\
    kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = false) ->
  verdict_of r = Refuses.
Proof.
  intros * Run Member Context Goal ProofTerm Fails.
  pose proof (series_storage _ _ _ _ _ _ Run) as (_ & _ & _ & _ & Safe).
  apply Forall_forall with (x := (actual, Returned t r)) in Safe; [|exact Member].
  destruct Safe as (_ & Exit & _).
  destruct (returned_verdict _ _ _ Exit) as [No|Yes]; [exact No|].
  destruct (replay_required _ _ _ _ _ _ _ _ _ _ _ _ _ Run Member Yes Context Goal ProofTerm)
    as [l Good]. destruct (Fails l) as (j & Bound & Bad).
  specialize (Good _ Bound). congruence.
Qed.

Lemma no_empty_refutation : forall k C normal fuel,
  kernel_check_at_normal C normal fuel check_certificate PFalse (@ELin certificate [] k) = false.
Proof.
  intros. change (check_certificate (Build_system 0 [] []) k = false).
  destruct (check_certificate (Build_system 0 [] []) k) eqn:Test; [|reflexivity].
  exfalso. eapply (check_certificate_sound _ _ Test (fun _ => 0%Z)).
  - constructor.
  - intros a b H. contradiction.
Qed.

Theorem linear_false_refused : forall c im s plans events last actual t r C k,
  series c im s plans events last -> In (actual,Returned t r) events ->
  context_of (definitions c) C -> goal c = NFalse -> evidence c = NELin [] k ->
  verdict_of r = Refuses.
Proof.
  intros * Run Member Context Goal ProofTerm.
  apply (replay_failure _ _ _ _ _ _ _ _ _ C PFalse (@ELin certificate [] k)
    Run Member Context Goal ProofTerm).
  intros l. exists l. split; [apply Nat.le_refl|apply no_empty_refutation].
Qed.

Definition paired_request := entry_call gnu_example true empty_context 4 1.

Theorem paired_series : forall plans,
  exists events last,
    series_end paired_request plans entry_state events last /\
    length events = length plans /\ memory last = memory entry_state /\
    forall actual t r, In (actual,Returned t r) events -> verdict_of r = Refuses.
Proof.
  intros plans.
  destruct (run_checked_series paired_request entry_image entry_state plans (paired_arguments _))
    as [(events & last & End) Runs].
  pose proof (Runs _ _ End) as Run. exists events,last. split; [exact End|].
  split.
  - destruct End as [d At]. exact (series_length _ _ _ _ _ _ (At d (Nat.le_refl d))).
  - destruct (series_storage _ _ _ _ _ _ Run) as (_ & _ & Same & _). split; [exact Same|].
    intros actual t r Member.
    exact (linear_false_refused _ _ _ _ _ _ _ _ _ empty_context (FarkasSum []) Run Member
      (conj (fun _ => eq_refl) (fun _ => eq_refl)) eq_refl eq_refl).
Qed.
