(* M5/M6 execution adapter. The mathematical specification remains in
   EvidenceReplay and KernelFuel; the resource-sensitive operations are the
   existing M7 implementations. This module adds no proof rule or arithmetic
   algorithm. A modeled failure cannot be turned into a successful judgment. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Linear Certificate
  EvidenceReplay ReplayLimits NativeBudget NativePolynomialExecution
  NativeNormalizerExecution NativePrimitiveExecution NativeBooleanBuilder
  NativeSystemTransport NativeCertificateExecution NativeCertificateRunner
  NativeExecution NativeCheckerFrames NativeControlExecution NativeConfiguredCheck NativeDepthChecker NativeReplayStorage KernelFuel.
Import ListNotations.

Definition replay_execution_depth : nat := 512.
Definition replay_execution_degree : nat := 64.
Definition replay_execution_steps : Z := 1048576%Z.
Definition replay_execution_index : nat := Z.to_nat (2^32)%Z.
Definition replay_execution_certificate_limits : certificate_limits :=
  {| certificate_max_nodes := Z.to_nat 16384%Z; certificate_max_depth := replay_execution_depth;
     certificate_size_max := Z.to_nat 65536%Z |}.

Definition replay_execution_configuration : configured_limits :=
  {| configured_depth := replay_execution_depth;
     configured_degree := replay_execution_degree;
     configured_terms := native_default_polynomial_terms;
     configured_steps := replay_execution_steps;
     configured_linear_fuel := max_linear_depth;
     configured_index := replay_execution_index;
     configured_facts := replay_max_facts;
     configured_certificates := replay_execution_certificate_limits;
     configured_certificate_fuel := S replay_execution_depth;
     configured_proof_fuel := S replay_execution_depth |}.

Lemma replay_execution_steps_fit : (0 <= replay_execution_steps <= uint64_max)%Z.
Proof. vm_compute. split; reflexivity || discriminate. Qed.

(* The dependent fields are erased during extraction. Only a context whose
   admitted definitions satisfy the existing model contract can be built. *)
Definition replay_execution_context (ds : list replay_definition) : option context :=
  match Bool.bool_dec (forallb (replay_def_ok ds) ds) true with
  | left H => Some {| c_sig := replay_sig ds; c_body := replay_body ds;
                     c_sig_ok := replay_signature_ok ds H;
                     c_body_typed := replay_body_typed ds H |}
  | right _ => None
  end.

Theorem replay_execution_context_exact : forall ds C,
  replay_execution_context ds = Some C ->
  c_sig C = replay_sig ds /\ c_body C = replay_body ds /\
  forallb (replay_def_ok ds) ds = true.
Proof.
  intros ds C E. unfold replay_execution_context in E.
  destruct (Bool.bool_dec (forallb (replay_def_ok ds) ds) true) as [H|H]; [|discriminate].
  inversion E; subst. cbn [c_sig c_body]. auto.
Qed.

Definition replay_execution_prepare k c ds :=
  match replay_prepare k c ds with
  | Some admitted => replay_execution_context admitted
  | None => None
  end.

Theorem replay_execution_prepare_exact : forall k c ds C,
  replay_execution_prepare k c ds = Some C ->
  exists admitted, replay_prepare k c ds = Some admitted /\
    c_sig C = replay_sig admitted /\ c_body C = replay_body admitted /\
    forallb (replay_def_ok admitted) admitted = true.
Proof.
  intros k c ds C E. unfold replay_execution_prepare in E.
  destruct (replay_prepare k c ds) as [admitted|] eqn:A; [|discriminate].
  exists admitted. split; [reflexivity|]. now apply replay_execution_context_exact in E.
Qed.

Definition replay_execution_normal (C : context) :=
  configured_normal C replay_execution_configuration.

Local Opaque normalize_public Normalize.norm.
Theorem replay_execution_normal_exact : forall C t r,
  replay_execution_normal C t = Some r ->
  r = norm (c_sig C) (c_body C) (S replay_execution_depth) t.
Proof.
  intros C t r E.
  exact (@configured_normal_exact C replay_execution_configuration t r replay_execution_steps_fit E).
Qed.
Local Transparent normalize_public Normalize.norm.

Definition replay_execution_build (C : context) :=
  configured_build C replay_execution_configuration.

Definition replay_execution_certificate (s : system) (k : certificate) : bool :=
  configured_certificate replay_execution_configuration replay_system_budget s k.

Theorem replay_execution_certificate_exact : forall s k,
  replay_execution_certificate s k = true -> check_certificate s k = true.
Proof.
  intros s k E. unfold replay_execution_certificate, configured_certificate in E.
  apply andb_true_iff in E as [_ E].
  eapply certificate_runner_accept_exact; exact E.
Qed.

Definition replay_execution_arithmetic C :=
  configured_arithmetic C replay_execution_configuration replay_system_budget.

Theorem replay_execution_arithmetic_exact : forall C G Fs P k,
  replay_execution_arithmetic C G Fs P k = true ->
  lin_ok_at_normal (S replay_execution_depth) max_linear_depth check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros C G Fs P k E.
  exact (@configured_arithmetic_exact C replay_execution_configuration replay_system_budget
    G Fs P k replay_execution_steps_fit E).
Qed.

(* A normal return with true is the only success. Exhaustion, exceptions,
   undefined or terminated modeled executions, and false all refuse. The
   abstract allocation policy describes successful allocations only. *)
Definition replay_execution_return (o : option (outcome checker_stacks bool)) : bool :=
  match o with Some (Returned _ true) => true | _ => false end.

Definition replay_execution_check (C : context) (P : prop) (e : evid certificate) : bool :=
  replay_prop_budget P && replay_evidence_budget e &&
  replay_physical_decide C replay_execution_configuration replay_system_budget P e.

(* Conversion needs only the configured fuel projections, never the
   reduction of an entire physical execution at the default limits. *)
Local Opaque kernel_check_at_normal replay_physical_decide replay_prop_budget replay_evidence_budget.
Theorem replay_execution_check_exact : forall C P e,
  replay_execution_check C P e = true ->
  kernel_check_at_normal C (S replay_execution_depth) max_linear_depth check_certificate P e = true.
Proof.
  intros C P e E. unfold replay_execution_check in E.
  apply andb_true_iff in E as [_ E].
  exact (@replay_physical_decide_exact C replay_execution_configuration replay_system_budget P e replay_execution_steps_fit E).
Qed.

Theorem replay_execution_check_sound : forall (C : context) (M : model C) P e,
  replay_execution_check C P e = true -> holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M P e E. apply replay_execution_check_exact in E.
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact E].
Qed.

Definition replay_execution_one (C : context) := replay_one_with (replay_execution_check C).

Local Opaque replay_execution_check.
Theorem replay_execution_one_valid : forall (C : context) (M : model C) o,
  replay_result_valid (m_carrier C M) (m_interp C M) o (replay_execution_one C o).
Proof.
  intros C M [id ps P [e|]]. unfold replay_execution_one, replay_one_with.
  - destruct (replay_named ps && replay_execution_check C (replay_goal ps P) e) eqn:E.
    + apply andb_true_iff in E as [N K]. destruct ps as [|a rest]; cbn [replay_result_valid].
      * split; [reflexivity|]. eapply replay_execution_check_sound. exact K.
      * split; [discriminate|]. split; [exact N|].
        apply (proj1 (replay_goal_entailment (m_carrier C M) (m_interp C M) (a::rest) P)).
        eapply replay_execution_check_sound. exact K.
    + exact I.
  - destruct ps; [split; reflexivity|exact I].
Qed.

Definition replay_execution_run (d : replay_document) : option (list replay_status) :=
  match d with ReplayDocument k c ds os =>
    match replay_execution_prepare k c ds with
    | Some C => Some (map (replay_execution_one C) os)
    | None => None
    end
  end.

Theorem replay_execution_run_checked : forall k c ds os results,
  replay_execution_run (ReplayDocument k c ds os) = Some results ->
  exists C, replay_execution_prepare k c ds = Some C /\ results = map (replay_execution_one C) os.
Proof.
  intros k c ds os results E. cbn [replay_execution_run] in E.
  destruct (replay_execution_prepare k c ds) as [C|] eqn:H; [|discriminate].
  inversion E; subst. exists C. auto.
Qed.

Theorem replay_execution_run_length : forall k c ds os results,
  replay_execution_run (ReplayDocument k c ds os) = Some results -> List.length results = List.length os.
Proof.
  intros k c ds os results E. apply replay_execution_run_checked in E as [C [_ R]].
  rewrite R, length_map. reflexivity.
Qed.

Theorem replay_execution_run_valid : forall k c ds os C (M : model C) results,
  replay_execution_prepare k c ds = Some C ->
  replay_execution_run (ReplayDocument k c ds os) = Some results ->
  Forall2 (replay_result_valid (m_carrier C M) (m_interp C M)) os results.
Proof.
  intros k c ds os C M results A E. cbn [replay_execution_run] in E. rewrite A in E.
  inversion E; subst. try clear E A. induction os; cbn [map]; constructor;
    auto using replay_execution_one_valid.
Qed.

(* The differential builder probe uses the very same operation as ELin. *)
Definition replay_execution_system_observe ds G Fs P : option system :=
  match replay_admit [] ds with
  | Some admitted => match replay_execution_context admitted with
    | Some C => match replay_execution_build C (rev G) Fs P with
      | Some s => if replay_system_budget s then Some s else None
      | None => None end
    | None => None end
  | None => None end.

Definition replay_execution_certificate_case variables cs ds k :=
  replay_execution_certificate {| nvars := variables; constraints := cs; disjunctions := ds |} k.

(* Completeness of the extracted adapter's result list, not of a compiler's
   independent obligation inventory. Every input position has one verdict. *)
Theorem replay_execution_run_iff : forall k c ds os results,
  replay_execution_run (ReplayDocument k c ds os) = Some results <->
  exists C, replay_execution_prepare k c ds = Some C /\
    results = map (replay_execution_one C) os.
Proof.
  intros k c ds os results. split; [apply replay_execution_run_checked|].
  intros [C [A ->]]. cbn [replay_execution_run]. now rewrite A.
Qed.

Theorem replay_execution_run_nth : forall k c ds os results i o,
  replay_execution_run (ReplayDocument k c ds os) = Some results ->
  nth_error os i = Some o ->
  exists C, replay_execution_prepare k c ds = Some C /\
    nth_error results i = Some (replay_execution_one C o).
Proof.
  intros k c ds os results i o E N.
  apply replay_execution_run_checked in E as [C [A ->]].
  exists C. split; [exact A|]. now rewrite nth_error_map, N.
Qed.

Theorem replay_execution_run_no_extra_result : forall k c ds os results i,
  replay_execution_run (ReplayDocument k c ds os) = Some results ->
  nth_error os i = None -> nth_error results i = None.
Proof.
  intros k c ds os results i E N.
  apply replay_execution_run_checked in E as [C [_ ->]].
  now rewrite nth_error_map, N.
Qed.

Theorem replay_execution_trusted_exact : forall C id ps P e,
  replay_execution_one C (ReplayObligation id ps P e) = ReplayTrusted <->
  ps = [] /\ e = None.
Proof.
  intros C id ps P [e|]; destruct ps as [|p ps].
  - unfold replay_execution_one, replay_one_with.
    destruct (replay_named [] && replay_execution_check C (replay_goal [] P) e).
    all: split; [discriminate|intros [_ H]; discriminate H].
  - unfold replay_execution_one, replay_one_with.
    destruct (replay_named (p::ps) && replay_execution_check C (replay_goal (p::ps) P) e).
    all: split; [discriminate|intros [H _]; discriminate H].
  - split; [intros _; split; reflexivity|intros _; reflexivity].
  - split; [discriminate|intros [H _]; discriminate H].
Qed.

Theorem replay_execution_unnamed_rejected : forall C id ps P e,
  replay_named ps = false ->
  replay_execution_one C (ReplayObligation id ps P (Some e)) = ReplayRejected.
Proof.
  intros C id ps P e N. unfold replay_execution_one, replay_one_with.
  now rewrite N.
Qed.

Theorem replay_execution_missing_proof_relative_rejected : forall C id p ps P,
  replay_execution_one C (ReplayObligation id (p::ps) P None) = ReplayRejected.
Proof. reflexivity. Qed.

(* The shared configured builder retains exactly the replay fact-count
   policy. Keep an explicit regression theorem when changing either limit. *)
Theorem replay_execution_build_fact_budget : forall C G Fs P,
  replay_facts_budget Fs = false -> replay_execution_build C G Fs P = None.
Proof.
  intros C G Fs P E. unfold replay_execution_build, configured_build, NativeBuilderAdmission.admitted_builder, replay_execution_configuration.
  unfold replay_facts_budget in E. cbn [configured_facts]. now rewrite E.
Qed.
Theorem replay_execution_arithmetic_fact_budget : forall C G Fs P k,
  replay_facts_budget Fs = false -> replay_execution_arithmetic C G Fs P k = false.
Proof.
  intros C G Fs P k E. unfold replay_execution_arithmetic, configured_arithmetic.
  change (match replay_execution_build C G Fs P with
    | Some s => configured_certificate replay_execution_configuration replay_system_budget s k
    | None => false end = false).
  now rewrite replay_execution_build_fact_budget by exact E.
Qed.

(* The executable uses the physical result as its only proof decision.
   No successful fallback through the abstract frame checker is possible. *)
Local Transparent replay_execution_check.
Theorem replay_execution_physical_checked : forall C P e,
  replay_execution_check C P e = true <->
  replay_prop_budget P = true /\ replay_evidence_budget e = true /\
  replay_physical_decide C replay_execution_configuration replay_system_budget P e = true.
Proof. intros. unfold replay_execution_check. repeat rewrite andb_true_iff. tauto. Qed.
Theorem replay_execution_publication_checked : forall C P e,
  replay_execution_check C P e = true ->
  exists after copy retired,
    replay_physical_scope C replay_execution_configuration replay_system_budget P e =
      (Some (Returned after (Some copy)),Some retired) /\ replay_retired_cleanb retired = true.
Proof.
  intros C P e E. apply replay_execution_physical_checked in E as [_ [_ E]].
  now apply replay_physical_decide_publication in E.
Qed.
