(* M5/M6 execution adapter. The mathematical specification remains in
   EvidenceReplay and KernelFuel; the resource-sensitive operations are the
   existing M7 implementations. This module adds no proof rule or arithmetic
   algorithm. A modeled failure cannot be turned into a successful judgment. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Linear Certificate
  EvidenceReplay ReplayLimits NativeBudget NativePolynomialExecution
  NativeNormalizerExecution NativePrimitiveExecution NativeBooleanBuilder
  NativeSystemTransport NativeCertificateExecution NativeCertificateRunner
  NativeExecution NativeCheckerFrames NativeControlExecution KernelFuel.
Import ListNotations.

Definition replay_execution_depth : nat := 512.
Definition replay_execution_degree : nat := 64.
Definition replay_execution_steps : Z := 1048576%Z.
Definition replay_execution_index : nat := Z.to_nat (2^32)%Z.
Definition replay_execution_certificate_limits : certificate_limits :=
  {| certificate_max_nodes := 16384; certificate_max_depth := replay_execution_depth;
     certificate_size_max := 65536 |}.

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
  normalize_public (c_sig C) (c_body C)
    (extended_integer_leaf_at replay_execution_depth replay_execution_degree
      replay_execution_steps native_default_polynomial_terms)
    extended_float_leaf replay_execution_steps replay_execution_depth.

Theorem replay_execution_normal_exact : forall C t r,
  replay_execution_normal C t = Some r ->
  r = norm (c_sig C) (c_body C) (S replay_execution_depth) t.
Proof.
  intros C t r E. unfold replay_execution_normal in E.
  eapply normalize_public_refines;
    [exact replay_execution_steps_fit|apply extended_primitive_contract_at;
     exact replay_execution_steps_fit|exact E].
Qed.

Definition replay_execution_build (C : context) G Fs P :=
  if replay_facts_budget Fs then
    boolean_builder C replay_execution_degree replay_execution_steps max_linear_depth G Fs P
  else None.

Definition replay_execution_certificate (s : system) (k : certificate) : bool :=
  replay_system_budget s &&
  match run_refutes s replay_execution_certificate_limits (S replay_execution_depth) k with
  | Some _ => true
  | None => false
  end.

Theorem replay_execution_certificate_exact : forall s k,
  replay_execution_certificate s k = true -> check_certificate s k = true.
Proof.
  intros s k E. unfold replay_execution_certificate in E.
  apply andb_true_iff in E as [_ E].
  destruct (run_refutes s replay_execution_certificate_limits (S replay_execution_depth) k)
    as [out|] eqn:R; [|discriminate].
  eapply run_refutes_exact. exact R.
Qed.

Definition replay_execution_arithmetic C G Fs P k :=
  match replay_execution_build C G Fs P with
  | Some s => replay_execution_certificate s k
  | None => false
  end.

Theorem replay_execution_arithmetic_exact : forall C G Fs P k,
  replay_execution_arithmetic C G Fs P k = true ->
  lin_ok_at max_linear_depth check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros C G Fs P k E. unfold replay_execution_arithmetic, replay_execution_build in E.
  destruct (replay_facts_budget Fs); [|discriminate].
  destruct (boolean_builder C replay_execution_degree replay_execution_steps max_linear_depth G Fs P)
    as [s|] eqn:B; [|discriminate].
  pose proof (boolean_builder_correspondence C replay_execution_degree replay_execution_steps
    max_linear_depth replay_execution_steps_fit) as R.
  unfold builder_correspondence in R.
  destruct (R G Fs P s B) as [t [T Q]]. unfold lin_ok_at. rewrite T.
  eapply certificate_transport; [exact Q|now apply replay_execution_certificate_exact in E].
Qed.

(* A normal return with true is the only success. Exhaustion, exceptions,
   undefined or terminated modeled executions, and false all refuse. The
   abstract allocation policy describes successful allocations only. *)
Definition replay_execution_return (o : option (outcome checker_stacks bool)) : bool :=
  match o with Some (Returned _ true) => true | _ => false end.

Definition replay_execution_check (C : context) (P : prop) (e : evid certificate) : bool :=
  replay_prop_budget P && replay_evidence_budget e &&
  replay_execution_return
    (frame_public (c_sig C) replay_execution_depth (replay_execution_normal C)
       (replay_execution_arithmetic C) replay_execution_index replay_max_facts exact_growth
       (S replay_execution_depth) P e).

Theorem replay_execution_check_exact : forall C P e,
  replay_execution_check C P e = true ->
  kernel_check_at C (S replay_execution_depth) max_linear_depth check_certificate P e = true.
Proof.
  intros C P e E. unfold replay_execution_check in E.
  apply andb_true_iff in E as [_ E]. unfold replay_execution_return in E.
  destruct (frame_public (c_sig C) replay_execution_depth (replay_execution_normal C)
    (replay_execution_arithmetic C) replay_execution_index replay_max_facts exact_growth
    (S replay_execution_depth) P e) as [o|] eqn:F; [|discriminate].
  destruct o as [after b|after ex| | ]; try discriminate.
  destruct b; [|discriminate].
  apply frame_public_refines in F as [R _]. unfold kernel_check_at.
  eapply execute_public_refines_with_normal; [| |exact R].
  - intros t r H. symmetry. eapply replay_execution_normal_exact; exact H.
  - intros G Fs Q k H. eapply replay_execution_arithmetic_exact; exact H.
Qed.

Theorem replay_execution_check_sound : forall (C : context) (M : model C) P e,
  replay_execution_check C P e = true -> holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M P e E. apply replay_execution_check_exact in E.
  eapply kernel_check_at_sound; [exact check_certificate_sound|exact E].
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
  - destruct ps; cbn [replay_result_valid]; auto.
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
  rewrite R, map_length. reflexivity.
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
