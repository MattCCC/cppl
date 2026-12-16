(* The public check of the kernel, run from its C++ source, is sound.

   For every allocation behaviour, every depth of the evaluator, every
   configuration and every object that the arguments' classes can hold: the run
   has no undefined behaviour, leaves the caller's objects as they were, throws
   nothing but std::bad_alloc, and returns either a rejection or an Acceptance.
   An Acceptance carries the proposition that was given and the revision of the
   context it was checked in, the checker of the model accepts the same
   evidence for the same proposition, and so the proposition holds in every
   model of the context's definitions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize KernelFuel NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface
  NativeKernelEvidence NativeKernelSubstitution NativeKernelDescriptions NativeKernelPropositions NativeKernelArithmetic
  NativeKernelFloatTerms NativeKernelFacts NativeKernelContext NativeKernelLinear NativeKernelCertificate NativeKernelChecker.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Every promise of NativeKernelInterface, kept by the component it is about. *)
Definition type_of_proved : type_of_refines :=
  type_of_spec float_literal_type_spec (float_primitive_type_spec describe_type_spec).
Definition normalize_proved : normalize_refines :=
  normalize_spec (normalize_primitive_spec describe_type_spec) normalize_float_primitive_spec.
Definition arithmetic_system_proved : arithmetic_system_refines :=
  arithmetic_system_spec type_of_proved normalize_proved shift_proposition_spec (compare_spec describe_type_spec).

(* Contexts. *)
Definition admitted (ds : list definition) : Prop :=
  (forall d ps R, signature_of ds d = Some (ps, R) -> ty_ok R = true) /\
  (forall d ps R b, signature_of ds d = Some (ps, R) -> body_of ds d = Some b ->
     type_of (signature_of ds) (rev ps) b = Some R).
Definition formal_context (ds : list definition) (A : admitted ds) : context :=
  {| c_sig := signature_of ds; c_body := body_of ds; c_sig_ok := proj1 A; c_body_typed := proj2 A |}.

(* What the run of check returns. *)
Definition accepted (P : prop) (revision : option nat) (v : value) : Prop :=
  v = VObj C_Acceptance [(F_proposition_, enc_of_prop P); (F_revision_, VShared revision); (F_valid_, VBool true)].
Definition decided_by_model (ds : list definition) (A : admitted ds) (revision : option nat) (L : core_limits)
    (P : native_prop) (e : native_evid) (r : rv) : Prop :=
  (exists v Q k, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\ accepted Q revision v /\
     prop_of_native P = Some Q /\ evid_of_native e = Some k /\
     exists l, forall l', l <= l' ->
       kernel_check_at_normal (formal_context ds A) (S (max_term_depth L)) l' check_certificate Q k = true) \/
  (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)).

Theorem native_check_refines : forall refuse fuel a b c d ds (A : admitted ds) revision P e L M n,
  below n M -> context_fits ds -> gives M a (enc_context ds revision) -> gives M b (enc_prop P) -> fits_prop P ->
  gives M c (enc_evid e) -> fits_evid e -> limits_at M d L ->
  pure (kernel refuse fuel (check_function "check" 0) [a; b; c; d]) M n (decided_by_model ds A revision L P e) only_allocation.
Proof.
  intros refuse fuel a b c d ds A revision P e L M n B Fds G1 G2 FP G3 Fe HL.
  eapply pure_weaken.
  - eapply (check_spec type_of_proved normalize_proved shift_proposition_spec instantiate_proposition_spec float_row_spec
      int_row_spec arithmetic_system_proved); eauto.
  - intros r [(v & Q & k & -> & HA & HP & He & V & l & K) | (v & -> & _)]; [left | right; eauto].
    exists v, Q, k. split; [reflexivity|]. split; [exact HA|]. split; [exact HP|]. split; [exact He|].
    exists l. intros l' Hl. unfold kernel_check_at_normal, kernel_check_with_fuels, formal_context, check. cbn [c_sig c_body].
    rewrite V. cbn [andb]. apply K, Hl.
  - auto.
Qed.

(* Soundness: what an Acceptance carries holds in every model. *)
Theorem native_check_sound : forall refuse fuel a b c d ds (A : admitted ds) revision P e L M n (I : model (formal_context ds A)),
  below n M -> context_fits ds -> gives M a (enc_context ds revision) -> gives M b (enc_prop P) -> fits_prop P ->
  gives M c (enc_evid e) -> fits_evid e -> limits_at M d L ->
  pure (kernel refuse fuel (check_function "check" 0) [a; b; c; d]) M n
    (fun r => (exists v Q, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\ accepted Q revision v /\
                 prop_of_native P = Some Q /\ holds (m_carrier _ I) (m_interp _ I) [] Q) \/
              (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v))) only_allocation.
Proof.
  intros. eapply pure_weaken; [eapply (native_check_refines _ _ _ _ _ _ _ A); eassumption | | auto].
  intros r [(v & Q & k & -> & HA & HP & _ & l & K) | R]; [left | right; exact R].
  exists v, Q. split; [reflexivity|]. split; [exact HA|]. split; [exact HP|].
  exact (@kernel_check_at_normal_sound (formal_context ds A) I (S (max_term_depth L)) l check_certificate
    check_certificate_sound Q k (K l (le_n l))).
Qed.

(* The same about a run from an empty store, written out: the outcomes a run
   can have, and nothing about the logic it was proved with. *)
Theorem native_kernel_sound : forall refuse fuel ds (A : admitted ds) revision P e L (I : model (formal_context ds A)),
  context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  match kernel refuse fuel (check_function "check" 0)
          [RVal (enc_context ds revision); RVal (enc_prop P); RVal (enc_evid e); RVal (enc_limits L)] (State [] 0) with
  | None => True
  | Some (Returned t (RVal (VExp _ _ true v))) =>
      memory t = [] /\ exists Q, prop_of_native P = Some Q /\ accepted Q revision v /\ holds (m_carrier _ I) (m_interp _ I) [] Q
  | Some (Returned t (RVal (VExp _ _ false _))) => memory t = []
  | Some (Raised t e) => memory t = [] /\ e = AllocationFailure
  | _ => False
  end.
Proof.
  intros refuse fuel ds A revision P e L I Fds FP Fe FL.
  pose proof (native_check_sound refuse fuel (RVal (enc_context ds revision)) (RVal (enc_prop P)) (RVal (enc_evid e))
    (RVal (enc_limits L)) ds A revision P e L [] 0 I (below_nil 0) Fds eq_refl eq_refl FP eq_refl Fe (conj FL eq_refl)) as H.
  unfold pure, wp in H. destruct (kernel _ _ _ _ _) as [[t r | t x | |]|]; try exact H.
  - destruct H as (HM & _ & [(v & Q & -> & HA & HP & HH) | (v & ->)]); [split; [exact HM | eauto] | exact HM].
  - destruct H as (HM & _ & HE). split; [exact HM | exact HE].
Qed.

(* No run accepts False. *)
Corollary native_kernel_consistent : forall refuse fuel ds (A : admitted ds) revision e L (I : model (formal_context ds A)) t T U v,
  context_fits ds -> fits_evid e -> limits_fit L ->
  kernel refuse fuel (check_function "check" 0)
    [RVal (enc_context ds revision); RVal (enc_prop NFalse); RVal (enc_evid e); RVal (enc_limits L)] (State [] 0)
  <> Some (Returned t (RVal (VExp T U true v))).
Proof.
  intros refuse fuel ds A revision e L I t T U v Fds Fe FL E.
  pose proof (native_kernel_sound refuse fuel ds A revision NFalse e L I Fds Logic.I Fe FL) as H. rewrite E in H.
  destruct H as (_ & Q & HP & _ & HH). injection HP as <-. exact HH.
Qed.
