(* The existing checker is sound with arbitrary normalization and linear
   translation fuel. A fixed fuel is a choice of decision procedure, not a
   semantic hypothesis. This module does not interpret C++ execution. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear NativeArithmeticCertificate BoundedKernel NativeRuleControl.
From CppL Require Import EvidenceArguments.
Import ListNotations.

Definition kernel_check_at (C : context) (normal_fuel linear_fuel : nat)
    (decide : system -> certificate -> bool) : prop -> evid certificate -> bool :=
  check (c_sig C) (norm (c_sig C) (c_body C) normal_fuel) certificate
    (lin_ok_at linear_fuel decide (c_sig C) (c_body C)).

(* One reference for both public reflexivity and arithmetic translation.
   The two normalization fuels are exposed here so historical callers keep
   their existing semantics; the configured native model uses one depth. *)
Definition kernel_check_with_fuels (C : context)
    (normal_fuel arithmetic_fuel linear_fuel : nat)
    (decide : system -> certificate -> bool) : prop -> evid certificate -> bool :=
  check (c_sig C) (norm (c_sig C) (c_body C) normal_fuel) certificate
    (lin_ok_at_normal arithmetic_fuel linear_fuel decide (c_sig C) (c_body C)).

Definition kernel_check_at_normal C normal_fuel linear_fuel :=
  kernel_check_with_fuels C normal_fuel normal_fuel linear_fuel.

Theorem kernel_check_with_fuels_sound : forall (C : context) (M : model C)
    normal_fuel arithmetic_fuel linear_fuel (decide : system -> certificate -> bool),
  (forall s k, decide s k = true -> forall sg,
    Forall (sat sg) (constraints s) ->
    (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False) ->
  forall P e, kernel_check_with_fuels C normal_fuel arithmetic_fuel linear_fuel decide P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros [sig body sig_ok body_typed] [Abs I proj_ok elem_ok call_ok call_body]
    normal_fuel arithmetic_fuel linear_fuel decide decide_sound P e E.
  unfold kernel_check_with_fuels in E. cbn [c_sig c_body m_carrier m_interp] in *.
  apply (check_sound sig sig_ok (norm sig body normal_fuel) certificate
    (lin_ok_at_normal arithmetic_fuel linear_fuel decide sig body) Abs I proj_ok elem_ok call_ok)
    with (e := e); [| |exact E].
  - intros G rho t T Henv Ht.
    assert (S : type_of sig G (norm sig body normal_fuel t) = Some T /\
      eval Abs I rho (norm sig body normal_fuel t) = eval Abs I rho t).
    { eapply norm_sound; eauto. }
    exact (proj2 S).
  - intros G Fs Q k rho Ek VF VQ Henv HF.
    eapply lin_sound_model_at_normal with (G := G) (rho := rho); eauto.
Qed.

Theorem kernel_check_at_sound : forall (C : context) (M : model C)
    normal_fuel linear_fuel (decide : system -> certificate -> bool),
  (forall s k, decide s k = true -> forall sg,
    Forall (sat sg) (constraints s) ->
    (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False) ->
  forall P e, kernel_check_at C normal_fuel linear_fuel decide P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M n l decide D P e E.
  exact (@kernel_check_with_fuels_sound C M n max_depth l decide D P e E).
Qed.

Theorem kernel_check_at_normal_sound : forall (C : context) (M : model C)
    normal_fuel linear_fuel (decide : system -> certificate -> bool),
  (forall s k, decide s k = true -> forall sg,
    Forall (sat sg) (constraints s) ->
    (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False) ->
  forall P e, kernel_check_at_normal C normal_fuel linear_fuel decide P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M n l decide D P e E.
  exact (@kernel_check_with_fuels_sound C M n n l decide D P e E).
Qed.

Theorem kernel_check_at_normal_default : forall C l decide P e,
  kernel_check_at_normal C max_depth l decide P e =
    kernel_check_at C max_depth l decide P e.
Proof. reflexivity. Qed.

Corollary kernel_check_at_normal_consistent : forall (C : context) (M : model C) n l e,
  kernel_check_at_normal C n l check_certificate PFalse e = false.
Proof.
  intros C M n l e.
  destruct (kernel_check_at_normal C n l check_certificate PFalse e) eqn:E;
    [|reflexivity].
  exfalso. exact (@kernel_check_at_normal_sound C M n l check_certificate
    check_certificate_sound PFalse e E).
Qed.

Corollary kernel_check_at_consistent : forall (C : context) (M : model C) n l e,
  kernel_check_at C n l check_certificate PFalse e = false.
Proof.
  intros C M n l e. destruct (kernel_check_at C n l check_certificate PFalse e) eqn:E;
    [|reflexivity].
  exfalso. exact (kernel_check_at_sound C M n l check_certificate check_certificate_sound PFalse e E).
Qed.

Theorem kernel_check_at_default : forall C P e,
  kernel_check_at C max_depth max_linear_depth check_certificate P e = kernel_check C P e.
Proof. intros. unfold kernel_check_at, kernel_check, nf, lin_ok, lin_ok_at. reflexivity. Qed.

Theorem bounded_kernel_check_at_default : forall C P e,
  kernel_check_at C max_depth max_linear_depth native_check_certificate P e = bounded_kernel_check C P e.
Proof. intros. unfold kernel_check_at, bounded_kernel_check, nf, lin_ok_with. reflexivity. Qed.

Corollary bounded_kernel_check_at_sound : forall (C : context) (M : model C) n l P e,
  kernel_check_at C n l native_check_certificate P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M n l P e E.
  eapply kernel_check_at_sound; eauto using native_check_certificate_sound.
Qed.

(* The existing 19-rule relation composes with the configurable procedures.
   The real C++ execution-to-relation theorem remains a separate obligation. *)
Theorem bounded_control_sound_at : forall (C : context) (M : model C) n l m P e,
  valid (c_sig C) [] P = true ->
  native_rule_accept (c_sig C) (fun t => Some (norm (c_sig C) (c_body C) n t))
    (lin_ok_at l native_check_certificate (c_sig C) (c_body C)) m [] [] P e ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M n l m P e V R.
  apply (bounded_kernel_check_at_sound C M n l P e).
  unfold kernel_check_at, check. rewrite V. cbn [andb].
  exact (native_rule_refines _ _ _ _ _ _ _ _ R).
Qed.

(* The native forward certificate model refines the existing exact checker,
   including recursively nested split and disjunction certificates. No new
   logical rule or executable authority is introduced. *)
Lemma native_linear_refines_at : forall fuel S B G Fs P k,
  lin_ok_at fuel native_check_certificate S B G Fs P k = true ->
  lin_ok_at fuel check_certificate S B G Fs P k = true.
Proof.
  intros fuel S B G Fs P k E. unfold lin_ok_at in *. destruct (arithmetic_system S B G fuel Fs P);
    [now apply native_check_certificate_refines|discriminate E].
Qed.

(* This is a refinement to the original exact checker at arbitrary fuel for
   every derivation of the 19-branch control relation, not merely a soundness
   theorem about a separate checker. Executing native C++ still has to be
   shown to produce such a derivation. *)
Theorem bounded_control_exact_at : forall (C : context) n l m P e,
  valid (c_sig C) [] P = true ->
  native_rule_accept (c_sig C) (fun t => Some (norm (c_sig C) (c_body C) n t))
    (lin_ok_at l native_check_certificate (c_sig C) (c_body C)) m [] [] P e ->
  kernel_check_at C n l check_certificate P e = true.
Proof.
  intros C n l m P e V R. unfold kernel_check_at, check. rewrite V. cbn [andb].
  eapply native_rule_refines_with_normal; [| |exact R].
  - intros t r H. now inversion H.
  - intros G Fs Q k E.
    eapply native_linear_refines_at; exact E.
Qed.

Corollary bounded_control_exact_default : forall (C : context) m P e,
  valid (c_sig C) [] P = true ->
  native_rule_accept (c_sig C) (fun t => Some (nf (c_sig C) (c_body C) t))
    (lin_ok_with native_check_certificate (c_sig C) (c_body C)) m [] [] P e ->
  kernel_check C P e = true.
Proof.
  intros C m P e V. rewrite <- (kernel_check_at_default C P e).
  unfold nf, lin_ok_with. generalize max_depth max_linear_depth.
  intros n l R. exact (bounded_control_exact_at C n l m P e V R).
Qed.

(* Concrete witness: 513 calls, each individually admitted. The native API
   can use a depth limit of 513, but Normalize.nf only has 512 units of fuel.
   These examples prove the distinction on the Coq side; the paired C++ test
   checks the same context using the real kernel, not a model of its verdict. *)
Definition chain_ty := TInt 8 true.
Definition chain_zero := Lit 8 true 0%Z.
Definition chain_sig (d : nat) : option (list ty * ty) :=
  if Nat.ltb d 513 then Some ([], chain_ty) else None.
Definition chain_body (d : nat) : option term :=
  if Nat.ltb d 513 then
    Some (match d with O => chain_zero | S prev => Call prev [] end)
  else None.

Lemma chain_sig_ok : forall d ps R, chain_sig d = Some (ps,R) -> ty_ok R = true.
Proof.
  intros d ps R E. unfold chain_sig in E. destruct (Nat.ltb d 513);
    [|discriminate E]. inversion E; subst. reflexivity.
Qed.

Lemma chain_body_typed : forall d ps R b,
  chain_sig d = Some (ps,R) -> chain_body d = Some b ->
  type_of chain_sig (rev ps) b = Some R.
Proof.
  intros d ps R b S B. unfold chain_sig in S.
  destruct (Nat.ltb d 513) eqn:L; [|discriminate S].
  inversion S; subst ps R. unfold chain_body in B. rewrite L in B.
  destruct d as [|d].
  - inversion B; subst b. reflexivity.
  - inversion B; subst b.
    cbn [type_of].
    unfold chain_sig. apply Nat.ltb_lt in L.
    assert (Nat.ltb d 513 = true) as L' by (apply Nat.ltb_lt; lia).
    rewrite L'. reflexivity.
Qed.

Definition chain_context : context :=
  {| c_sig := chain_sig; c_body := chain_body;
     c_sig_ok := chain_sig_ok; c_body_typed := chain_body_typed |}.
Definition chain_goal := PEq chain_ty (Call 512 []) chain_zero.

Example chain_goal_typed : valid chain_sig [] chain_goal = true.
Proof. vm_compute. reflexivity. Qed.

Example chain_default_normalizer_stops : nf chain_sig chain_body (Call 512 []) = Call 0 [].
Proof. vm_compute. reflexivity. Qed.

Example chain_default_checker_refuses : kernel_check chain_context chain_goal ERefl = false.
Proof. vm_compute. reflexivity. Qed.

Example chain_configured_checker_accepts :
  kernel_check_at chain_context 513 max_linear_depth check_certificate chain_goal ERefl = true.
Proof. vm_compute. reflexivity. Qed.

Example chain_configured_bounded_checker_accepts :
  kernel_check_at chain_context 513 max_linear_depth native_check_certificate chain_goal ERefl = true.
Proof. vm_compute. reflexivity. Qed.

(* The contradiction is a ground equality only once the final definition is
   unfolded. The certificate uses the second equality row (constant 1).
   With one unit less normalization fuel that row is instead a variable's
   upper bound, so the very same certificate must be refused. *)
Definition chain_arithmetic_fact := PEq chain_ty (Call 2 []) (Lit 8 true 1%Z).
Definition chain_arithmetic_certificate := FarkasSum [(1%nat,1%Z)].
Example arithmetic_short_normalization_refuses :
  lin_ok_at_normal 2 16 check_certificate chain_sig chain_body []
    [chain_arithmetic_fact] PFalse chain_arithmetic_certificate = false.
Proof. vm_compute. reflexivity. Qed.
Example arithmetic_exact_normalization_accepts :
  lin_ok_at_normal 3 16 check_certificate chain_sig chain_body []
    [chain_arithmetic_fact] PFalse chain_arithmetic_certificate = true.
Proof. vm_compute. reflexivity. Qed.

(* Exercise the same configurable arithmetic leaf through the public ELin
   rule, not just the translator in isolation. *)
Definition chain_arithmetic_goal := PImp chain_arithmetic_fact PFalse.
Definition chain_arithmetic_proof : evid certificate :=
  EImpI chain_arithmetic_fact (ELin [(chain_arithmetic_fact, EHyp 0)] chain_arithmetic_certificate).
Example arithmetic_public_normalization_accepts :
  kernel_check_at_normal chain_context 3 16 check_certificate
    chain_arithmetic_goal chain_arithmetic_proof = true.
Proof. vm_compute. reflexivity. Qed.
