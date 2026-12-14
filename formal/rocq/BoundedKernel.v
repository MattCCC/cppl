(* Compose the existing 19-rule logical checker, existing normalization and
   arithmetic translation, and the forward checked-arithmetic certificate
   algorithm. This closes soundness of THIS Coq executable model, not the
   correspondence between the native C++ execution and this model. *)
From Stdlib Require Import List Bool.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear NativeArithmeticCertificate.
Import ListNotations.

Definition bounded_kernel_check (C : context) : prop -> evid certificate -> bool :=
  check (c_sig C) (nf (c_sig C) (c_body C)) certificate
    (lin_ok_with native_check_certificate (c_sig C) (c_body C)).

Theorem bounded_kernel_sound : forall (C : context) (M : model C) P e,
  bounded_kernel_check C P e = true -> holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros [sig body sig_ok body_typed] [Abs I proj_ok elem_ok call_ok call_body] P e E.
  unfold bounded_kernel_check in E. cbn [c_sig c_body m_carrier m_interp] in *.
  apply (check_sound sig sig_ok (nf sig body) certificate
    (lin_ok_with native_check_certificate sig body) Abs I proj_ok elem_ok call_ok)
    with (e := e); [| |exact E].
  - intros G rho t T Henv Ht. eapply nf_sound; eauto.
  - intros G Fs Q k rho Ek VF VQ Henv HF.
    eapply lin_sound_model_with with (G := G) (rho := rho);
      eauto using native_check_certificate_sound.
Qed.

Corollary bounded_kernel_consistent : forall (C : context) (M : model C) e,
  bounded_kernel_check C PFalse e = false.
Proof.
  intros C M e. destruct (bounded_kernel_check C PFalse e) eqn:E; [|reflexivity].
  exfalso. exact (bounded_kernel_sound C M PFalse e E).
Qed.
