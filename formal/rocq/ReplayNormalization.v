(* Differential observation at explicit CoreLimits. The judgment checker
   remains independent of this executable observation. The private wire uses
   the default limits; other callers can select the complete Reader budget. *)
From Stdlib Require Import ZArith.
From CppL Require Import EvidenceReplay NativeBudget NativePolynomialExecution
  NativeNormalizerExecution NativePrimitiveExecution.

Definition replay_normalization_at ds depth degree max_terms limit :=
  normalize_public (replay_sig ds) (replay_body ds)
    (extended_integer_leaf_at depth degree limit max_terms) extended_float_leaf limit depth.

Theorem replay_normalization_refines_at : forall ds depth degree max_terms limit t r,
  (0 <= limit <= uint64_max)%Z ->
  replay_normalization_at ds depth degree max_terms limit t = Some r ->
  r = Normalize.norm (replay_sig ds) (replay_body ds) (S depth) t.
Proof.
  intros ds depth degree max_terms limit t r L E. unfold replay_normalization_at in E.
  eapply normalize_public_refines; [exact L|apply extended_primitive_contract_at; exact L|exact E].
Qed.

Definition replay_normalization ds :=
  replay_normalization_at ds 512 64 native_default_polynomial_terms 1048576%Z.

Theorem replay_normalization_refines : forall ds t r,
  replay_normalization ds t = Some r ->
  r = Normalize.norm (replay_sig ds) (replay_body ds) 513 t.
Proof.
  intros ds t r E. unfold replay_normalization in E.
  apply (replay_normalization_refines_at ds 512 64 native_default_polynomial_terms 1048576%Z t r).
  - vm_compute. split; reflexivity || discriminate.
  - exact E.
Qed.
