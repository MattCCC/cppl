(* Differential observation at the default CoreLimits. The judgment checker
   remains independent of this executable observation. *)
From Coq Require Import ZArith.
From CppL Require Import EvidenceReplay NativeNormalizerExecution NativePrimitiveExecution.

Definition replay_normalization ds :=
  normalize_public (replay_sig ds) (replay_body ds)
    (extended_integer_leaf 512 64 1048576%Z) extended_float_leaf 1048576%Z 512.

Theorem replay_normalization_refines : forall ds t r,
  replay_normalization ds t = Some r ->
  r = Normalize.norm (replay_sig ds) (replay_body ds) 513 t.
Proof.
  intros ds t r. unfold replay_normalization.
  apply normalize_public_refines.
  - vm_compute. split; reflexivity || discriminate.
  - apply extended_primitive_contract. vm_compute. split; reflexivity || discriminate.
Qed.
