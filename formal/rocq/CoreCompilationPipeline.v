(* C++L 1.2.0: proof admission followed by erasure.
   This is a closed abstract compile-to-IR pipeline. It is not a theorem about
   Clang/LLVM generated native instructions or physical ABI layout. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import ErasureCore CoreCertificateGate CoreTrustEffects.
Import ListNotations.

Record compilation_input : Type := {
  compile_source_identity : nat;
  compile_program_identity : nat;
  compile_expected : list obligation;
  compile_certificate : certificate;
  compile_claim : claim;
  compile_command : command;
}.

Definition certification_granted (check : evidence_checker)
           (input : compilation_input) : bool :=
  valid_certificate check (compile_source_identity input)
    (compile_program_identity input)
    (compile_expected input)
    (compile_certificate input) &&
  closure_checked (compile_claim input).

Definition verified_compile (check : evidence_checker)
           (input : compilation_input) : option command :=
  if certification_granted check input then Some (erase_command (compile_command input))
  else None.

Theorem no_unchecked_compilation : forall check input output,
    verified_compile check input = Some output ->
    certification_granted check input = true.
Proof.
  intros check input output H. unfold verified_compile in H.
  destruct (certification_granted check input) eqn:B; [reflexivity|discriminate].
Qed.

Theorem compiled_program_is_erased : forall check input output,
    verified_compile check input = Some output ->
    output = erase_command (compile_command input).
Proof.
  intros check input output H. unfold verified_compile in H.
  destruct (certification_granted check input); [|discriminate].
  now inversion H.
Qed.

Theorem compiled_execution_matches_source : forall check input output fuel state,
    verified_compile check input = Some output ->
    execute fuel output state = execute fuel (compile_command input) state.
Proof.
  intros check input output fuel state H.
  rewrite (compiled_program_is_erased check input output H).
  apply execute_erasure.
Qed.

Theorem compiled_execution_does_not_invent_success : forall check input output fuel state,
    verified_compile check input = Some output ->
    execute fuel (compile_command input) state = None ->
    execute fuel output state = None.
Proof.
  intros check input output fuel state Compiled Failed.
  rewrite (compiled_execution_matches_source check input output fuel state Compiled).
  exact Failed.
Qed.

Theorem publication_requires_explicit_trust_closure : forall check input output,
    verified_compile check input = Some output ->
    closure_checked (compile_claim input) = true.
Proof.
  intros check input output H. apply no_unchecked_compilation in H.
  unfold certification_granted in H.
  now apply andb_true_iff in H as [_ Closure].
Qed.

Theorem publication_requires_certificate : forall check input output,
    verified_compile check input = Some output ->
    valid_certificate check (compile_source_identity input)
      (compile_program_identity input)
      (compile_expected input)
      (compile_certificate input) = true.
Proof.
  intros check input output H. apply no_unchecked_compilation in H.
  unfold certification_granted in H.
  now apply andb_true_iff in H as [Certificate _].
Qed.
