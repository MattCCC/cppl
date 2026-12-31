(* The interpreter uses the elaborated tree. Keep the successful parse of
   every pinned file, with an empty remainder, in the source identity proof. *)
From Stdlib Require Import List String.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxElaboration NativeKernelText NativeKernelProgram.
Import ListNotations.

Lemma parsed_completely : forall files p rest,
  parse_files files = POk p rest -> rest = [].
Proof.
  intros files p rest H. unfold parse_files in H.
  destruct (translation_units files) as [[|[file lines] tail]|]; try discriminate.
  all: cbn [parse_units] in H.
  - now injection H.
  - destruct (parse_file file lines), (parse_units tail); try discriminate. now injection H.
Qed.

Lemma elaborated_source : forall files p,
  source_program files = Fine p ->
  exists tree, parse_files files = POk tree [] /\ elaborate (directives_of files) tree = Fine p.
Proof.
  intros files p H. unfold source_program in H.
  destruct (parse_files files) as [tree rest|msg pos] eqn:P; [|discriminate].
  apply parsed_completely in P. subst rest. exists tree. split; [reflexivity|exact H].
Qed.

Theorem kernel_source_elaborates :
  exists tree, parse_files kernel_sources = POk tree [] /\
    elaborate (directives_of kernel_sources) tree = Fine kernel_program.
Proof. exact (elaborated_source _ _ kernel_program_is_source). Qed.

Local Open Scope string_scope.
Lemma primitive_header_resolves :
  kernel_lookup "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0 <> None /\
  kernel_lookup "kernel/src/term.cpp" "Term::primitive" 0 = None.
Proof. vm_compute. split; [discriminate | reflexivity]. Qed.
