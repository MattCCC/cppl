(* The literal alternative, shared by the linear builder and floating conversion. *)
From Stdlib Require Import List.
From CppL Require Import Syntax NativeCxxValue NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding.
Import ListNotations.

(* std::get_if<Literal> on a term: a literal, or an alternative that is not one. *)
Lemma term_literal_cases : forall u, (exists w s v, u = Lit w s v) \/
  ((exists i x, enc_of_term u = VObj C_Term [(F_node, VAlt i x)] /\ has_type (RClass C_Literal) x = false) /\
   forall w s v, u <> Lit w s v).
Proof.
  intros u. destruct u; [right | left; do 3 eexists; reflexivity | right .. ];
    (split; [unfold enc_of_term, enc_term; cbn [native_of_term enc_term_node]; do 2 eexists; split; reflexivity | discriminate]).
Qed.
