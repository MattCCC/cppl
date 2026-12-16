(* The translation of kernel/src/linear.cpp: fact, refuted and arithmetic_system. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Lemma coeff_perm : forall l l', Permutation l l' -> forall v, coeff l v = coeff l' v.
Proof.
  intros l l' P. induction P; intros v; rewrite ?coeff_cons; try reflexivity.
  - rewrite IHP. reflexivity.
  - lia.
  - rewrite IHP1, IHP2. reflexivity.
Qed.

Lemma same_equiv : forall rows k e, expr_same rows k e -> expr_equiv rows k e.
Proof. intros rows k e (I & P & K). split; [exact I | split; [intros v; apply coeff_perm, P | exact K]]. Qed.

(* Builder::normal: the normal form of a term. *)
Lemma normal_at : forall ds L G M n c0 r St a t refuse fuel,
  normalize_refines -> below n M -> c0 < n -> builder_at M c0 ds L G r St -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (here "Builder::normal" 0) [RLoc (at_cell c0); a]) M n
    (expects (RClass C_Term) enc_of_term
       (fun u => term_fits u /\ u = norm (signature_of ds) (body_of ds) (S (max_term_depth L)) t)) only_allocation.
Proof.
  intros ds L G M n c0 r St a t refuse fuel Hn B C0 BA A Ft.
  destruct BA as (g & b & pc & pl & lv & revision & q & first & tq & before & after & Lk & Bo & Npc & Fpc & Cf & Npl & Fpl & Lf & _).
  destruct Bo as (hints & vt & xt & dt & rt & _ & -> & _).
  enter. unfold located. cbv beta iota. repeat bind.
  pose proof (X _ _ Lk) as Lk0. unfold enc_builder in Lk0.
  go.
  eapply wp_pure; [eapply Hn; [below_tac | split; [exact Cf | exists revision; cbn [gives]; fetch_tac] | gives_tac | exact Ft
    | split; [exact Lf | cbn [gives]; fetch_tac]] | result_tac; shapes | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end].
  all: go.
  all: destruct Y as [(u & -> & (Fu & Eu)) | (u & -> & H)]; go.
  all: try leave.
  - left. exists u. split; [reflexivity | split; assumption].
  - right. exists u. split; [reflexivity | exact H].
Qed.
