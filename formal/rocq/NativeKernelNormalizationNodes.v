(* normalize_impl of kernel/src/context.cpp: projections. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute NativeKernelNormalizationLeaves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A node built again from its normalized arguments. *)
Ltac nbuild :=
  nleave; left; cbv beta;
  lazymatch goal with |- exists u, _ /\ term_fits u /\ u = ?v => exists v end;
  norm_unfold; cbn [norm map];
  split; [rewrite ?enc_term_proj, ?enc_term_elem, ?enc_ty_int, ?enc_ty_value, ?enc_ty_indexed, ?enc_ty_float; reflexivity
         | split; [cbn [term_fits ty_fits every map] in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
                   repeat split; first [assumption | numerals; lia] | reflexivity]].
#[local] Hint Extern 1 (fits_size (List.length (map _ _))) => rewrite length_map; assumption : kernel_specs.

Lemma norm_proj : forall refuse j D i u, norm_promise refuse j -> norm_below refuse (S j) (Proj D i u).
Proof.
  intros refuse j D i u IH. start_norm.
  assert (FD : fits_type (encode_native_type D)) by (apply ty_fits_iff; assumption).
  destruct (admit_native_type (encode_native_type D)) as [U|] eqn:A.
  all: nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [norm_body IH z | norm_end]).
  all: try (unfold fits_word in *; lia). all: try nfinish.
  all: remember (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) as nf eqn:Enf.
  all: destruct D as [w1 s1 | id1 Us1 | U1 k1 | Fm1].
  all: try match goal with H : ty_fits (TValue _ _) |- _ => let H' := fresh "FT" in pose proof H as H'; cbn [ty_fits] in H'; decompose [and] H' end.
  all: try (exfalso; congruence).
  all: nrun. all: try (unfold fits_word, fits_size in *; cbn [List.length] in *; lia).
  all: subst nf. all: try nfinish. all: try nbuild.
Qed.
