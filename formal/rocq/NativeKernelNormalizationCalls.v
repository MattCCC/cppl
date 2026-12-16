(* normalize_impl of kernel/src/context.cpp: calls. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute NativeKernelNormalizationLeaves NativeKernelNormalizationNodes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

#[local] Hint Extern 1 (fits_size (List.length (map _ _))) => rewrite length_map; assumption : kernel_specs.

Lemma norm_call : forall refuse j d ts, norm_promise refuse j -> norm_below refuse (S j) (Call d ts).
Proof.
  intros refuse j d ts IH. start_norm.
  destruct (definition_of ds d) as [[di dn dps dR dbody]|] eqn:Df.
  1: pose proof (definition_of_fits _ _ _ Hds Df) as (Fi & Fn & Fp & Fps & FR & Fbd);
     cbn [def_id def_name def_parameters def_result def_body] in *; numerals.
  all: nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [norm_body IH z | norm_end]).
  all: try (unfold fits_word, fits_size in *; cbn [List.length] in *; lia). all: try nfinish.
  all: try (ncall IH; next_depth z; nrun).
  all: try (unfold fits_word in *; lia). all: try nfinish.
  all: try (nleave; left; cbv beta;
    match goal with HT : term_fits ?T /\ ?T = _ |- exists u, RVal _ = RVal _ /\ _ =>
      exists T; split; [reflexivity | split; [apply HT | destruct HT as [_ ->]; norm_unfold; cbn [norm];
        repeat match goal with H : term_fits ?x /\ ?x = _ |- _ => destruct H as [_ ->] end;
        unfold signature_of, body_of; rewrite Df; cbn [option_map def_parameters def_result def_body];
        replace (Nat.eqb (List.length dps) (List.length ts)) with true
          by (symmetry; apply Nat.eqb_eq; rewrite ?length_map in *; lia); reflexivity]] end).
 
Qed.
