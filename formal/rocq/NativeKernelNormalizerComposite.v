(* The induction promise is for the preceding level. Normalizing a
   call covers both its arguments and its substituted definition. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelNormalizationNodes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

#[local] Hint Extern 1 (fits_size (List.length (map _ _))) =>
  rewrite length_map; assumption : kernel_specs.

Section Composite.
Variables (E : platform) (child : normalizer) (ints floats : dispatch).

Lemma normalize_invocation : forall j d ts, normalizes_below E child j ->
  normalizer_at E (normalizer_step E child ints floats) (S j) (Call d ts).
Proof.
  intros j d ts IH. begin_normalizer.
  destruct (definition_of ds d) as [[di dn dps dR dbody]|] eqn:Df.
  1: pose proof (definition_of_fits _ _ _ Hds Df) as (Fi & Fn & Fp & Fps & FR & Fbd);
     cbn [def_id def_name def_parameters def_result def_body] in *; numerals.
  all: nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [normalizer_loop IH z | norm_end]).
  all: try (unfold fits_word, fits_size in *; cbn [List.length] in *; lia). all: try nfinish.
  all: try (enter_child IH; next_depth z; nrun).
  all: try (unfold fits_word in *; lia). all: try nfinish.
  all: try (nleave; left; cbv beta;
    match goal with HT : term_fits ?T /\ ?T = _ |- exists u, RVal _ = RVal _ /\ _ =>
      exists T; split; [reflexivity | split; [apply HT | destruct HT as [_ ->]; norm_unfold; cbn [norm];
        repeat match goal with H : term_fits ?x /\ ?x = _ |- _ => destruct H as [_ ->] end;
        unfold signature_of, body_of; rewrite Df; cbn [option_map def_parameters def_result def_body];
        replace (Nat.eqb (List.length dps) (List.length ts)) with true
          by (symmetry; apply Nat.eqb_eq; rewrite ?length_map in *; lia); reflexivity]] end).
Qed.

Ltac routed_observation D IH ds L z q :=
  let nf := fresh "nf" in
  assert (FD : fits_type (encode_native_type D)) by (apply ty_fits_iff; assumption);
  destruct (admit_native_type (encode_native_type D)) as [U|] eqn:A;
  nrun; try nfinish;
  try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q;
    [normalizer_loop IH z | norm_end]);
  remember (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) as nf eqn:Enf;
  destruct D as [w1 s1 | id1 Us1 | U1 k1 | Fm1];
  try match goal with H : ty_fits (TValue _ _) |- _ =>
    let H' := fresh "FT" in pose proof H as H'; cbn [ty_fits] in H'; decompose [and] H' end;
  try (exfalso; congruence);
  nrun; try (unfold fits_word, fits_size in *; cbn [List.length] in *; lia);
  subst nf; try nfinish; try nbuild.

Lemma normalize_projection : forall j D i u, normalizes_below E child j ->
  normalizer_at E (normalizer_step E child ints floats) (S j) (Proj D i u).
Proof. intros j D i u IH. begin_normalizer. routed_observation D IH ds L z q. Qed.

Lemma normalize_element : forall j D u x, normalizes_below E child j ->
  normalizer_at E (normalizer_step E child ints floats) (S j) (Elem D u x).
Proof. intros j D u x IH. begin_normalizer. routed_observation D IH ds L z q. Qed.

End Composite.

Theorem normalize_layer : forall E child ints floats j, integer_dispatch_ok ints -> float_dispatch_ok floats ->
  normalizes_below E child j -> normalizes_below E (normalizer_step E child (at_primitive_entry ints) (at_primitive_entry floats)) (S j).
Proof.
  intros E child ints floats j Integers Floats Children t.
  destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | F bb | o T ts].
  - exact (normalize_variable E child (at_primitive_entry ints) (at_primitive_entry floats) j i).
  - exact (normalize_literal E child (at_primitive_entry ints) (at_primitive_entry floats) j w s v).
  - exact (normalize_invocation E child (at_primitive_entry ints) (at_primitive_entry floats) j d ts Children).
  - exact (normalize_integer E child ints (at_primitive_entry floats) Integers j o w s ts Children).
  - exact (normalize_projection E child (at_primitive_entry ints) (at_primitive_entry floats) j D i u Children).
  - exact (normalize_element E child (at_primitive_entry ints) (at_primitive_entry floats) j D u x Children).
  - exact (normalize_bits E child (at_primitive_entry ints) (at_primitive_entry floats) j F bb).
  - exact (normalize_float E child (at_primitive_entry ints) floats Floats j o T ts Children).
Qed.
