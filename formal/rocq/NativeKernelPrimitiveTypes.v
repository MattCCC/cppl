(* Integer primitives outside the three operation classes, and type_of on every term. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelContext NativeKernelSizes.
From CppL Require Export NativeKernelPrimitiveCases.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Hint Resolve int_type_compares bool_type_compares : comparisons.
#[local] Hint Resolve describe_int_type_spec describe_bool_type_spec : kernel_specs.

Lemma type_of_individual : forall refuse jb o w s ts, impl_promise refuse jb -> native_term_size (NPrim o w s ts) <= jb ->
  classified o = false -> impl_case refuse (NPrim o w s ts).
Proof.
  intros refuse jb o w s ts IHt Hsize Group. unfold impl_promise in IHt. start_impl.
  destruct (admit_native_type (RawInt w s)) as [U|] eqn:A; [|crun; try too_deep; leave; errors].
  destruct (admitted_int _ _ _ A) as (bs & Sg & -> & Ok & Ee).
  run_primitive.
  Optimize Proof. Optimize Heap.
  all: check_argument.
Qed.

Lemma type_of_prim : forall refuse jb o w s ts, impl_promise refuse jb -> native_term_size (NPrim o w s ts) <= jb ->
  impl_case refuse (NPrim o w s ts).
Proof.
  intros refuse jb o w s ts H L. destruct (classified o) eqn:C.
  - exact (type_of_classified _ _ _ _ _ _ H L C).
  - exact (type_of_individual _ _ _ _ _ _ H L C).
Qed.

(* ------------------------------------------------------------------------ *)
(* type_of_impl for every term, and type_of.                                 *)

Section Typing.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

Lemma type_of_impl_below : forall refuse j, impl_promise refuse j.
Proof.
  intros refuse. induction j as [|j IH];
    intros t a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk Z; [lia|].
  assert (C : impl_case refuse t); [|exact (C a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk)].
  clear a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk. cbn [native_term_size] in Z.
  destruct t as [i | w s v | dd ts | o w s ts | D i ts | D ts | Fm bb | o T ts].
  - apply type_of_var.
  - apply type_of_literal.
  - apply (type_of_call _ j); [exact IH | lia].
  - apply (type_of_prim _ j); [exact IH | lia].
  - apply (type_of_projection _ j); [exact IH | lia].
  - apply (type_of_element _ j); [exact IH | lia].
  - eapply type_of_float_literal; eauto.
  - eapply type_of_float_prim with (jb := j); first [assumption | exact IH | cbn [native_term_size] in *; lia].
Qed.
Lemma type_of_impl_spec : forall refuse t, impl_case refuse t.
Proof. intros refuse t. unfold impl_case. intros. eapply (type_of_impl_below refuse (S (native_term_size t))); eauto. Qed.

Lemma type_of_impl_rule : forall refuse t a b c d l z ds r G L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds ->
  span_shows M b (map enc_ty (rev G)) -> fits_size (List.length G) -> every ty_fits G ->
  gives M c (enc_term t) -> fits_term t -> gives M d (enc_limits L) -> limits_fit L -> depth_kind l z ->
  pure (kernel refuse (context_function "type_of_impl" 0) [a; b; c; d; RVal (VInt l z)]) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
Proof. intros refuse t. exact (type_of_impl_spec refuse t). Qed.
#[local] Hint Resolve type_of_impl_rule : kernel_specs.

(* type_of: the locals are a span, or a vector the caller names. *)
Lemma type_of_spec : forall refuse a b c d ds r G t L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds -> span_shows M b (map enc_ty (rev G)) ->
  fits_size (List.length G) -> every ty_fits G -> gives M c (enc_term t) -> fits_term t ->
  gives M d (enc_limits L) -> limits_fit L ->
  pure (kernel refuse (context_function "type_of" 0) [a; b; c; d]) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
Proof.
  intros refuse a b c d ds r G t L M n B Ga Hds Gb HGl HG Gc Ht Gd HL.
  pose proof HL as HL'. destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6). numerals.
  enter. bind. apply (pure_span _ _ _ (map enc_ty (rev G))); [below_tac | eapply span_shows_extends; eauto |].
  intros sp f t0 before after MS M2 p2 n2 XS Fsp Lb B2 L2 X2 F2. repeat bind. shapes. known_members. numerals.
  crun. all: try (leave; errors). all: try (leave; left; eexists; split; [reflexivity | assumption]).
Qed.

(* The type checker as NativeKernelInterface states it. *)
Theorem type_of_refined : type_of_refines.
Proof.
  intros refuse a b c d ds G t L M n B (Hds & r & Ga) (Gl & HG & Sb) Gc Ht (HL & Gd).
  exact (type_of_spec refuse a b c d ds r G t L M n B Ga Hds Sb Gl HG Gc Ht Gd HL).
Qed.

End Typing.
