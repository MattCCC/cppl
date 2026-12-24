(* Integer primitives outside the three operation classes, and type_of on every term. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelContext NativeKernelSizes
  NativeCxxOperands NativeCxxOrderedReads NativeKernelTypingFrame.
From CppL Require Export NativeKernelPrimitiveCases.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Hint Resolve int_type_compares bool_type_compares : comparisons.
#[local] Hint Resolve describe_int_type_spec describe_bool_type_spec : kernel_specs.

Lemma frame_type_of_individual : forall refuse order child jb o w s ts, typing_promise child jb -> native_term_size (NPrim o w s ts) <= jb ->
  classified o = false -> typing_case (typing_frame refuse order child) (NPrim o w s ts).
Proof.
  intros refuse order child jb o w s ts IHt Hsize Group. unfold typing_promise in IHt. start_impl.
  destruct (admit_native_type (RawInt w s)) as [U|] eqn:A; [|crun; try too_deep; leave; errors].
  destruct (admitted_int _ _ _ A) as (bs & Sg & -> & Ok & Ee).
  run_primitive.
  Optimize Proof. Optimize Heap.
  all: check_argument.
Qed.

Lemma type_of_individual : forall refuse jb o w s ts, impl_promise refuse jb -> native_term_size (NPrim o w s ts) <= jb ->
  classified o = false -> impl_case refuse (NPrim o w s ts).
Proof.
  intros refuse jb o w s ts IH Size Group. apply original_typing_case.
  eapply frame_type_of_individual; eauto.
Qed.

Lemma frame_type_of_prim : forall refuse order child jb o w s ts, typing_promise child jb -> native_term_size (NPrim o w s ts) <= jb ->
  typing_case (typing_frame refuse order child) (NPrim o w s ts).
Proof.
  intros refuse order child jb o w s ts H L. destruct (classified o) eqn:C.
  - exact (frame_type_of_classified _ order child _ _ _ _ _ H L C).
  - exact (frame_type_of_individual _ order child _ _ _ _ _ H L C).
Qed.

Lemma type_of_prim : forall refuse jb o w s ts, impl_promise refuse jb -> native_term_size (NPrim o w s ts) <= jb ->
  impl_case refuse (NPrim o w s ts).
Proof.
  intros refuse jb o w s ts IH Size. apply original_typing_case.
  eapply frame_type_of_prim; eauto.
Qed.

(* ------------------------------------------------------------------------ *)
(* type_of_impl for every term, and type_of.                                 *)

Section Typing.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

Lemma typing_step : forall E order child j,
  typing_promise child j -> forall t, native_term_size t <= j ->
  typing_case (typing_frame E order child) t.
Proof.
  intros E order child j IH t Z. cbn [native_term_size] in Z.
  destruct t as [i | w s v | dd ts | o w s ts | D i ts | D ts | Fm bb | o T ts].
  - apply frame_type_of_var.
  - apply frame_type_of_literal.
  - apply (frame_type_of_call _ _ _ j); [exact IH | lia].
  - apply (frame_type_of_prim _ _ _ j); [exact IH | lia].
  - apply (frame_type_of_projection _ _ _ j); [exact IH | lia].
  - apply (frame_type_of_element _ _ _ j); [exact IH | lia].
  - eapply frame_type_of_float_literal; eauto.
  - eapply frame_type_of_float_prim with (jb := j); first [assumption | exact IH | cbn [native_term_size] in *; lia].
Qed.

Lemma typing_below : forall E pick h, typing_promise (typing_frames E pick h) h.
Proof.
  intros E pick h. induction h as [|j IH];
    intros t a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk Z; [lia|].
  exact (typing_step E (Some pick) _ j IH t ltac:(lia)
    a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk).
Qed.

Lemma type_of_impl_below : forall refuse j, impl_promise refuse j.
Proof.
  intros refuse. induction j as [|j IH];
    intros t a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk Z; [lia|].
  assert (C : impl_case refuse t); [|exact (C a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk)].
  apply original_typing_case. exact (typing_step refuse None _ j IH t ltac:(lia)).
Qed.
Lemma type_of_impl_spec : forall refuse t, impl_case refuse t.
Proof. intros refuse t. unfold impl_case, typing_case. intros. eapply (type_of_impl_below refuse (S (native_term_size t))); eauto. Qed.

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
  (* The handler of std::bad_variant_access lets the failure of a request for storage pass. *)
  all: uncaught_storage; leave; first [assumption | reflexivity].
Qed.

(* The type checker as NativeKernelInterface states it. *)
Theorem type_of_refined : type_of_refines.
Proof.
  intros refuse a b c d ds G t L M n B (Hds & r & Ga) (Gl & HG & Sb) Gc Ht (HL & Gd).
  exact (type_of_spec refuse a b c d ds r G t L M n B Ga Hds Sb Gl HG Gc Ht Gd HL).
Qed.

End Typing.
