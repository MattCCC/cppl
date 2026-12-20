(* Dispatch on the live operation, type and operand count before
   the operand vector is moved. Comparisons with invalid widths or
   arities continue through the captured error paths. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelObjectMatch NativeKernelPrimitive NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition binary_candidate (M : heap) a b p :=
  match argument_value M a, argument_value M b, lookup p M with
  | Some (VEnum op_tag op_code),
    Some (VObj type_tag [(width_tag,VInt (KU 16) w);(sign_tag,VEnum s_tag s)]),
    Some (Cell _ (VVec (RClass el) [_;_])) =>
      if Pos.eqb op_tag E_PrimOp && Pos.eqb type_tag C_IntType &&
         Pos.eqb width_tag F_width && Pos.eqb sign_tag F_signedness &&
         Pos.eqb s_tag E_Signedness && Pos.eqb el C_Term &&
         int_ty_ok (Z.to_nat w) (Z.eqb s 0)
      then op_of (Z.to_nat op_code) else None
  | _,_,_ => None
  end.

Lemma given_argument : forall M r v, gives M r v -> argument_value M r = Some v.
Proof. intros M [w|p|p] v H; cbn [gives argument_value] in *; congruence || contradiction. Qed.

Theorem candidate_exact : forall M a b o w s p g ts,
  gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  gives M b (enc_int w (sign_number s)) ->
  lookup p M = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  binary_candidate M a b p =
    if int_ty_ok w s && (Nat.eqb (List.length ts) 2) then Some o else None.
Proof.
  intros * A B Store. unfold binary_candidate.
  rewrite (given_argument _ _ _ A), (given_argument _ _ _ B), Store.
  destruct ts as [|x [|y [|z ts]]]; cbn [map List.length enc_int Nat.eqb];
    try (rewrite andb_false_r; reflexivity).
  rewrite !Pos.eqb_refl, !Nat2Z.id, op_of_number, (andb_true_r (int_ty_ok w s)).
  destruct s; reflexivity.
Qed.

Definition binary_selected (active : op -> bool) M a b p :=
  match binary_candidate M a b p with Some o => active o | None => false end.

Definition binary_dispatch (active : op -> bool) (selected fallback : dispatch) : dispatch :=
  fun E i args =>
  match args with
  | [a;b;RMove (Place p None []);d;e] => fun depth s =>
      if Pos.eqb i int_normal_id && binary_selected active (memory s) a b p
      then selected E i args depth s else fallback E i args depth s
  | _ => fallback E i args
  end.

Theorem select_binary : forall active selected fallback,
  integer_dispatch_ok fallback ->
  (forall o w s x y, int_ty_ok w s = true -> active o = true ->
    primitive_contract o w s [x;y] selected) ->
  integer_dispatch_ok (binary_dispatch active selected fallback).
Proof.
  intros active selected fallback Ordinary Chosen E a b d o w s ts L steps g p q N n
    B A T Limits W Size Fits Ne Store Count Range after.
  assert (Pick : binary_selected active N a b p =
    (int_ty_ok w s && (Nat.eqb (List.length ts) 2) && active o)).
  { unfold binary_selected. rewrite (candidate_exact _ _ _ _ _ _ _ _ _ A T Store).
    destruct (_ && _); reflexivity. }
  destruct (binary_selected active N a b p) eqn:Decision.
  - symmetry in Pick. rewrite !andb_true_iff, Nat.eqb_eq in Pick.
    destruct Pick as [[Ok Len] Tag]. destruct ts as [|x [|y [|z ts]]]; try discriminate.
    destruct (Chosen _ _ _ x y Ok Tag E a b d L steps g p q N n
      B A T Limits W Size Fits Ne Store Count Range) as (result & (j & End) & Post).
    exists result. split; [|exact Post]. exists j. intros k Large.
    cbn [binary_dispatch at_cell memory]. rewrite Decision. exact (End k Large).
  - destruct (Ordinary E a b d o w s ts L steps g p q N n
      B A T Limits W Size Fits Ne Store Count Range) as (result & (j & End) & Post).
    exists result. split; [|exact Post]. exists j. intros k Large.
    cbn [binary_dispatch at_cell memory]. rewrite Decision. exact (End k Large).
Qed.

Definition comparison (o : op) :=
  match o with OLt | OGt | OLe | OGe => true | _ => false end.

Lemma comparison_ops : forall o,
  comparison o = true <-> In o [OLt; OGt; OLe; OGe].
Proof. destruct o; cbn [comparison In]; intuition congruence. Qed.

Definition choose_comparisons pick :=
  binary_dispatch comparison (indexed_dispatch pick) kernel.

Theorem comparisons_ok : forall pick, integer_dispatch_ok (choose_comparisons pick).
Proof.
  intros pick. apply select_binary; [exact normalize_primitive_refines_proof|].
  intros o w s x y Ok Test. exact (selected_comparisons pick o w s x y Ok (proj1 (comparison_ops _) Test)).
Qed.
