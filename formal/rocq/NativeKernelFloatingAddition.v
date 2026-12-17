(* Addition on finite floating operands, ordered by exponent. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Export NativeKernelFloatingCells.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.

Lemma kadd_ord_spec : forall refuse p a1 a2 a3 a4 a5 a6 a7 k3 k4 k6 k7 F z sa ma qa sb mb qb M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool z) -> gives M a2 (VBool sa) -> gives M a3 (VInt k3 ma) -> gives M a4 (VInt k4 qa) ->
  gives M a5 (VBool sb) -> gives M a6 (VInt k6 mb) -> gives M a7 (VInt k7 qb) ->
  FloatKernel.operand (model F) ma qa -> FloatKernel.operand (model F) mb qb -> (qb <= qa)%Z ->
  pure (kernel refuse (here "floating::Evaluator::kadd_ord") [RLoc p; a1; a2; a3; a4; a5; a6; a7]) M k
    (yields (VInt (KU 64) (FloatKernel.kadd_ord (model F) z sa ma qa sb mb qb))) nothing.
Proof.
  intros refuse p a1 a2 a3 a4 a5 a6 a7 k3 k4 k6 k7 F z sa ma qa sb mb qb M k B T A1 A2 A3 A4 A5 A6 A7
    (Ma & Qa & Na) (Mb & Qb & Nb) Q. this_place.
  pose proof (pow2_pos (qa - qb) ltac:(lia)) as P.
  destruct (Z.leb_spec (qa - qb) (prec (model F) + 2)) as [Near|Far].
  - pose proof (pow2_le (qa - qb) (prec (model F) + 2) ltac:(lia)) as P2.
    pose proof (pow2_le (prec (model F) + 2) 60 ltac:(destruct F; cbn; lia)) as P3.
    pose proof (pow2_le (prec (model F)) 60 ltac:(destruct F; cbn; lia)) as P4.
    assert (BX : (0 <= ma * 2 ^ (qa - qb) < 2 ^ 120)%Z) by (change (2 ^ 120)%Z with (2 ^ 60 * 2 ^ 60)%Z; nia).
    destruct F, sa, sb; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.kadd_ord; cbv zeta; cbn [FloatKernel.signed Bool.eqb]; finish_mods; model_side.
    all: same_args.
  - pose proof (prec_ge_2 (model F)). assert (0 < qa)%Z by lia. specialize (Na ltac:(lia)).
    destruct F, sa, sb; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.kadd_ord; cbv zeta; cbn [FloatKernel.signed Bool.eqb]; finish_mods; model_side.
    all: same_args.
Qed.
#[export] Hint Resolve kadd_ord_spec : kernel_specs.

Lemma kadd_fin_spec : forall refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (kernel refuse (here "floating::Evaluator::kadd_fin") [RLoc p; a1; a2; a3; a4; a5; a6]) M k
    (yields (VInt (KU 64) (FloatKernel.kadd_fin (model F) sx mx qx sy my qy))) nothing.
Proof.
  intros refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof Ox as (Mx & Qx & _). pose proof Oy as (My & Qy & _). this_place.
  destruct (Z.ltb_spec qx qy) as [L|L].
  - pose proof (kadd_ord_range F (sx && sy) sy my qy sx mx qx Oy Ox ltac:(lia)) as R.
    destruct F, sx, sy; cbn [andb] in R |- *; numbers; enter; drive.
    all: leaf; unfold FloatKernel.kadd_fin; model_side.
  - pose proof (kadd_ord_range F (sx && sy) sx mx qx sy my qy Ox Oy ltac:(lia)) as R.
    destruct F, sx, sy; cbn [andb] in R |- *; numbers; enter; drive.
    all: leaf; unfold FloatKernel.kadd_fin; model_side.
Qed.
#[export] Hint Resolve kadd_fin_spec : kernel_specs.
