(* Native operations on finite floating operands. *)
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

(* The operations on operands, from FloatKernel.v. *)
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

Lemma kmul_fin_spec : forall refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (kernel refuse (here "floating::Evaluator::kmul_fin") [RLoc p; a1; a2; a3; a4; a5; a6]) M k
    (yields (VInt (KU 64) (FloatKernel.kmul_fin (model F) sx mx qx sy my qy))) nothing.
Proof.
  intros refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof (kmul_fin_range F sx mx qx sy my qy Ox Oy) as R. destruct Ox as (Mx & Qx & _), Oy as (My & Qy & _).
  this_place. pose proof (pow2_le (prec (model F)) 60 ltac:(destruct F; cbn; lia)) as P4.
  assert (BX : (0 < mx * my < 2 ^ 120)%Z) by (change (2 ^ 120)%Z with (2 ^ 60 * 2 ^ 60)%Z; nia).
  destruct F, sx, sy; numbers; powers; enter; drive.
  all: leaf; unfold FloatKernel.kmul_fin in *; cbn [xorb] in *; finish_mods; model_side.
Qed.
#[export] Hint Resolve kmul_fin_spec : kernel_specs.

Lemma kdiv_fin_spec : forall refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (kernel refuse (here "floating::Evaluator::kdiv_fin") [RLoc p; a1; a2; a3; a4; a5; a6]) M k
    (yields (VInt (KU 64) (FloatKernel.kdiv_fin (model F) sx mx qx sy my qy))) only_allocation.
Proof.
  intros refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof (kdiv_fin_range F sx mx qx sy my qy Ox Oy) as R.
  pose proof Ox as (Mx & Qx & _). pose proof Oy as (My & Qy & _).
  pose proof (quotient_wide (model F) mx my ltac:(lia) ltac:(lia)) as Wq.
  pose proof (FloatKernel.kdiv_width (model F) mx my ltac:(lia) ltac:(lia)) as [W1 W2].
  pose proof (Z.log2_nonneg mx). pose proof (Z.log2_nonneg my).
  assert (Lx : (Z.log2 mx < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  assert (Ly : (Z.log2 my < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  pose proof (pow2_pos (prec (model F) + 1 + Z.log2 my - Z.log2 mx) ltac:(lia)).
  pose proof (Z.div_pos (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)).
  pose proof (Z.mod_pos_bound (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(lia)).
  pose proof (Z.quot_div_nonneg (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)) as Dq.
  pose proof (Z.rem_mod_nonneg (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)) as Dr.
  pose proof (Z.div_mul mx (2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) ltac:(lia)).
  pose proof (pow2_le (2 * prec (model F) + 1) 120 ltac:(destruct F; cbn; lia)) as P4.
  this_place. destruct F, sx, sy; numbers; powers; enter; drive.
  all: leaf; unfold FloatKernel.kdiv_fin; cbv zeta; rewrite ?Dq, ?Dr; cbn [xorb]; finish_mods; model_side.
Qed.
#[export] Hint Resolve kdiv_fin_spec : kernel_specs.

Lemma evaluator_kof_int_spec : forall refuse p a F z M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse (here "floating::Evaluator::kof_int") [RLoc p; a]) M k
    (yields (VInt (KU 64) (FloatKernel.kof_int (model F) z))) nothing.
Proof.
  intros refuse p a F z M k B T A R. this_place. pose proof (kof_int_range F z R) as Rk. unfold fits_wide in R.
  destruct (Z.ltb_spec z 0) as [Neg|Pos].
  - pose proof (Z.mod_unique z (2 ^ 128) (-1) (z + 2 ^ 128) ltac:(lia) ltac:(lia)) as Zm.
    destruct F; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.kof_int; finish_mods; model_side; same_args.
  - destruct F; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.kof_int; finish_mods; model_side; same_args.
Qed.
#[export] Hint Resolve evaluator_kof_int_spec : kernel_specs.

Lemma kconvert_fin_spec : forall refuse p a1 a2 a3 a4 k3 k4 F G s m q M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a1 (V_fmt G) ->
  gives M a2 (VBool s) -> gives M a3 (VInt k3 m) -> gives M a4 (VInt k4 q) ->
  FloatKernel.operand (model G) m q ->
  pure (kernel refuse (here "floating::Evaluator::kconvert_fin") [RLoc p; a1; a2; a3; a4]) M k
    (yields (VInt (KU 64) (FloatKernel.kconvert_fin (model G) (model F) s m q))) nothing.
Proof.
  intros refuse p a1 a2 a3 a4 k3 k4 F G s m q M k B T A1 A2 A3 A4 O. this_place.
  pose proof (kconvert_fin_range G F s m q O) as R. destruct O as (Hm & Hq & _).
  destruct F, G; numbers; powers; enter; drive.
  all: leaf; unfold FloatKernel.kconvert_fin; finish_mods; model_side.
Qed.
#[export] Hint Resolve kconvert_fin_spec : kernel_specs.

Lemma checked_spec : forall refuse a b kb F r M k,
  below k M -> gives M a (V_evaluator F) -> gives M b (VInt kb r) -> (0 <= r < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::checked") [a; b]) M k (yields (V_result r)) nothing.
Proof. intros refuse a b kb F r M k B A1 A2 R. numerals. enter. repeat bind. drive. leaf; reflexivity. Qed.
#[export] Hint Resolve checked_spec : kernel_specs.

Lemma key_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::key") [a; b]) M k (yields (V_wide (FloatKernel.key (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X.
  pose proof (Z.mod_pos_bound x (FloatEncode.span (model F)) ltac:(apply FloatEncode.span_pos)).
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.key; model_side; cbn [FloatKernel.signed]; reflexivity.
Qed.
#[export] Hint Resolve key_spec : kernel_specs.
