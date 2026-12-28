(* Rounding and evaluation of a native floating cell. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Export NativeKernelFloatingFields.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.

(* The evaluator. *)
Lemma evaluator_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::Evaluator::constructor") [a]) M k (yields (V_evaluator F)) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; reflexivity. Qed.
#[export] Hint Resolve evaluator_spec : kernel_specs.

Lemma failed_spec : forall refuse p F M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  pure (kernel refuse (here "floating::Evaluator::failed") [RLoc p]) M k (yields (VBool false)) nothing.
Proof. intros refuse p F M k B A. this_place. enter. drive. leaf; reflexivity. Qed.
#[export] Hint Resolve failed_spec : kernel_specs.

Lemma rne_j_spec : forall refuse a b ka J ex M k,
  below k M -> gives M a (VInt ka J) -> gives M b (VBool ex) -> (0 <= J < 2 ^ 128)%Z ->
  pure (kernel refuse (here "floating::Evaluator::rne_j") [a; b]) M k
    (yields (VInt (KU 128) (FloatCell.rne_j J ex))) nothing.
Proof.
  intros refuse a b ka J ex M k B A1 A2 R. rewrite rne_j_bits.
  pose proof (Z.div_pos J 2 ltac:(lia) ltac:(lia)). assert (J / 2 < 2 ^ 127)%Z by (apply Z.div_lt_upper_bound; lia).
  numerals. destruct ex; enter; repeat bind; drive. all: leaf; model_side.
Qed.
#[export] Hint Resolve rne_j_spec : kernel_specs.

Lemma log2_cell_spec : forall refuse a b ka kb n e M k,
  below k M -> gives M a (VInt ka n) -> gives M b (VInt kb e) -> (0 <= n < 2 ^ 128)%Z -> (0 <= e <= 2 ^ 16)%Z ->
  pure (kernel refuse (here "floating::Evaluator::log2_cell") [a; b]) M k
    (yields (VInt (KI 64) (FloatCell.log2_cell n e))) nothing.
Proof.
  intros refuse a b ka kb n e M k B A1 A2 N E. pose proof (Z.log2_nonneg n).
  assert (Z.log2 n < 128)%Z by (destruct (Z.eq_dec n 0) as [->|]; [cbn; lia | apply Z.log2_lt_pow2; lia]).
  assert (0 <= n / 2 < 2 ^ 128)%Z by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  pose proof (Z.log2_nonneg (n / 2)).
  assert (Z.log2 (n / 2) < 128)%Z by (destruct (Z.eq_dec (n / 2) 0) as [->|]; [cbn; lia | apply Z.log2_lt_pow2; lia]).
  numerals. enter. repeat bind. drive. all: leaf; unfold FloatCell.log2_cell; model_side.
Qed.
#[export] Hint Resolve log2_cell_spec : kernel_specs.

Lemma round_cell_spec : forall refuse p a b c ka kb F n e s M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VInt ka n) -> gives M b (VInt kb e) ->
  gives M c (VBool s) -> fine (model F) (n, e, s) ->
  pure (kernel refuse (here "floating::Evaluator::round_cell") [RLoc p; a; b; c]) M k
    (yields (V_rounded (FloatCell.round_cell (model F) n e s))) nothing.
Proof.
  intros refuse p a b c ka kb F n e s M k B T A1 A2 A3 (N & E & Fn). cbn [fst snd] in *.
  pose proof (round_window (model F) n e N ltac:(lia) Fn) as [W1 W2].
  pose proof (Z.log2_nonneg n). pose proof (log2_cell_bounds n e ltac:(lia) ltac:(lia)). this_place.
  pose proof (pow2_pos (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) ltac:(lia)) as P.
  assert (Q1 : (0 <= n / 2 ^ (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) < 2 ^ 128)%Z).
  { split; [apply Z.div_pos; lia | eapply Z.lt_le_trans; [exact W2 | apply pow2_le; destruct F; cbn; lia]]. }
  assert (Q2 : (0 <= n mod 2 ^ (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) <= n)%Z).
  { split; [apply Z.mod_pos_bound | apply Z.mod_le]; lia. }
  destruct F, s; numbers; enter; drive.
  all: leaf; cbn [V_rounded]; unfold FloatCell.round_cell; cbv zeta; cbn [negb andb]; rne_facts; numeral_mods; model_side.
Qed.
#[export] Hint Resolve round_cell_spec : kernel_specs.

Lemma norm_spec : forall refuse p a b ka kb F n e M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VInt ka n) -> gives M b (VInt kb e) ->
  (0 < n < 2 ^ 128)%Z -> (0 <= e <= 2 ^ 16)%Z ->
  pure (kernel refuse (here "floating::Evaluator::norm") [RLoc p; a; b]) M k
    (yields (VPair (VInt (KU 128) (fst (FloatKernel.norm (model F) n e))) (VInt (KI 64) (snd (FloatKernel.norm (model F) n e)))))
    nothing.
Proof.
  intros refuse p a b ka kb F n e M k B T A1 A2 N E. this_place.
  pose proof (Z.log2_nonneg n). pose proof (Z.log2_spec n ltac:(lia)) as [S1 S2].
  assert (Z.log2 n < 128)%Z by (apply Z.log2_lt_pow2; lia).
  destruct (Z.ltb_spec n (2 ^ prec (model F))) as [Small|Big].
  - pose proof (norm_shift (model F) n e ltac:(destruct F; cbn; lia) ltac:(lia) ltac:(lia)) as (T1 & T2 & T3).
    destruct F; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.norm; model_side.
  - destruct F; numbers; powers; enter; drive.
    all: leaf; unfold FloatKernel.norm; model_side.
Qed.
#[export] Hint Resolve norm_spec : kernel_specs.

Lemma exact_cell_spec : forall refuse p a b ka kb F m z M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VInt ka m) -> gives M b (VInt kb z) ->
  (0 < m < 2 ^ 128)%Z -> (- 2 ^ 16 <= z <= 2 ^ 16)%Z ->
  pure (kernel refuse (here "floating::Evaluator::exact_cell") [RLoc p; a; b]) M k
    (yields (V_cell (FloatKernel.exact_cell (model F) m z))) nothing.
Proof.
  intros refuse p a b ka kb F m z M k B T A1 A2 N Z. this_place.
  destruct (Z.ltb_spec z 0) as [Neg|Pos].
  - pose proof (shift_bounds m (- z) ltac:(lia) ltac:(lia)) as (Q1 & Q2).
    destruct F; numbers; enter; drive.
    all: leaf; cbn [V_cell]; unfold FloatKernel.exact_cell; cell_side.
  - pose proof (norm_bounds (model F) m z ltac:(lia) ltac:(lia) ltac:(destruct F; cbn; lia)) as (Q1 & Q2).
    destruct F; numbers; enter; drive.
    all: leaf; cbn [V_cell]; unfold FloatKernel.exact_cell; cell_side.
Qed.
#[export] Hint Resolve exact_cell_spec : kernel_specs.

Lemma sticky_cell_spec : forall refuse a b c ka kb n z s M k,
  below k M -> gives M a (VInt ka n) -> gives M b (VInt kb z) -> gives M c (VBool s) ->
  (0 <= n < 2 ^ 128)%Z -> (- 2 ^ 16 <= z <= 2 ^ 16)%Z ->
  pure (kernel refuse (here "floating::Evaluator::sticky_cell") [a; b; c]) M k
    (yields (V_cell (FloatKernel.sticky_cell n z s))) nothing.
Proof.
  intros refuse a b c ka kb n z s M k B A1 A2 A3 N Z.
  destruct (Z.ltb_spec z 0) as [Neg|Pos].
  - pose proof (shift_bounds n (- z) ltac:(lia) ltac:(lia)) as (Q1 & Q2).
    numerals. destruct s; enter; repeat bind; drive.
    all: leaf; cbn [V_cell]; unfold FloatKernel.sticky_cell; cell_side.
  - numerals. destruct s; enter; repeat bind; drive.
    all: leaf; cbn [V_cell]; unfold FloatKernel.sticky_cell; cell_side.
Qed.
#[export] Hint Resolve sticky_cell_spec : kernel_specs.

Lemma finish_spec : forall refuse p a q F rs c M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) -> gives M q (V_cell c) -> fine (model F) c ->
  pure (kernel refuse (here "floating::Evaluator::finish") [RLoc p; a; q]) M k
    (yields (VInt (KU 64) (FloatKernel.finish (model F) rs c))) nothing.
Proof.
  intros refuse p a q F rs c M k B T A Q Hc. pose proof Hc as (N & E & Fn).
  destruct c as [[n e] s]. cbn [fst snd] in *. this_place.
  destruct q as [w|l|l]; cbn [gives] in Q; [subst w | | contradiction].
  all: destruct (FloatCell.round_cell (model F) n e s) as [[m g]|] eqn:R.
  all: try (destruct (round_shape (model F) n e s m g N ltac:(lia) Fn R) as [Hg Hm];
            pose proof (body_bound (model F) m g Hg Hm) as Bd).
  all: destruct F, rs; numbers; enter; repeat bind; drive.
  all: try (small_mods; rewrite Z.add_simpl_r; drive).
  all: leaf; unfold FloatKernel.finish; cbn [fst snd]; rewrite R; model_side.
Qed.
#[export] Hint Resolve finish_spec : kernel_specs.

(* The same for a cell built in place, given by its three members. *)
Lemma finish_members_spec : forall refuse p a q F rs n e s M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) ->
  gives M q (VObj C_Cell [(F_n, VInt (KU 128) n); (F_e, VInt (KI 64) e); (F_s, VBool s)]) ->
  fine (model F) (n, e, s) ->
  pure (kernel refuse (here "floating::Evaluator::finish") [RLoc p; a; q]) M k
    (yields (VInt (KU 64) (FloatKernel.finish (model F) rs (n, e, s)))) nothing.
Proof. intros. apply finish_spec; assumption. Qed.
#[export] Hint Resolve finish_members_spec : kernel_specs.
