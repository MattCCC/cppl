(* Rounding and evaluation of a native floating cell. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelFloatingCells NativeKernelNumericResults.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.


Abbreviation round_id := (here "floating::Evaluator::round_cell") (only parsing).
Definition round_cell_body : helper round_id 4 := ltac:(capture_helper).

Lemma captured_round_cell : forall E p a b c,
  grouped_body round_cell_body (@among rv) E [RLoc p; a; b; c] =
    kernel_body E (kernel E) round_id [RLoc p; a; b; c].
Proof. intros. apply as_captured. reflexivity. Qed.

(* Both ways of evaluating the shift and the sticky-bit test.
   Neither operand needs an allocation. *)
Ltac drive_selected :=
  repeat (repeat (first [walk_order
                    | lazymatch goal with |- wp _ _ _ _ /\ _ => split | |- True => exact Logic.I end
                    | braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part | progress cbn [spent]];
                  try converts;
                  try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.

Theorem selected_round_cell : forall pick refuse p a b c ka kb F n e s M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VInt ka n) -> gives M b (VInt kb e) ->
  gives M c (VBool s) -> fine (model F) (n, e, s) ->
  pure (helper_call round_cell_body pick refuse [RLoc p; a; b; c]) M k
    (yields (V_rounded (FloatCell.round_cell (model F) n e s))) nothing.
Proof.
  intros pick refuse p a b c ka kb F n e s M k B T A1 A2 A3 (N & E & Fn). cbn [fst snd] in *.
  pose proof (round_window (model F) n e N ltac:(lia) Fn) as [W1 W2].
  pose proof (Z.log2_nonneg n). pose proof (log2_cell_bounds n e ltac:(lia) ltac:(lia)). this_place.
  pose proof (pow2_pos (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) ltac:(lia)) as P.
  assert (Q1 : (0 <= n / 2 ^ (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) < 2 ^ 128)%Z).
  { split; [apply Z.div_pos; lia | eapply Z.lt_le_trans; [exact W2 | apply pow2_le; destruct F; cbn; lia]]. }
  assert (Q2 : (0 <= n mod 2 ^ (Z.max 0 (FloatCell.log2_cell n e - prec (model F) + 1) - e) <= n)%Z).
  { split; [apply Z.mod_pos_bound | apply Z.mod_le]; lia. }
  destruct F, s; numbers; enter_helper; drive_selected.
  all: leaf; cbn [V_rounded]; unfold FloatCell.round_cell; cbv zeta; cbn [negb andb]; rne_facts; numeral_mods; model_side.
Qed.

Theorem round_orders_agree : forall pick E E' p a b c ka kb F n e s M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VInt ka n) -> gives M b (VInt kb e) ->
  gives M c (VBool s) -> fine (model F) (n, e, s) ->
  exists t u, ends (kernel E round_id [RLoc p; a; b; c]) (State M k)
      (Returned t (RVal (V_rounded (FloatCell.round_cell (model F) n e s)))) /\
    ends (helper_call round_cell_body pick E' [RLoc p; a; b; c]) (State M k)
      (Returned u (RVal (V_rounded (FloatCell.round_cell (model F) n e s)))) /\
    memory t = M /\ memory u = M.
Proof.
  intros pick E E' p a b c ka kb F n e s M k B T A1 A2 A3 H.
  destruct (round_cell_spec E p a b c ka kb F n e s M k B T A1 A2 A3 H)
    as [[t r|t err| |] [L Q]]; try contradiction; destruct Q as [X [_ R]]; [unfold yields in R; subst r|contradiction].
  destruct (selected_round_cell pick E' p a b c ka kb F n e s M k B T A1 A2 A3 H)
    as [[u v|u err| |] [D Q]]; try contradiction; destruct Q as [Y [_ V]]; [unfold yields in V; subst v|contradiction].
  exists t, u. auto.
Qed.
