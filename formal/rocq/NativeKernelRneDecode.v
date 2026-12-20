From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations
  NativeKernelHalfSpacing NativeKernelStickyBit NativeKernelRecursiveExits.
From CppL Require Import NativeKernelRneOrders NativeKernelPairReplay
  NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelRneExact FloatRound.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* Interpret the significand held by Qr before the source handles a
   carry or rejects overflow. Exponents are in units of the format. *)
Definition cell_gap f n e := Z.max 0 (FloatCell.log2_cell n e - prec f + 1).
Definition gap_shift f n e := cell_gap f n e - e.
Definition decode_qr f g q :=
  if q =? 2 ^ prec f then
    if gmax f <? g+1 then None else Some (2 ^ (prec f - 1),g+1)
  else if gmax f <? g then None else Some (q,g).
Definition in_units (p : Z * Z) := fst p * 2 ^ snd p.
Definition qr_units f g q := option_map in_units (decode_qr f g q).
Definition qr_value n k s := FloatCell.rne_j (n / 2 ^ k) (exact_half n k s).

Lemma gap_valid : forall f n e s, fine f (n,e,s) -> 0 <= gap_shift f n e < 128.
Proof.
  intros * [N [E H]]. cbn [fst snd] in *.
  exact (proj1 (round_window f n e N ltac:(lia) H)).
Qed.

Lemma qr_carry : forall f g q, q = 2 ^ prec f -> g+1 <= gmax f ->
  qr_units f g q = Some (2 ^ (prec f - 1) * 2 ^ (g+1)).
Proof.
  intros * -> G. unfold qr_units,decode_qr. rewrite Z.eqb_refl,(proj2 (Z.ltb_ge _ _) G).
  reflexivity.
Qed.

Lemma qr_plain : forall f g q, q <> 2 ^ prec f -> g <= gmax f ->
  qr_units f g q = Some (q * 2 ^ g).
Proof.
  intros * Q G. unfold qr_units,decode_qr. rewrite (proj2 (Z.eqb_neq _ _) Q),(proj2 (Z.ltb_ge _ _) G).
  reflexivity.
Qed.

Lemma qr_overflow : forall f g q, qr_units f g q = None <->
  gmax f < g + (if q =? 2 ^ prec f then 1 else 0).
Proof.
  intros *; unfold qr_units,decode_qr.
  destruct (q =? 2 ^ prec f); [destruct (Z.ltb_spec (gmax f) (g+1))|destruct (Z.ltb_spec (gmax f) g)];
    split; intros; try reflexivity; try discriminate;lia.
Qed.

Theorem decoded_significand : forall f n e s N D,
  0 < N -> 0 < D -> fine f (n,e,s) -> FloatCell.cell N D n e s ->
  qr_units f (cell_gap f n e) (qr_value n (gap_shift f n e) s) = round_pos f N D.
Proof.
  intros * Num Den [X [E H]] Cell. cbn [fst snd] in *. symmetry.
  exact (FloatCell.round_cell_correct f N D n e s Num Den ltac:(lia) ltac:(lia) H Cell).
Qed.
