From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvRecorded.
From CppL Require Import NativeKernelSysvEndpoints.
From CppL Require Import NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical.
From CppL Require Import NativeKernelSysvInverse.
From CppL Require Import NativeKernelSysvOctets.
Import ListNotations.
Local Open Scope Z_scope.

Definition field_shape f :=
  match f with
  | StoredFields ((root,bs),tag) => root = digits 8 0 /\ bytes128 bs /\ tag = [1]
  | ErrorField bs => bytes128 bs /\ read128 bs <> 0
  end.

Theorem stored_shape : forall bs, bytes128 bs ->
  snapshot_valid (StoredFields (digits 8 0,bs,[1])) = true.
Proof.
  intros bs B. apply snapshot_test.
  change (difference_fits (read128 bs) /\
    encode_snapshot (read128 bs) = StoredFields (digits 8 0,bs,[1])).
  pose proof (read128_fits _ B) as F. split.
  - unfold fits_i128 in F. unfold difference_fits. lia.
  - unfold encode_snapshot. rewrite (proj2 (fits_i128_exact _) F),(read128_encode _ B). reflexivity.
Qed.

Theorem error_shape : forall bs, bytes128 bs -> read128 bs <> 0 ->
  snapshot_valid (ErrorField bs) = true.
Proof.
  intros bs B Nonzero. apply snapshot_test.
  pose proof (read128_fits _ B) as F. unfold fits_i128 in F.
  cbn [recover_fields]. fold (read128 bs).
  destruct (Z.ltb_spec (read128 bs) 0).
  - split;[unfold difference_fits;lia|]. unfold encode_snapshot.
    assert (High : above_i128 (read128 bs + 2^128)) by (unfold above_i128;lia).
    rewrite (proj2 (outside_i128 _) (or_intror High)),payload_advance,(read128_encode _ B). reflexivity.
  - split;[unfold difference_fits;lia|]. unfold encode_snapshot.
    assert (Low : below_i128 (read128 bs - 2^128)) by (unfold below_i128;lia).
    rewrite (proj2 (outside_i128 _) (or_introl Low)),payload_retreat,(read128_encode _ B). reflexivity.
Qed.

Theorem valid_shape : forall f, snapshot_valid f = true -> field_shape f.
Proof.
  intros f H. apply snapshot_test in H as [F Same].
  assert (Len : forall d, bytes128 (digits 16 d)).
  { intros. split;[apply digits_bytes|apply digits_length]. }
  destruct f as [[[root bs] tag]|bs].
  - unfold encode_snapshot in Same. destruct (in_kind _ _) in Same;[|discriminate].
    change (root = digits 8 0 /\ bytes128 bs /\ tag = [1]).
    match type of Same with StoredFields ((_,digits _ ?payload),_) = _ =>
      pose proof (Len payload) as K end.
    split;[congruence|]. split; congruence.
  - assert (B : bytes128 bs).
    { unfold encode_snapshot in Same. destruct (in_kind _ _) in Same;[discriminate|].
      injection Same as Eq. rewrite <- Eq. apply Len. }
    split;[exact B|]. intro Zero. cbn [recover_fields] in F. fold (read128 bs) in F.
    rewrite Zero in F. change (difference_fits (- (2^128))) in F. unfold difference_fits in F. lia.
Qed.

Theorem snapshot_shape_exact : forall f, snapshot_valid f = true <-> field_shape f.
Proof.
  intros f. split;[apply valid_shape|].
  destruct f as [[[root bs] tag]|bs].
  - intros [-> [B ->]]. now apply stored_shape.
  - intros [B NZ]. now apply error_shape.
Qed.
