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
Import ListNotations.
Local Open Scope Z_scope.

Inductive field_snapshot :=
| StoredFields (v : list Z * list Z * list Z)
| ErrorField (bs : list Z).

Definition observe_fields s dst event :=
  match event with
  | ResultStored _ out => StoredFields (value_bytes out dst)
  | OverflowEdge _ v => ErrorField (octets 16 (view (mem v)) (s+16))
  end.

Definition recover_fields snapshot :=
  match snapshot with
  | StoredFields ((_,bs),_) => signed_value 128 (spelled bs)
  | ErrorField bs => let z := signed_value 128 (spelled bs) in
                        if z <? 0 then z+2^128 else z-2^128
  end.

Theorem fields_decode : forall s dst event,
  recover_fields (observe_fields s dst event) = decoded_difference s dst event.
Proof. intros s dst []; reflexivity. Qed.

Theorem fields_injective : forall s a e d t b f z,
  recorded_difference s a e d -> recorded_difference t b f z ->
  observe_fields s a e = observe_fields t b f -> d = z.
Proof.
  intros * E F Same. rewrite <- (recorded_exact _ _ _ _ E),<- (recorded_exact _ _ _ _ F),
    <- !fields_decode,Same. reflexivity.
Qed.

Theorem fields_relocated : forall s a e t b f d,
  recorded_difference s a e d -> recorded_difference t b f d ->
  observe_fields s a e = observe_fields t b f.
Proof.
  intros s a [pc v|pc out] t b [ip w|ip res] d E F;
    pose proof (recorded_value _ _ _ _ E) as [_ [A B]];
    pose proof (recorded_value _ _ _ _ F) as [_ [C D]]; try congruence.
  - exact (f_equal ErrorField (equal_signed128 _ _ _ B D)).
  - exact (f_equal StoredFields (same_return_bytes _ _ _ _ _ _ B D)).
Qed.

Theorem fields_complete : forall s a e d t b f z,
  recorded_difference s a e d -> recorded_difference t b f z ->
  (observe_fields s a e = observe_fields t b f <-> d = z).
Proof.
  intros * E F. split;[exact (fields_injective _ _ _ _ _ _ _ _ E F)|].
  intros ->. exact (fields_relocated _ _ _ _ _ _ _ E F).
Qed.

Theorem fields_recover_recorded : forall s a e d, recorded_difference s a e d ->
  recover_fields (observe_fields s a e) = d.
Proof. intros. rewrite fields_decode. now apply recorded_exact. Qed.
