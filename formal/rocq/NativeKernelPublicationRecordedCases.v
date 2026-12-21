(* A nonempty series with a published quantified proof. Its synthetic
   allocation history reuses and then releases a non-owner address.
   The final list of grants alone misses that reservation. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxRepresentation
  NativeKernelRepresentation NativeKernelMemoryImage NativeKernelPublicStack NativeKernelEncoding
  NativeKernelReleaseOrigin NativeKernelLifetimeCapture NativeKernelCaptureReplay
  NativeKernelPublicExecution NativeKernelSeriesCertificate NativeKernelSourceSeries
  NativeKernelPublicationCases NativeKernelPublicationRange NativeKernelPublicationSpace
  NativeKernelPublicationWindow KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

Definition request := quantified_request false.
Definition owners := stack_objects request (before request).
Definition indices := seq 0 (length (flat_map stored owners)).
Definition field_bytes f :=
  match f with
  | Scalar k z =>
      let n := match k with KI w | KU w => Z.to_nat (w / 8) | _ => 1 end in
      bytes_for true n z
  | Unavailable => []
  end.
Definition bytes := map field_bytes (flat_map (scalar_fields kernel_underlying) owners).
Definition grants := map (fun i => Obtain (Block (4096 * Z.of_nat (S i)) 4096)) indices.
Definition observed := Eval vm_compute in
  match public_entry request 256 (before request) with Some o => o | None => Undefined end.
Definition temp := Block 1048576 7.
Definition released i :=
  [Obtain temp; ReturnFrom (length grants) 1048576;
   Obtain temp; ReturnFrom i 1048576].
Definition captured i := LifetimeCapture request observed owners indices bytes grants (released i).
Definition record := captured (length grants+2).

Example successful_series :
  checked_inputs [record] (call_end record) (after_trace record) = true /\
  check_series [record] (call_end record) (after_trace record) 256 = true /\
  match observed with Returned _ r => verdict_of r = Publishes (enc_prop (goal request))
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

Example expired_grant :
  let bad := captured (length grants) in
  checked_inputs [bad] (call_end bad) (after_trace bad) = false.
Proof. vm_compute. reflexivity. Qed.

Example no_comparison :
  check_series [record] (call_end record) (after_trace record) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example transient_address_reserved :
  cover_end (observed_blocks record) = 1048583%Z /\
  first_header (reserved_range record) = 1048584%Z /\
  room_for_stacks (machine request) (reserved_range record) 1 0 = true /\
  (cover_end (blocks_at_event record 4) < 1048576)%Z.
Proof. vm_compute. repeat split. Qed.
