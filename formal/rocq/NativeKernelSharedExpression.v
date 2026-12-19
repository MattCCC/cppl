(* A signed 128-bit constant borrowed through two references. Self
   subtraction uses one physical image and must subtract to zero on
   every successful return, even after an earlier storage exception. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelObjects NativeKernelLinearState NativeKernelCallerLifetime
  NativeKernelImageStorage NativeKernelExpressionScan NativeKernelExpressionExit
  NativeKernelSubtractDecision NativeKernelScannedSubtraction.
Import ListNotations.
Local Open Scope nat_scope.

Definition borrowed_constant := State [(0,Cell 1 (enc_expression [] (-7)))] 1.
Definition reference_at g := RLoc (Place 0 (Some g) []).
Definition signed_bytes := (249 :: List.repeat 255 15)%Z.
Definition shared_image (low : bool) := Image [if low then signed_bytes else rev signed_bytes] [].

Example one_image : forall E under low,
  scan_operands E low under (shared_image low) (memory borrowed_constant)
    (reference_at 1) (reference_at 1) = Some (([],(-7)%Z),([],(-7)%Z)).
Proof. intros E under [|]; reflexivity. Qed.

Example stale_second_reference : forall E under low,
  scan_operands E low under (shared_image low) (memory borrowed_constant)
    (reference_at 1) (reference_at 0) = None.
Proof. reflexivity. Qed.

Example duplicate_storage_refused : forall E under,
  scan_operands E true under (Image [signed_bytes;signed_bytes] []) (memory borrowed_constant)
    (reference_at 1) (reference_at 1) = None.
Proof. reflexivity. Qed.

Example truncated_constant : forall E under,
  scan_operands E true under (Image [firstn 15 signed_bytes] []) (memory borrowed_constant)
    (reference_at 1) (reference_at 1) = None.
Proof. reflexivity. Qed.

Example swapped_byte_order : forall E under,
  scan_operands E false under (shared_image true) (memory borrowed_constant)
    (reference_at 1) (reference_at 1) = None.
Proof. reflexivity. Qed.

Example distinct_cells_need_both : forall E under,
  let c := Cell 1 (enc_expression [] (-7)) in
  scan_operands E true under (shared_image true) [(1,c);(0,c)]
    (RLoc (Place 1 (Some 1) [])) (reference_at 1) = None.
Proof. reflexivity. Qed.

Theorem self_subtraction : forall E count,
  exists os t,
    attempts E (reference_at 1) (reference_at 1) borrowed_constant os t /\
    length os = count /\ memory t = memory borrowed_constant /\
    forall u v, In (Returned u (expression_success v)) os -> v = enc_expression [] 0.
Proof.
  intros E count.
  assert (Live : live borrowed_constant) by (split; [exact (Nat.lt_0_succ _)|exact I]).
  pose proof (one_image E (fun _ => KI 32) true) as Image.
  destruct (retries_exist count _ _ _ _ _ _ _ _ _ _ _ Live Image) as (os & t & Run & Size).
  destruct (retries_safe _ _ _ _ _ _ _ _ _ _ _ _ _ Live Image Run) as [Safe [Keep _]].
  exists os,t. split; [exact Run|]. split; [exact Size|]. split; [exact Keep|].
  intros u v Found. rewrite Forall_forall in Safe. specialize (Safe _ Found).
  destruct Safe as [[Payload _]|[err [Bad _]]]; [|discriminate Bad].
  injection Payload as ->. reflexivity.
Qed.
