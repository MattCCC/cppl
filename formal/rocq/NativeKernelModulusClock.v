From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Definition mod_id := here "modulus" 0.
Definition low_id := here "lowest" 0.
Definition high_id := here "highest" 0.
Definition floor_id := here "Builder::floor_divide" 0.

(* Calling modulus on a reference does not create a temporary. This
   strengthens the monotone counter postcondition of modulus_spec. *)
Lemma modulus_read : forall E p w s M j,
  below j M -> fetch M p = Some (enc_int w s) -> machine_width w ->
  wp (kernel E mod_id [RLoc p])
    (fun t r => t = State M j /\ r = RVal (V_wide (modulus w)))
    (fun _ _ => False) (State M j).
Proof.
  intros E p w s M j B A W. pose proof (machine_powers w W) as P.
  unfold machine_width in W. unfold mod_id,modulus.
  enter. repeat bind. shapes. go. rewrite Z.mul_1_l. reflexivity.
Qed.

Theorem modulus_clock : forall E p w s M j,
  below j M -> fetch M p = Some (enc_int w s) -> machine_width w ->
  ends (kernel E mod_id [RLoc p]) (State M j)
    (Returned (State M j) (RVal (V_wide (modulus w)))).
Proof.
  intros * B A W. destruct (modulus_read E p w s M j B A W) as [o [End Post]].
  destruct o as [t r| | |];try contradiction. destruct Post as [-> ->]. exact End.
Qed.
