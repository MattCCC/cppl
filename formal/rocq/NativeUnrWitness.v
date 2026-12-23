(* A mixed instruction/source path. The continuation starts at the
   captured calls, not the next native PC. This is a witness for the
   local rule; no existence of that host continuation follows. *)
From Stdlib Require Import List ZArith.
From CppL Require Import Syntax Checker Certificate NativeExecution NativeCxxValue
  NativeCxxMachine NativeCxxPlatform NativeCxxRepresentation NativeKernelObjects
  NativeKernelEncoding NativeKernelArgumentOwners NativeKernelPublicStack
  KernelEntry NativeObligations NativeUnrTarget NativeUnrLimits NativeUnrCheck
  NativeUnrArmGuard NativeUnrProbe.
Import ListNotations.
Local Open Scope nat_scope.

Definition result_object v := RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v).

Theorem probe_cut : forall c b p bs w us d v t es,
  low_byte_first c = true -> decode true b p = Some (limits c) ->
  execute_guard guard_text (octet b) (address b + offset p)%Z 0x21c = Some (bs,w,0x228%Z) ->
  In (DepthRead bs false) es ->
  probe c us d = Some (v,t) ->
  check_cut c es (Returned t (result_object v)).
Proof.
  intros * Little Read Guard Seen Hit.
  right. exists v,us,bs. split;[reflexivity|]. split;[exact Seen|].
  split;[exact (proj1 (fallthrough _ _ _ _ _ Little Read Guard))|exact (probe_sound _ _ _ _ _ Hit)].
Qed.

Definition test_limits := Limits 16 8 0 0 0 0.
Definition reflexivity_call z :=
  let P := PEq (TInt 8 false) (Lit 8 false 0) (Lit 8 false z) in
  Call plain_platform true 0 (State [] 0) [] None empty_context (native_of_prop P) NERefl
    test_limits (RVal (enc_context [] None)) (RVal (enc_of_prop P))
    (RVal (enc_evid NERefl)) (RVal (enc_limits test_limits)).
Definition sample := reflexivity_call 0.
Definition block := Region 64 32 (Some 1%nat)
  (fun a => if Z.eqb a 64 then Some 16%Z else if Z.eqb a 72 then Some 8%Z else Some 0%Z).
Definition pointer := Ref 0 1.
Definition load_trace := [DepthRead [8%Z;0%Z;0%Z;0%Z] false].

Lemma sample_input : exists im, represented (Check sample im).
Proof.
  assert (Image : exists im, check_caller sample im (before sample) = true).
  { apply caller_complete. split;[exact I|]. split.
    - apply laid_out_native. vm_compute. reflexivity.
    - cbn [stack_objects public_arguments]. repeat split; simpl; auto. }
  destruct Image as [im Image]. exists im. split;[exact Image|].
  split;[constructor|]. split;intro d;reflexivity.
Qed.

Lemma sample_steps : exists v t, probe sample [] 512 = Some (v,t) /\
  verdict_of (result_object v) = Publishes (enc_prop (goal sample)).
Proof. vm_compute. eexists. eexists. split; reflexivity. Qed.

Theorem possible_cut : exists im t r, represented (Check sample im) /\
  check_cut sample load_trace (Returned t r) /\ verdict_of r = Publishes (enc_prop (goal sample)).
Proof.
  destruct sample_input as [im Ready]. destruct sample_steps as (v & t & Hit & Pub).
  exists im,t,(result_object v). split;[exact Ready|]. split;[|exact Pub].
  apply (probe_cut sample block pointer [8%Z;0%Z;0%Z;0%Z] 8%Z [] 512);
    try reflexivity;[now left|exact Hit].
Qed.

Example false_reflexivity : probe (reflexivity_call 1) [] 512 = None.
Proof. vm_compute. reflexivity. Qed.

Example out_of_fuel : probe sample [] 0 = None.
Proof. vm_compute. reflexivity. Qed.
