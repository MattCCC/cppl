(* The recursive budget is computed by inspecting the live evidence.
   Include every fact carried in a linear arithmetic step. *)
From Stdlib Require Import List Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxFrames
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelWalkInputs.
Import ListNotations.
Local Open Scope nat_scope.

Theorem proof_nodes_bound : forall e, native_evid_size e <= object_nodes (enc_evid e).
Proof.
  apply native_evid_ind'; intros;
    cbn [native_evid_size enc_evid enc_evid_node object_nodes box snd fold_right] in *; try lia.
  induction H as [|[p e] fs First _ Rest];
    cbn [object_nodes enc_evid enc_evid_node box map fold_right fst snd] in *; lia.
Qed.

Lemma live_evidence_bound : forall M r e, gives M r (enc_evid e) ->
  native_evid_size e <= argument_nodes M r.
Proof.
  intros M r e Read. rewrite (given_nodes _ _ _ Read). apply proof_nodes_bound.
Qed.
