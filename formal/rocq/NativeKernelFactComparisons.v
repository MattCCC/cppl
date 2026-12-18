From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun NativeKernelFactBranch NativeKernelFactValidation NativeKernelFactRoot NativeKernelFactBranchCases.

From CppL Require Import NativeKernelFactCases KernelEntry.

(* Compare the projection with the captured public entry on four live
   argument cells. Both runs must return normally, with the caller
   storage restored, even when the certificate is rejected. *)
Definition caller_cells fs k L :=
  [(0, Cell 0 (enc_context [] None)); (1, Cell 0 (enc_prop less_than_one));
   (2, Cell 0 (enc_evid (NELin fs k))); (3, Cell 0 (enc_limits L))].

Definition public_decision fs k L :=
  match kernel (fact_policy false) entry_point
      [RLoc (at_cell 0); RLoc (at_cell 1); RLoc (at_cell 2); RLoc (at_cell 3)]
      64 (State (caller_cells fs k L) 4) with
  | Some (Returned s r) => Some (verdict_of r, memory s)
  | _ => None
  end.

Definition both_decisions fs k L (ok : bool) :=
  public_decision fs k L =
    Some ((if ok then Publishes (enc_prop less_than_one) else Refuses), caller_cells fs k L) /\
  match run_linear_root (fact_policy false) [] None L less_than_one
      64 (State (source_locals fs k) 2) with
  | Some (Returned s result) => result = ok /\ memory s = proof_storage fs k
  | _ => False
  end.

Example first_row_accepted : both_decisions single_row strict_sum simple_limit true.
Proof. vm_compute. repeat split. Qed.

Example refused_missing_premise :
  both_decisions [(fact_one, NEHyp 0)] strict_sum simple_limit false.
Proof. vm_compute. repeat split. Qed.

Example two_checked_rows :
  both_decisions [(fact_one, NERefl); (fact_one, NERefl)]
    (FarkasSum [(4,1%Z)]) simple_limit true.
Proof. vm_compute. repeat split. Qed.

Example refused_second_proof :
  both_decisions [(fact_one, NERefl); (fact_one, NEHyp 0)]
    (FarkasSum [(4,1%Z)]) simple_limit false.
Proof. vm_compute. repeat split. Qed.

Example refused_second_row :
  both_decisions [(fact_one, NERefl); (NFalse, NERefl)]
    strict_sum simple_limit false.
Proof. vm_compute. repeat split. Qed.

Example refused_bad_sum : both_decisions single_row empty_sum simple_limit false.
Proof. vm_compute. repeat split. Qed.

Example refused_fact_limit :
  both_decisions single_row strict_sum (Limits 64 16 16 16 0 16) false.
Proof. vm_compute. repeat split. Qed.

Example refused_at_child_depth :
  both_decisions single_row strict_sum (Limits 64 0 16 16 16 16) false.
Proof. vm_compute. repeat split. Qed.

Example no_fact_slots :
  both_decisions [] (FarkasSum [(0,1%Z)]) simple_limit true.
Proof. vm_compute. repeat split. Qed.
