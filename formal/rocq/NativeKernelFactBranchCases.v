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

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun NativeKernelFactBranch NativeKernelFactValidation NativeKernelFactRoot.

From CppL Require Import NativeKernelFactCases.

Definition simple_limit := Limits 64 16 16 16 16 16.
Definition less_than_one := native_of_prop
  (PEq (TInt 1 false) (Prim OLt 32 false [Lit 32 false 0; Lit 32 false 1]) (Lit 1 false 1)).
Definition strict_sum := FarkasSum [(2,1%Z)].
Definition single_row := [(fact_one, NERefl)].

Definition observed_decision fs k :=
  match run_linear_root (fact_policy false) [] None simple_limit less_than_one
      64 (State (source_locals fs k) 2) with
  | Some (Returned s ok) => Some (ok, memory s)
  | _ => None
  end.

Example checked_copy_refutes :
  observed_decision single_row strict_sum = Some (true, proof_storage single_row strict_sum).
Proof. vm_compute. reflexivity. Qed.

Example absent_hypothesis :
  let bad := [(fact_one, NEHyp 0)] in
  observed_decision bad strict_sum = Some (false, proof_storage bad strict_sum).
Proof. vm_compute. reflexivity. Qed.

Example empty_certificate :
  observed_decision single_row empty_sum = Some (false, proof_storage single_row empty_sum).
Proof. vm_compute. reflexivity. Qed.
