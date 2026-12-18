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


From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks.

From CppL Require Import NativeKernelCallerStorage NativeKernelFactLoop.

From CppL Require Import NativeKernelCallerSteps.

From CppL Require Import NativeKernelCallerLoop NativeKernelFactBranch.

From CppL Require Import NativeKernelCallerFinish.

From CppL Require Import NativeKernelCallerScope NativeKernelFactRoot
  NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace
  NativeKernelValidation NativeKernelRepresentation NativeKernelRefutes
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelFrameBufferPublication.

From CppL Require Import NativeKernelCheckRefinement NativeKernelPublicExecution NativeKernelDepth.

From CppL Require Import NativeKernelCallerEntry.

From CppL Require Import NativeKernelContainerCases NativeKernelCallerPublic NativeKernelFactCases NativeKernelFactBranchCases.

(* The caller has no cell zero. Both references are into live
   vectors with nonzero generations. The other two arguments need
   materialization and the unused cells must remain untouched. *)
Definition scattered fs k :=
  [(23, Cell 6 (VVec (RClass C_ProofTerm) [enc_evid NERefl; enc_evid (NELin fs k)]));
   (9, Cell 4 (VSize 123));
   (16, Cell 3 (VVec (RClass C_Proposition) [enc_prop less_than_one]))].

Definition compare_linear E a b c d M n goal (ok : bool) :=
  let initial := State M n in
  match kernel E entry_point [a;b;c;d] 64 initial,
        linear_arguments E a b c d 64 initial with
  | Some (Returned s result), Some (Returned t bit) =>
      verdict_of result = (if ok then Publishes (enc_prop goal) else Refuses) /\
      bit = ok /\ memory s = M /\ memory t = M /\ n <= next s /\ n <= next t
  | _, _ => False
  end.

Definition scattered_result fs k L ok :=
  compare_linear (fact_policy false) (RVal (enc_context [] None))
    (RMove (Place 16 (Some 3) [PIdx 0])) (RLoc (Place 23 (Some 6) [PIdx 1]))
    (RVal (enc_limits L)) (scattered fs k) 37 less_than_one ok.

Example scattered_success : scattered_result single_row strict_sum simple_limit true.
Proof. vm_compute. repeat split; lia. Qed.

Example scattered_empty : scattered_result [] (FarkasSum [(0,1%Z)]) simple_limit true.
Proof. vm_compute. repeat split; lia. Qed.

Example scattered_second_refused :
  scattered_result [(fact_one,NERefl);(fact_one,NEHyp 0)] strict_sum simple_limit false.
Proof. vm_compute. repeat split; lia. Qed.

Example scattered_bad_sum : scattered_result single_row empty_sum simple_limit false.
Proof. vm_compute. repeat split; lia. Qed.

Example scattered_excess : scattered_result single_row strict_sum (Limits 64 16 16 16 0 16) false.
Proof. vm_compute. repeat split; lia. Qed.

(* Goal and proof have the very same root. Refusal must not change
   either the evidence or the nested goal. *)
Example shared_goal :
  let M := [(12, Cell 5 (enc_evid (NELin single_row empty_sum)))] in
  compare_linear (fact_policy false) (RVal (enc_context [] None))
    (RLoc (member (Place 12 (Some 5) (fact_path ++ [PIdx 0])) F_proposition))
    (RLoc (at_cell 12)) (RVal (enc_limits simple_limit)) M 19 fact_one false.
Proof. vm_compute. repeat split; lia. Qed.

Example stale_proof_reference :
  let M := scattered single_row strict_sum in
  linear_arguments (fact_policy false) (RVal (enc_context [] None))
    (RLoc (Place 16 (Some 3) [PIdx 0])) (RLoc (Place 23 (Some 5) [PIdx 1]))
    (RVal (enc_limits simple_limit)) 64 (State M 37) = Some Undefined.
Proof. vm_compute. reflexivity. Qed.

(* A bare sum cannot use the disequality until its alternatives
   have been split. Each alternative adds the contradictory third row. *)
Example shared_goal_unsplit :
  let M := [(12, Cell 5 (enc_evid (NELin single_row strict_sum)))] in
  compare_linear (fact_policy false) (RVal (enc_context [] None))
    (RLoc (member (Place 12 (Some 5) (fact_path ++ [PIdx 0])) F_proposition))
    (RLoc (at_cell 12)) (RVal (enc_limits simple_limit)) M 19 fact_one false.
Proof. vm_compute. repeat split; lia. Qed.

Example shared_goal_success :
  let split := DisjunctionCases 0 strict_sum strict_sum in
  let M := [(12, Cell 5 (enc_evid (NELin single_row split)))] in
  compare_linear (fact_policy false) (RVal (enc_context [] None))
    (RLoc (member (Place 12 (Some 5) (fact_path ++ [PIdx 0])) F_proposition))
    (RLoc (at_cell 12)) (RVal (enc_limits simple_limit)) M 19 fact_one true.
Proof. vm_compute. repeat split; lia. Qed.

Example refused_reserve :
  let M := scattered single_row strict_sum in
  let E := mixed_platform true in
  let goal := Place 16 (Some 3) [PIdx 0] in
  match scoped_rows E (RVal (enc_context [] None)) 37 39 goal
      (RVal (enc_limits simple_limit)) 1
      (Place 23 (Some 6) ([PIdx 1] ++ fact_path))
      (Place 23 (Some 6) [PIdx 1; PField F_node; PAlt 8; PField F_certificate]) 1
      64 (State (evidence_frame M 37 1 39 0) 40) with
  | Some (Raised t AllocationFailure) => memory t = evidence_frame M 37 1 39 0 /\ 40 <= next t
  | _ => False
  end.
Proof. vm_compute. split; [reflexivity|lia]. Qed.
