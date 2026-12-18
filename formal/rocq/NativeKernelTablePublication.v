(* Start at the public entry with arbitrary arithmetic evidence. Both failures and rejections reach
   the same caller preservation conditions as the other evidence. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry NativeKernelOrderedPublication NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveEntry NativeKernelRecursiveEvidence NativeKernelFacts
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication
  NativeKernelRecursivePublication NativeKernelTableFrame NativeKernelFloatTableCase NativeKernelIntegerTableCase
  NativeKernelTableEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition table_evidence (e : native_evid) :=
  match e with NEFloat _ _ | NEInt _ _ => True | _ => False end.

Definition table_check pick tables c :=
  let E := machine c in
  kernel_body E (with_guard E (table_guard E pick tables)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem table_publication : forall c, callable c -> table_evidence (evidence c) ->
  forall pick tables, wp (table_check pick tables c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call Form pick tables.
  assert (Cases : at_zero (table_guard (machine c) pick tables) (evidence c)).
  { apply table_at_zero. destruct (evidence c); try contradiction.
    - exact (table_case_float type_of_ok describe_kind_holds describe_in_context_holds _ _ _ _ _).
    - exact (table_case_int type_of_ok describe_kind_holds describe_in_context_holds _ _ _ _ _). }
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold table_check, safely_checked. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (entry_replayable type_of_ok describe_kind_holds
    (table_guard (machine c) pick tables) (machine c) _ _ _ _ _ (revision c) _ (evidence c) _ M n Cases B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|].
    pose proof (ordered_outcome _ _ Call Verdict) as Safe.
    exact (conj Safe (excludes_falsity c r Safe)).
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.
