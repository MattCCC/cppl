(* Unconditional composition for every admitted input and selection.
   The tree height may be chosen from the evidence size. It affects
   only the recursion of the interpreter. *)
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
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition recursive_check pick h c :=
  recursive_entry (machine c) pick (S h)
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Lemma excludes_falsity : forall c r, ordered_verdict c r ->
  inhabited (model (model_context c)) -> verdict_of r <> Publishes (enc_prop NFalse).
Proof.
  intros c r [Reject|(P & v & _ & _ & Yes & _ & Holds)] [I] V; [congruence|].
  assert (Eq : enc_of_prop P = enc_prop NFalse) by congruence. unfold enc_of_prop in Eq.
  pose proof (native_false _ (enc_prop_false _ Eq)) as ->. exact (Holds I).
Qed.

Definition safely_checked c t r :=
  caller_intact c t /\ next (before c) <= next t /\ ordered_verdict c r /\
  (inhabited (model (model_context c)) -> verdict_of r <> Publishes (enc_prop NFalse)).

Theorem recursive_publication : forall c, callable c ->
  forall pick extra, let h := native_evid_size (evidence c) + extra in
  wp (recursive_check pick h c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call pick extra h.
  assert (Height : native_evid_size (evidence c) <= h) by (unfold h; lia).
  pose proof (every_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    float_row_refines_proof float_undecoded_ok int_row_refines_proof int_undecoded_ok
    arithmetic_system_ok refutes_spec (machine c) pick (S h)) as Frames.
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold recursive_check, safely_checked. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (frames_replayable type_of_ok describe_kind_holds
    (machine c) pick h _ _ _ _ _ (revision c) _ (evidence c) _ M n Frames Height B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|].
    pose proof (ordered_outcome _ _ Call Verdict) as Safe.
    exact (conj Safe (excludes_falsity c r Safe)).
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.
