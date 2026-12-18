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
  NativeKernelRecursivePublication NativeKernelFrameWalks NativeKernelRoutedEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition routed_guard E pick tables traversal height a b c d e f g :=
  routed_frames E pick tables traversal height [a; b; c; d; e; f; g].

Lemma routed_zero : forall E pick tables traversal h a b c d e f,
  routed_guard E pick tables traversal (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KI 32) 0)) =
  routed_guard E pick tables traversal (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KU 32) (Z.of_nat 0))).
Proof.
  intros. cbn [routed_guard routed_frames routed_frame].
  unfold routed_calls. cbv beta. reflexivity.
Qed.

Lemma routed_root : forall E pick tables traversal h e, frame_case (routed_frames E pick tables traversal (S h)) e ->
  at_zero (routed_guard E pick tables traversal (S h)) e.
Proof.
  intros E pick tables traversal h e V ds L a l p q k d P N n Q X S Gb Fb Ab Gc Fc Ac KQ KE.
  rewrite routed_zero. eapply wp_mono;
    [exact (V ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n S Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.

Definition routed_check pick tables traversal h c :=
  kernel_body (machine c) (with_guard (machine c) (routed_guard (machine c) pick tables traversal (S h))) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem routed_publication : forall c, callable c ->
  forall pick tables traversal extra, let h := native_evid_size (evidence c) + extra in
  wp (routed_check pick tables traversal h c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call pick tables traversal extra h.
  assert (Height : native_evid_size (evidence c) <= h) by (unfold h; lia).
  pose proof (every_routed_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal (S h)) as Frames.
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold routed_check, safely_checked. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (entry_replayable type_of_ok describe_kind_holds
    (routed_guard (machine c) pick tables traversal (S h)) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (routed_root _ _ _ _ _ _ (Frames (evidence c) ltac:(lia))) B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|].
    pose proof (ordered_outcome _ _ Call Verdict) as Safe.
    exact (conj Safe (excludes_falsity c r Safe)).
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.
