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
  NativeKernelRecursivePublication NativeKernelFrameWalks NativeKernelRoutedEvidence NativeKernelRoutedPublication
  NativeCxxOperands NativeCxxParameterCell NativeCxxParameterOrder NativeKernelGuardParameters
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence NativeKernelBranchEntry
  NativeKernelInitializedQueries NativeKernelBranchPublication NativeKernelQueryPublication NativeKernelDepth
  NativeKernelUniversalPublication NativeKernelNestedQueries NativeKernelLiveEntry NativeKernelArgumentOwners
  NativeKernelSystemFrame NativeKernelMemoryEntry NativeKernelPublicStack NativeKernelLivePublication
  NativeKernelNormalizerWrapper NativeKernelScheduledNormalizer NativeKernelNormalEntry
  NativeKernelArithmeticNormalizer NativeKernelNormalPublication.
Import ListNotations.
Local Open Scope nat_scope.

Definition configured_check normalize plan c :=
  kernel_body (machine c) (both_guards (machine c)
    (initialized_queries (machine c) (queries plan) (validate plan) (types plan))
    (initialized_normal (machine c) (guards plan) (tables plan) (traversal plan)
      (choices plan) (inner plan) (linear plan)
      (normalize plan) (bind plan) (types plan))) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition configured_end normalize plan c := ends (configured_check normalize plan c) (before c).

Theorem configured_execution : forall normalize c im,
  (forall plan, normalization_api (normalize plan)) -> check_caller c im (before c) = true ->
  forall plan, (exists! o, configured_end normalize plan c o) /\
    forall o, configured_end normalize plan c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros normalize c im Api Check plan. specialize (Api plan).
  pose proof (caller_supplied _ _ Check) as Call.
  assert (Finished : exists o, configured_end normalize plan c o /\ public_exit c o).
  { destruct plan as [out ins num order pick tbl walk branch query nested validation binding ty].
    unfold configured_end, configured_check.
    cbn [floating literals numeric linear guards tables traversal choices queries inner validate bind types].
    apply supplied_decision; [exact Call|].
    pose proof Call as (B & A & G & K & D & R1 & R2 & R3 & R4).
    apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
    apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
    destruct (before c) as [M n] eqn:Entry. cbn [memory next] in B |- *.
    eapply pure_weaken;
      [exact (checked_entry (initialized_queries (machine c) query validation ty)
        (initialized_normal (machine c) pick tbl walk branch nested order
          (normalize (Schedule out ins num order pick tbl walk branch query nested validation binding ty)) binding ty) (machine c)
        _ _ _ _ _ (revision c) _ (evidence c) _ M n
        (queries_at_zero (machine c) query validation ty (goal c))
        (normal_at_zero _ _ _ _ _ _ _ _ _ _ _ Api)
        B R1 R2 R3 R4 A G K D)| |auto].
    intros r [(v & Q & k & R & Accept & Goal & Decode & Good & Checked & _)|Reject]; [|now right].
    left. exists v,Q,k. split; [exact R|]. split; [exact Accept|]. split; [exact Goal|].
    split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|now apply checked_in_context]. }
  destruct Finished as (o & End & Safe).
  assert (Unique : forall u, configured_end normalize plan c u -> o = u).
  { intros u [k Later]. destruct End as [d Run]. specialize (Run (d+k) ltac:(lia)).
    rewrite Later in Run by lia. now injection Run. }
  split; [now exists o|]. intros u Done. rewrite <- (Unique _ Done).
  split; [exact Safe|]. split; intros ->; exact Safe.
Qed.

Definition regular_plan plan := mixed_normalize (floating plan) (literals plan) (numeric plan).

Theorem configured_original : forall plan c,
  configured_check regular_plan plan c = normal_check plan c.
Proof. reflexivity. Qed.

Theorem configured_acceptance : forall normalize c im plan t r p,
  (forall s, normalization_api (normalize s)) ->
  check_caller c im (before c) = true ->
  configured_end normalize plan c (Returned t r) -> verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other s u v q, (forall j, normalization_api (other j)) ->
    configured_end other s c (Returned u v) -> verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Api Check Run Published.
  destruct (proj2 (configured_execution _ _ _ Api Check plan) _ Run) as [Safe _].
  destruct (exact_publication _ _ _ _ Safe Published) as [R [P _]].
  split.
  - split; [exact (proj1 Safe)|]. split; [exact R|]. split; [exact P|].
    destruct Safe as [_ [_ [No|(Q & k & v & _ & _ & Goal & Evidence & _ & Replay)]]]; [congruence|].
    now exists Q,k.
  - split.
    + exact (check_after_clock _ _ _ _ Check (proj1 (proj1 Safe)) (proj1 (proj2 Safe))).
    + intros other s u v q Other Done Verdict.
      pose proof (proj1 (proj2 (configured_execution _ _ _ Other Check s) _ Done)) as Exit.
      destruct (exact_publication _ _ _ _ Exit Verdict) as [V [Q _]]. now rewrite R, P, V, Q.
Qed.
