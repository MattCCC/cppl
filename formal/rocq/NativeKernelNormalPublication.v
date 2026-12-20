(* End-to-end normalization choices in the reflexivity rule. Keep
   the existing evidence, linear, table, substitution, type-query and
   binding selections. The result is conditional on a checked image. *)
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
  NativeKernelArithmeticNormalizer.
Import ListNotations.
Local Open Scope nat_scope.

Record schedule := Schedule {
  floating : nat -> selection;
  literals : nat -> selection;
  numeric : option integer_plan;
  linear : option linear_order;
  guards : selection;
  tables : selection;
  traversal : selection;
  choices : selection;
  queries : selection;
  inner : selection;
  validate : selection;
  bind : selection;
  types : entry_types
}.

Definition normal_check plan c :=
  kernel_body (machine c) (both_guards (machine c)
    (initialized_queries (machine c) (queries plan) (validate plan) (types plan))
    (initialized_normal (machine c) (guards plan) (tables plan) (traversal plan)
      (choices plan) (inner plan) (linear plan)
      (mixed_normalize (floating plan) (literals plan) (numeric plan)) (bind plan) (types plan))) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition normal_end plan c := ends (normal_check plan c) (before c).

Theorem normal_execution : forall c im, check_caller c im (before c) = true ->
  forall plan, (exists! o, normal_end plan c o) /\
    forall o, normal_end plan c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros c im Check plan.
  pose proof (caller_supplied _ _ Check) as Call.
  assert (Finished : exists o, normal_end plan c o /\ public_exit c o).
  { destruct plan as [out ins num order pick tbl walk branch query nested validation binding ty].
    unfold normal_end, normal_check.
    cbn [floating literals numeric linear guards tables traversal choices queries inner validate bind types].
    apply supplied_decision; [exact Call|].
    pose proof Call as (B & A & G & K & D & R1 & R2 & R3 & R4).
    apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
    apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
    destruct (before c) as [M n] eqn:Entry. cbn [memory next] in B |- *.
    eapply pure_weaken;
      [exact (checked_entry (initialized_queries (machine c) query validation ty)
        (initialized_normal (machine c) pick tbl walk branch nested order
          (mixed_normalize out ins num) binding ty) (machine c)
        _ _ _ _ _ (revision c) _ (evidence c) _ M n
        (queries_at_zero (machine c) query validation ty (goal c))
        (normal_at_zero _ _ _ _ _ _ _ _ _ _ _ (mixed_api out ins num))
        B R1 R2 R3 R4 A G K D)| |auto].
    intros r [(v & Q & k & R & Accept & Goal & Decode & Good & Checked & _)|Reject]; [|now right].
    left. exists v,Q,k. split; [exact R|]. split; [exact Accept|]. split; [exact Goal|].
    split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|now apply checked_in_context]. }
  destruct Finished as (o & End & Safe).
  assert (Unique : forall u, normal_end plan c u -> o = u).
  { intros u [k Later]. destruct End as [d Run]. specialize (Run (d+k) ltac:(lia)).
    rewrite Later in Run by lia. now injection Run. }
  split; [now exists o|]. intros u Done. rewrite <- (Unique _ Done).
  split; [exact Safe|]. split; intros ->; exact Safe.
Qed.

Theorem normal_publication : forall c im plan t r p,
  check_caller c im (before c) = true -> normal_end plan c (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall u v q, (checked_run c (Returned u v) \/ exists other, normal_end other c (Returned u v)) ->
    verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Published.
  destruct (proj2 (normal_execution _ _ Check plan) _ Run) as [Safe _].
  destruct (exact_publication _ _ _ _ Safe Published) as [R [P _]].
  split.
  - split; [exact (proj1 Safe)|]. split; [exact R|]. split; [exact P|].
    destruct Safe as [_ [_ [No|(Q & k & v & _ & _ & Goal & Evidence & _ & Replay)]]]; [congruence|].
    now exists Q,k.
  - split.
    + exact (check_after_clock _ _ _ _ Check (proj1 (proj1 Safe)) (proj1 (proj2 Safe))).
    + intros u v q Other Verdict.
      assert (Exit : public_exit c (Returned u v)).
      { destruct Other as [Known | [other Done]].
        - exact (proj1 (run_safe _ _ (caller_supplied _ _ Check) Known)).
        - exact (proj1 (proj2 (normal_execution _ _ Check other) _ Done)). }
      destruct (exact_publication _ _ _ _ Exit Verdict) as [V [Q _]]. now rewrite R, P, V, Q.
Qed.
