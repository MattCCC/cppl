From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeKernelGuardEntry NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution
  NativeKernelPublicFrames NativeKernelGuardBindingOrder NativeCxxOperandSelection NativeKernelInterleavedGuards NativeKernelCombinedBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition combined_guards E N l ctx goal proof limits rev P :=
  exists g m gl ga last r a, S l <= m /\ S (S m) <= last /\
    (forall pick types, ends (evaluate_validation E pick types ctx (at_cell l) goal proof limits)
      (State (local_frame N l 0) (S l)) (Returned (State (local_frame N l g) m) r)) /\
    passed r /\
    (forall pick types, ends (evaluate_evidence E pick types ctx (at_cell l) (at_cell (S m)) goal proof limits)
      (State (evidence_frame N l (S g) (S m) 0) (S (S m)))
      (Returned (State (evidence_frame N l gl (S m) ga) last) a)) /\
    passed a /\
    exists stop, S last <= stop /\
      ends (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc ctx; RLoc goal])
        (State (evidence_frame N l gl (S m) ga) (S last))
        (Returned (State (evidence_frame N l gl (S m) ga) stop)
          (RVal (VObj C_Acceptance [(F_proposition_, enc_prop P); (F_revision, VShared rev); (F_valid, VBool true)]))).

Lemma combined_replay : forall E N l ctx q k lim rev P,
  below l N -> guards E N l ctx q k lim rev P -> combined_guards E N l ctx q k lim rev P.
Proof.
  intros E N l ctx q k lim rev P B (g & m & gl & ga & last & r & a & Time & More &
    Validate & Passed & Check & Accepted & Build).
  exists g, m, gl, ga, last, r, a. split; [exact Time|]. split; [exact More|]. split.
  - intros pick types. eapply interleaved_validation; [|discriminate|exact Validate].
    cbn [next memory]. apply below_cons; [eapply below_later; [exact B|lia]|lia].
  - split; [exact Passed|]. split; [|exact (conj Accepted Build)].
    intros pick types. eapply interleaved_evidence; [|discriminate|exact Check].
    exact (proj2 (evidence_extends l N (S g) (S m) 0 B ltac:(lia))).
Qed.

Theorem published_initializers : forall c after r v, callable c ->
  run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  exists N l w ctx q k lim,
    parameters (memory (before c)) (next (before c)) (context_argument c) (goal_argument c)
      (evidence_argument c) (limits_argument c) (definitions c) (revision c) (goal c)
      (evidence c) (limits c) N l ctx q k lim /\
    inspected (machine c) N (S l) w ctx q k lim /\
    combined_guards (machine c) N w ctx q k lim (revision c) (goal c).
Proof.
  intros c after r v Call Run Verdict.
  destruct (published_execution c after r v Call Run Verdict) as [Trace _].
  destruct Trace as (N & l & w & ctx & q & k & lim & Params & Inspected & Guards).
  exists N, l, w, ctx, q, k, lim. split; [exact Params|]. split; [exact Inspected|].
  apply combined_replay; [|exact Guards]. pose proof (proj1 Inspected) as Later.
  destruct Params as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & B & _). eapply below_later; [exact B|lia].
Qed.
