From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
  NativeWideSource NativeWideCorrespondence NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowFrame NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkContinue NativeKernelWalkTerminalExact NativeKernelWalkRowSource.
From CppL Require Import NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkReplyFrame.
From CppL Require Import NativeKernelWalkCyclePost.
From CppL Require Import NativeKernelWalkLoop.
From CppL Require Import NativeKernelWalkRoute.
From CppL Require Import NativeKernelWalkLoopClock NativeKernelWalkLoopPost.
From CppL Require Import NativeKernelWalkLoopBound.
From CppL Require Import NativeKernelWalkLoopStart.
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
From CppL Require Import NativeKernelWalkMachine.
From CppL Require Import NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelWalkFullReport NativeKernelSysvClassification.
From CppL Require Import NativeKernelWalkCheck NativeKernelWalkServiceGuard NativeKernelWalkOffers NativeKernelWalkSummary.
From CppL Require Import NativeKernelWalkGuarded.
Import ListNotations.
Local Open Scope Z_scope.


(* A valid service may change the result table. It must leave the
   caller's protected words untouched. An insert also hands out the
   destination of two subsequent machine stores. *)
Definition unchanged (keys : list Z) (m n : bank) :=
  forall a, In a keys -> n a = m a.

Definition away_from_writes keys p :=
  forall a, In a keys -> a <> offset p 16 /\ a <> offset p 24.

Definition preserves_request keys req s :=
  unchanged keys (request_mem req) (mem s) /\
  match callee req with
  | InsertSymbol => away_from_writes keys (regs s 0)
  | RemoveSymbol => True
  end.

Definition check_protected keys req s :=
  forallb (fun a =>
    Z.eqb (mem s a) (request_mem req a) &&
    match callee req with
    | InsertSymbol =>
        negb (Z.eqb a (offset (regs s 0) 16)) && negb (Z.eqb a (offset (regs s 0) 24))
    | RemoveSymbol => true
    end) keys.

Lemma unchanged_chain : forall keys m n u,
  unchanged keys m n -> unchanged keys n u -> unchanged keys m u.
Proof. intros * A B a InA. exact (eq_trans (B a InA) (A a InA)). Qed.

Theorem protected_exact : forall keys req s,
  check_protected keys req s = true <-> preserves_request keys req s.
Proof.
  intros *; unfold check_protected,preserves_request,unchanged,away_from_writes.
  rewrite forallb_forall. destruct (callee req);split.
  - intros All. split;intros a Member;specialize (All a Member);
      rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq,Z.eqb_eq in All;tauto.
  - intros [Read Write] a Member. rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq,Z.eqb_eq.
    exact (conj (Read a Member) (Write a Member)).
  - intros All. split;[|exact I]. intros a Member. specialize (All a Member).
    rewrite andb_true_r,Z.eqb_eq in All. exact All.
  - intros [Read _] a Member. rewrite andb_true_r,Z.eqb_eq. exact (Read a Member).
Qed.

Definition protect_offers keys (offer : offers) : offers :=
  fun req =>
    match offer req with
    | Some obs => if check_protected keys req (returned obs) then Some obs else None
    | None => None
    end.

Definition protected_services keys place t offer :=
  checked_services place t (protect_offers keys offer).

Theorem protected_services_exact : forall keys place t offer req s,
  protected_services keys place t offer req = Some s <->
  checked_services place t offer req = Some s /\ preserves_request keys req s.
Proof.
  intros *. unfold protected_services. rewrite !checked_services_exact.
  unfold protect_offers. destruct (offer req) as [obs|] eqn:Pick.
  - destruct (check_protected keys req (returned obs)) eqn:Guard.
    + split.
      * intros [[y [Eq Ret]] Frame]. injection Eq as <-. subst s.
        split;[split;[now exists obs|exact Frame]|now apply protected_exact].
      * intros [Pair _]. exact Pair.
    + split.
      * intros [[y [Eq _]] _]. discriminate Eq.
      * intros [[[y [Eq Ret]] _] Valid]. injection Eq as <-. subst s.
        apply protected_exact in Valid. congruence.
  - split;[intros [[y [Eq _]] _]|intros [[[y [Eq _]] _] _]];discriminate Eq.
Qed.

Definition protects keys (answer : replies) :=
  forall req s, answer req = Some s -> data_words (mem s) /\ preserves_request keys req s.

Theorem protected_safe : forall keys place t offer,
  protects keys (protected_services keys place t offer).
Proof.
  intros * req s Accept. apply protected_services_exact in Accept as [Frame Guard].
  exact (conj (proj1 (checked_services_framed _ _ _ _ _ Frame)) Guard).
Qed.
