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
Import ListNotations.
Local Open Scope Z_scope.

(* Responses model normal returns at the two relocations. None
   leaves an observable outstanding call. It does not stand for a
   C++ exception, a zero result or a successful allocation. *)
Record table_request := Request {
  callee : table_symbol;
  return_offset : Z;
  request_regs : bank;
  request_mem : bank
}.
Definition replies := table_request -> option cpu.
Definition insert_request m r := Request InsertSymbol 117 (insert_regs r) m.
Definition erase_request (t : cpu) args := Request RemoveSymbol 163 args (mem t).

Definition stable_base (r u : bank) :=
  u 3 = r 3 /\ u 4 = r 4 /\ u 12 = r 12 /\ u 14 = r 14.
Definition stable_return (r u : bank) := stable_base r u /\ u 15 = r 15.

Definition return_frame place t req s :=
  data_words (mem s) /\
  stable_return (request_regs req) (regs s) /\
  node_frame (request_mem req) (mem s) place t /\
  match callee req with
  | InsertSymbol => field_fits (regs s 0) /\ apart_tree (regs s 0) place t
  | RemoveSymbol => True
  end.

Definition framed_replies place t (answer : replies) :=
  forall req s, answer req = Some s -> return_frame place t req s.

Theorem stable_base_trans : forall r u v,
  stable_base r u -> stable_base u v -> stable_base r v.
Proof.
  unfold stable_base. intros * [A [B [C D]]] [L [M [N P]]].
  now rewrite L,M,N,P.
Qed.

Theorem stable_return_trans : forall r u v,
  stable_return r u -> stable_return u v -> stable_return r v.
Proof.
  intros * [A X] [B Y]. exact (conj (stable_base_trans _ _ _ A B) (eq_trans Y X)).
Qed.

Theorem kept_base : forall r u, cursor_keeps r u -> stable_base r u.
Proof.
  intros * K. destruct (cursor_registers _ _ K) as (A & B & _ & C & _ & D).
  exact (conj A (conj B (conj C D))).
Qed.

Theorem insert_keeps : forall r, stable_return r (insert_regs r).
Proof. intros. repeat split. Qed.

Theorem remove_keeps : forall r, stable_return r (remove_regs r).
Proof. intros. repeat split. Qed.

Theorem service_insert : forall place t answer m r s,
  framed_replies place t answer -> linked_tree m place 0 t ->
  answer (insert_request m r) = Some s ->
  continuable s place t /\ stable_return r (regs s) /\ node_frame m (mem s) place t.
Proof.
  intros * Fr T Call. destruct (Fr _ _ Call) as (M & Keep & F & Extra).
  change (field_fits (regs s 0) /\ apart_tree (regs s 0) place t) in Extra.
  destruct Extra as [Fit Apart].
  exact (conj (conj M (conj Fit (conj Apart (links_frame _ _ _ _ _ T F))))
    (conj (stable_return_trans _ _ _ (insert_keeps r) Keep) F)).
Qed.

Theorem service_remove : forall place t answer u args s,
  framed_replies place t answer -> linked_tree (mem u) place 0 t ->
  answer (erase_request u args) = Some s ->
  data_words (mem s) /\ linked_tree (mem s) place 0 t /\
  stable_return args (regs s) /\ node_frame (mem u) (mem s) place t.
Proof.
  intros * Fr T Call. destruct (Fr _ _ Call) as (M & Keep & F & Extra).
  exact (conj M (conj (links_frame _ _ _ _ _ T F) (conj Keep F))).
Qed.

Theorem node_frame_trans : forall place t m n b,
  node_frame m n place t -> node_frame n b place t -> node_frame m b place t.
Proof.
  intros * A B p P E i I Align. rewrite (B p P E i I Align). exact (A p P E i I Align).
Qed.
