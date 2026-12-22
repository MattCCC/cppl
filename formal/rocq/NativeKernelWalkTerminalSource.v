From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeX86Traversal NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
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
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkErase NativeKernelWalkFirst NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock NativeKernelWalkKeep.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock.
From CppL Require Import NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock.
From CppL Require Import NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkTerminalExact NativeKernelSysvCanonical.
Import ListNotations.
Local Open Scope Z_scope.

Definition last_source s refuse M n a g terms :=
  wp (run_subtract refuse (member (at_cell a) F_constant) (read_wide (mem s) (regs s 14)))
    (fun final r =>
      final = State (update a (Cell g (enc_expression terms (convert (KI 128) (last_delta s)))) M) (S (S n)) /\
      r = RVal (VBool (in_kind (KI 128) (last_delta s))))
    (fun _ _ => False) (State M n).

Theorem final_helper : forall s refuse M n a g terms,
  data_words (mem s) -> below n M ->
  lookup a M = Some (Cell g (enc_expression terms (read_wide (mem s) (regs s 4)))) ->
  last_source s refuse M n a g terms.
Proof.
  intros * W B L.
  destruct (constant_agrees 212 s refuse M n a g terms W B L) as (t & Step & Good & Frame & Source).
  pose proof (proj2 (final_exact _ _ _ W (proj2 (final_branch _ _ _) Step))) as Post.
  destruct Post as [_ [Flag [Data _]]]. rewrite Data,Flag in Source. exact Source.
Qed.

Theorem last_source_replay : forall tls s refuse M n a g terms, last_layout s ->
  below n M -> lookup a M = Some (Cell g (enc_expression terms (read_wide (mem s) (regs s 4)))) ->
  exists e, replay_direct tls 212 s = Some e /\ last_exit tls s e /\
    last_source s refuse M n a g terms.
Proof.
  intros * L B Cell. destruct (last_exit_total tls s L) as (e & Run & E).
  exists e. exact (conj Run (conj E (final_helper _ _ _ _ _ _ _ (proj1 L) B Cell))).
Qed.

Theorem last_error_value : forall tls s pc t, last_layout s ->
  replay_direct tls 212 s = Some (TakenOverflow pc t) ->
  pc = 246 /\ mem t (regs s 4) = mem s (regs s 4) /\
    spells true (KI 128) (octets 16 (view (mem t)) (regs s 4+16)) (convert (KI 128) (last_delta s)).
Proof.
  intros * L Run. destruct (last_exit_exact _ _ _ L Run) as [Pc [Bad Post]].
  pose proof (proj1 (proj2 L)) as F.
  exact (conj Pc (conj (final_preserves_root _ _ Post F) (final_data _ _ Post F))).
Qed.

Theorem last_success_value : forall tls s pc out tr, last_layout s ->
  replay_direct tls 212 s = Some (StoredExit pc out tr) ->
  pc = 407 /\ constant_at out (regs s 3) = last_delta s /\
    spelled (octets 8 out (regs s 3)) = mem s (regs s 4) /\
    octets 1 out (regs s 3 + 48) = [1].
Proof.
  intros * L Run. destruct (last_exit_exact _ _ _ L Run) as (Pc & Fit & Data & _).
  destruct Data as ([_ [_ Root]] & [_ [_ [_ Val]]] & Tag).
  exact (conj Pc (conj (eq_sym Val) (conj (eq_sym Root) (equal_boolean _ _ _ Tag packed_flag)))).
Qed.
