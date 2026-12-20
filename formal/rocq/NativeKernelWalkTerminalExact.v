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
Import ListNotations.
Local Open Scope Z_scope.

Definition last_exit (tls : bank) s e :=
  match e with
  | TakenOverflow pc t =>
      pc = 246 /\ ~ fits_i128 (last_delta s) /\ last_post s t
  | StoredExit pc out tr =>
      pc = 407 /\ fits_i128 (last_delta s) /\
      returned_bytes out (regs s 3) (mem s (regs s 4)) (last_delta s) /\
      match tr with
      | GuardFailure target => tls 40 <> guard_value s /\ target = 596
      | Back target r => tls 40 = guard_value s /\ target = saved_pc s /\
          resumed (pack (view (mem s))) (regs s 4) (regs s 3) r
      end
  end.

Local Opaque replay_direct.

Theorem last_exit_total : forall tls s, last_layout s ->
  exists e, replay_direct tls 212 s = Some e /\ last_exit tls s e.
Proof.
  intros * L. destruct (in_kind (KI 128) (last_delta s)) eqn:Test.
  - pose proof (proj1 (fits_i128_exact _) Test) as F.
    destruct (Z.eq_dec (tls 40) (guard_value s)) as [G|G].
    + destruct (loop_success _ _ L F G) as (t & out & r & A & B & Store & Run & Resume).
      pose proof (proj1 (proj2 Store)) as Data. rewrite (convert_in_kind _ _ Test) in Data.
      exists (StoredExit 407 out (Back (saved_pc s) r)).
      exact (conj Run (conj eq_refl (conj F (conj Data (conj G (conj eq_refl Resume)))))).
    + destruct (loop_guard_failure _ _ L F G) as (out & Run & Data).
      exists (StoredExit 407 out (GuardFailure 596)).
      exact (conj Run (conj eq_refl (conj F (conj Data (conj G eq_refl))))).
  - assert (Bad : ~fits_i128 (last_delta s)) by (rewrite <- fits_i128_exact,Test;discriminate).
    destruct (loop_overflow tls _ L Bad) as (t & Run & Post).
    exists (TakenOverflow 246 t). exact (conj Run (conj eq_refl (conj Bad Post))).
Qed.

Theorem last_exit_exact : forall tls s e, last_layout s ->
  replay_direct tls 212 s = Some e -> last_exit tls s e.
Proof.
  intros * L E. destruct (last_exit_total tls s L) as [f [Run H]].
  rewrite E in Run. injection Run as <-. exact H.
Qed.

Theorem last_overflow_iff : forall tls s, last_layout s ->
  ((exists t, replay_direct tls 212 s = Some (TakenOverflow 246 t)) <-> ~fits_i128 (last_delta s)).
Proof.
  intros * L. split.
  - intros [t E]. exact (proj1 (proj2 (last_exit_exact _ _ _ L E))).
  - intro Bad. destruct (loop_overflow tls _ L Bad) as (t & Run & _). exists t. exact Run.
Qed.

Theorem last_guard_iff : forall tls s, last_layout s ->
  ((exists out, replay_direct tls 212 s = Some (StoredExit 407 out (GuardFailure 596))) <->
    fits_i128 (last_delta s) /\ tls 40 <> guard_value s).
Proof.
  intros * L. split.
  - intros [out E]. destruct (last_exit_exact _ _ _ L E) as (_ & Fit & _ & G & _).
    exact (conj Fit G).
  - intros [F G]. destruct (loop_guard_failure _ _ L F G) as (out & Run & _). exists out. exact Run.
Qed.

Theorem last_back_iff : forall tls s, last_layout s ->
  ((exists out r, replay_direct tls 212 s = Some (StoredExit 407 out (Back (saved_pc s) r))) <->
    fits_i128 (last_delta s) /\ tls 40 = guard_value s).
Proof.
  intros * L. split.
  - intros (out & r & E). destruct (last_exit_exact _ _ _ L E) as (_ & Fit & _ & G & _).
    exact (conj Fit G).
  - intros [F G]. destruct (loop_success _ _ L F G) as (t & out & r & _ & _ & _ & Run & _).
    exists out,r. exact Run.
Qed.
