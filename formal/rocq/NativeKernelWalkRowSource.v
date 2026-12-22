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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_row run_subtract.

Theorem row_store_trace : forall s e, data_words (mem s) -> replay_row s = Some e ->
  execute coefficient_code 117 s = Some (row_cpu e,coefficient_pc s).
Proof.
  intros * W E. destruct (run_coefficient s W) as (t & Step & H).
  pose proof (row_exit_exact _ _ W Step) as F. rewrite E in F. injection F as ->.
  assert (Cpu : row_cpu (expected_row s t) = t).
  { unfold expected_row. destruct (in_kind _ _),(coefficient_delta s =? 0);reflexivity. }
  rewrite Cpu. exact (proj1 (coefficient_branch _ _ _) Step).
Qed.

Definition coefficient_source s e refuse M n a g terms k i :=
  wp (run_subtract refuse (member (Place a (Some g) [PField F_terms;PRow i]) s_second)
     (read_wide (mem s) (regs s 15)))
    (fun final r =>
      final = State (update a (Cell g (enc_expression
        (set_coefficient i (read_wide (mem (row_cpu e)) (regs s 0)) terms) k)) M) (S (S n)) /\
      r = RVal (VBool (negb (ofl (row_cpu e)))))
    (fun _ _ => False) (State M n).

Theorem replay_coefficient_source : forall s e refuse M n a g terms k i v,
  data_words (mem s) -> below n M -> lookup a M = Some (Cell g (enc_expression terms k)) ->
  nth_error terms i = Some (v, read_wide (mem s) (regs s 0)) ->
  replay_row s = Some e -> coefficient_source s e refuse M n a g terms k i.
Proof.
  intros * W B L N Run.
  destruct (coefficient_agrees 117 s refuse M n a g terms k i v W B L N)
    as (t & Step & Good & Frame & Source).
  rewrite (row_store_trace _ _ W Run) in Step. injection Step as <- _. exact Source.
Qed.

Theorem row_result_value : forall s e,
  data_words (mem s) -> replay_row s = Some e ->
  read_wide (mem (row_cpu e)) (regs s 0) = convert (KI 128) (coefficient_delta s) /\
  negb (ofl (row_cpu e)) = in_kind (KI 128) (coefficient_delta s).
Proof.
  intros * M E. destruct (row_output _ _ M E) as [_ [_ [F [V _]]]]. exact (conj V F).
Qed.

Theorem replay_row_and_source : forall s refuse M n a g terms k i v,
  data_words (mem s) -> below n M -> lookup a M = Some (Cell g (enc_expression terms k)) ->
  nth_error terms i = Some (v, read_wide (mem s) (regs s 0)) ->
  exists e, replay_row s = Some e /\ e = expected_row s (row_cpu e) /\
    coefficient_source s e refuse M n a g terms k i.
Proof.
  intros * W B L N. destruct (row_execution _ W) as (e & Run & E & _).
  exists e. exact (conj Run (conj E (replay_coefficient_source _ _ _ _ _ _ _ _ _ _ _ W B L N Run))).
Qed.
