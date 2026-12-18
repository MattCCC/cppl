From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition used_facts E ds rev L G H P fs k s :=
  cleanup E fs k s /\
  exists es, fact_times E (length fs) (actions (length fs)) 2 (next s) es /\
    let f := prefix_schedule 2 es in
    let policy := scheduled E f in
    (forall i part ds, 2 + length es <= i ->
      serve policy i part ds = serve E i part ds) /\
    wp (gather_checker E (length fs) f)
      (fun v _ => next v = 2 + length es /\
        collected E fs k s v (statements fs) (length fs) /\
        both_consumers E policy ds rev L G H P fs k s v)
      (fun _ _ => False) (State (checker_locals fs k) 2).

Definition fact_projection E ds rev L G H P fs k :=
  wp (gather_source E (length fs))
    (fun s _ => used_facts E ds rev L G H P fs k s)
    (fun s e => cleanup E fs k s /\
      gather_failure E fs k (source_locals fs k) 2 (checker_locals fs k) 2 s e)
    (State (source_locals fs k) 2).

Theorem checked_projection : arithmetic_with_empty -> refutes_refines ->
  forall E ds rev L G H P fs k, linear_inputs ds L G H P fs k ->
  fact_projection E ds rev L G H P fs k.
Proof.
  intros System Refute E ds rev L G H P fs k Inputs.
  pose proof Inputs as [_ [_ [_ [_ [_ [_ [Fit _]]]]]]].
  pose proof (begin_gather E fs k) as Start.
  eapply wp_mono; [exact (gather_history _ _ _ _ _ _ _ Fit Start)| |].
  - intros s _ (es & W & Time & Last & Run). split; [eapply release_facts; exact Last|].
    exists es. split; [exact Time|]. split; [intros; now apply after_prefix|].
    eapply checker_projection; [exact Fit|exact Start|].
    eapply wp_mono; [exact (Run _ (prefix_covers 2 es))| |intros ? ? []].
    intros u _ ->. split; [reflexivity|]. split; [exact Last|].
    eapply live_consumers; eassumption.
  - intros s e (pre & bad & rest & before & room & after & limit & es & W &
      Cut & Prefix & Failure & Suffix & Time & Last & Run).
    split; [eapply release_facts; exact Last|].
    exists pre, bad, rest, before, room, after, limit, es.
    split; [exact Cut|]. split; [exact Prefix|]. split; [exact Failure|].
    split; [exact Suffix|]. split; [exact Time|].
    eapply checker_projection; [exact Fit|exact Start|].
    eapply wp_mono; [exact (Run _ (replay_covers 2 es))|intros ? ? []|].
    intros u d [-> [Same Trace]]. split; [reflexivity|]. auto.
Qed.
