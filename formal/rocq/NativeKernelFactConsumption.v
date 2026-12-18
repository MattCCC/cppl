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
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain NativeKernelFactLifetime.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition consumes E ds rev L G H P fs k s y :=
  reads_range s (RVal y) (statements fs) /\
  pure (with_facts E ds rev L G P y) (memory s) (next s)
    (confirmed ds L G H P fs k) linear_exception.

Definition both_consumers E policy ds rev L G H P fs k s v :=
  wp (source_view E propositions 0)
    (fun t r => t = s /\ exists y, r = RVal y /\ reads_range s r (statements fs) /\
      consumes E ds rev L G H P fs k s y /\
      wp (checker_view policy 0)
        (fun u z => u = v /\ consumes policy ds rev L G H P fs k v z)
        (fun _ _ => False) v)
    (fun _ _ => False) s.

Lemma live_consumers : arithmetic_with_empty -> refutes_refines ->
  forall E policy ds rev L G H P fs k s v, linear_inputs ds L G H P fs k ->
  collected E fs k s v (statements fs) (length fs) ->
  both_consumers E policy ds rev L G H P fs k s v.
Proof.
  intros System Refute E policy ds rev L G H P fs k [M n] [V m] Inputs All.
  destruct All as [B [C [I [J [_ [[d Source] [g Target]]]]]]].
  assert (Model : wp (checker_view policy 0)
    (fun u z => u = State V m /\ consumes policy ds rev L G H P fs k (State V m) z)
    (fun _ _ => False) (State V m)).
  { eapply wp_mono; [exact (checker_range policy propositions 0 V m g _ Target
      (holds_elements _ _ _ _ _ _ _ Source))| |intros ? ? []].
    intros u z [-> [R [View _]]]. split; [reflexivity|]. split; [exact R|].
    exact (run_fact_system System Refute policy _ rev _ _ _ _ _ _ _ _ _ Inputs C J (or_introl View)). }
  eapply wp_mono; [exact (source_span_input E M n _ _ _ Source)| |intros ? ? []].
  intros s r [-> [y [-> [R View]]]]. split; [reflexivity|]. exists y. split; [reflexivity|].
  split; [exact R|]. split; [|exact Model]. split; [exact R|].
  exact (run_fact_system System Refute E _ rev _ _ _ _ _ _ _ _ _ Inputs B I View).
Qed.
