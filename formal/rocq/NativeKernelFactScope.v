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
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition scoped_facts E ds rev L G P size :=
  destroying (release_local E)
    (gather_source E size ;;
      r <- source_view E propositions 0 ;
      match r with
      | RVal y => with_facts E ds rev L G P y
      | _ => undefined
      end).

Definition scope_result E ds rev L G H P fs k :=
  wp (scoped_facts E ds rev L G P (length fs))
    (fun s ok => memory s = proof_storage fs k /\ confirmed ds L G H P fs k ok)
    (fun s e => memory s = proof_storage fs k /\ linear_exception e)
    (State (source_locals fs k) 2).

Lemma release_later : forall E fs k s u xs cap j,
  exact_layout fs k (memory s) xs cap -> collected E fs k s u xs cap -> next s <= j ->
  wp (release_local E) (fun t _ => memory t = proof_storage fs k)
    (fun _ _ => False) (State (memory s) j).
Proof.
  intros E fs k [M n] [V m] xs cap j Lay All Later.
  eapply pop_local; [exact Lay|].
  eapply release_facts. exact (after_failed_copy E fs k M n V m j m xs cap All Later (le_n _)).
Qed.

(* Execute cleanup on the actual exit of the consumer. Its result,
   a rejection, or an exception survives removal of the local buffer. *)
Theorem leave_scope : forall E ds rev L G H P fs k,
  fits_evid (NELin fs k) -> fact_projection E ds rev L G H P fs k ->
  scope_result E ds rev L G H P fs k.
Proof.
  intros E ds rev L G H P fs k Fit Projection.
  apply wp_destroying. apply wp_chain.
  eapply wp_mono; [eapply NativeKernelContainerFailures.simultaneous;
    [exact (layout_gather E fs k Fit)|exact Projection]| |].
  - intros s _ [Lay [_ (es & Time & Preserve & [o [Run Answer]])]].
    destruct o as [u w| | |]; try contradiction. destruct Answer as [_ [Live Both]].
    apply wp_chain. eapply wp_mono; [exact Both| |intros ? ? []].
    intros t r [-> (y & -> & Reads & [_ Consumer] & Model)].
    destruct s as [M n]. eapply wp_pure; [exact Consumer| |].
    + intros j ok Later Good.
      eapply wp_mono; [exact (release_later _ _ _ _ _ _ _ _ Lay Live Later)| |intros ? ? []].
      intros z ignored Restored. exact (conj Restored Good).
    + intros j e Later Reason.
      eapply wp_mono; [exact (release_later _ _ _ _ _ _ _ _ Lay Live Later)| |intros ? ? []].
      intros z ignored Restored. exact (conj Restored Reason).
  - intros s e [[Fail [xs [cap Lay]]] [Clean _]].
    eapply wp_mono; [exact (pop_local E fs k s xs cap Lay Clean)| |intros ? ? []].
    intros z ignored Restored. exact (conj Restored (or_introl Fail)).
Qed.
