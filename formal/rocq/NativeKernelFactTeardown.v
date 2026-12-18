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
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition allocated_prefix fs k s e :=
  only_allocation e /\ exists xs cap, exact_layout fs k (memory s) xs cap.

Lemma layout_path : forall E fs k xs cap ops ys size,
  fits_evid (NELin fs k) -> fact_steps fs xs cap ops ys size ->
  forall s u, collected E fs k s u xs cap -> exact_layout fs k (memory s) xs cap ->
  wp (run_edits (source_action E (length fs)) ops)
    (fun t _ => exact_layout fs k (memory t) ys size)
    (allocated_prefix fs k) s.
Proof.
  intros E fs k xs cap ops ys size Fit Path.
  induction Path as [xs cap|xs cap a ys size rest zs last Change Tail IH];
    intros [M n] [V m] All Lay.
  - now apply wp_ret.
  - apply wp_chain. eapply wp_mono;
      [eapply NativeKernelContainerFailures.simultaneous;
        [exact (fact_step E _ _ _ _ _ _ _ _ _ _ _ Fit All Change)
        |exact (layout_step E _ _ _ _ _ _ _ _ _ Fit All Lay Change)]| |].
    + intros s r [[_ (es & W & _ & Next & _)] Exact]. eapply IH; eassumption.
    + intros s e [_ [Same Bad]]. split; [exact Bad|]. exists xs, cap. now rewrite Same.
Qed.

Theorem layout_gather : forall E fs k, fits_evid (NELin fs k) ->
  wp (gather_source E (length fs))
    (fun s _ => exact_layout fs k (memory s) (statements fs) (length fs))
    (allocated_prefix fs k) (State (source_locals fs k) 2).
Proof.
  intros E fs k Fit. pose proof (begin_gather E fs k) as Start.
  eapply range_projection with (k := k); [| | |
    exact (layout_path E _ _ _ _ _ _ _ Fit (collection_path fs) _ _ Start (no_array fs k))];
    try reflexivity.
  eapply wp_mono; [exact (reserve_collection _ _ _ _ _ _ _ Fit Start)| |auto].
  intros s r [_ (es & W & _ & [_ [_ [Inp _]]] & _)]. exact Inp.
Qed.

(* The frame's destructor destroys live elements and releases the array.
   On leaving scope the automatic object's cell also goes away. *)
Definition release_local E := destroy_facts E ;; free_cell 0.

Lemma pop_local : forall E fs k s xs cap,
  exact_layout fs k (memory s) xs cap -> cleanup E fs k s ->
  wp (release_local E)
    (fun t _ => memory t = proof_storage fs k) (fun _ _ => False) s.
Proof.
  intros E fs k s xs cap Lay Clean. apply wp_chain.
  eapply wp_mono; [exact Clean| |intros ? ? []].
  intros [M n] r [_ [_ StateAfter]]. cbn [memory] in StateAfter.
  destruct s as [Heap idx]. cbn [memory] in Lay, StateAfter.
  destruct Lay as [|b xs cap B Positive].
  - specialize (StateAfter None 0 0 0 eq_refl). subst M.
    eapply wp_free_cell; [reflexivity|reflexivity].
  - specialize (StateAfter (Some b) (length xs) cap 0 eq_refl). subst M. destruct b as [|[|b]]; try lia.
    unfold allocated_facts, proof_storage. cbn [drop put app Nat.eqb]. rewrite Nat.eqb_refl.
    eapply wp_free_cell; [reflexivity|reflexivity].
Qed.
