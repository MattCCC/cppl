(* Replay the captured push and pop methods for a depth-first traversal.
   At the first thrown copy or growth, both machines retain the same
   previously live binders. No sibling executes after the exception. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferStart NativeKernelValidationSpace NativeKernelBinderTraversal NativeKernelBinderWindows.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque wp external_source external_checker pop_source.

Theorem visit_history : forall E v G cap ops K final,
  visits v G cap ops K final ->
  forall pl pa p q M n V m,
    below n M -> stacks_at E (State M n) (State V m) pl pa G [] cap 0 ->
    rooted_object M p -> root q <> pl -> root q <> pa ->
    fetch M p = Some v -> fetch V q = Some v ->
    wp (run_edits (source_edit_at E p) ops)
      (fun s _ => matched E pl pa q ops M n V m K final s None)
      (fun s x => matched E pl pa q ops M n V m K final s (Some x)) (State M n).
Proof.
  intros E v G cap ops K final Visits.
  induction Visits as [G cap|T path G cap ops K final Read Fit _ IH|T G cap ops K final _ IH];
    intros pl pa p q M n V m B Live Obj L A Parent Goal.
  - apply wp_ret. split; [exact B|]. split; [intros ? ?; reflexivity|].
    exists [], V, G, cap. split; [constructor|]. split; [intros ? ? ?; reflexivity|].
    cbn [length]. rewrite Nat.add_0_r. split; [exact Live|]. split; [auto|].
    intros f _. apply wp_ret. cbn. now rewrite Nat.add_0_r.
  - assert (X : fetch M (subplace p path) = Some (enc_ty T)) by
      (now rewrite (read_subplace _ _ _ _ Parent)).
    assert (Y : fetch V (subplace q path) = Some (enc_ty T)) by
      (now rewrite (read_subplace _ _ _ _ Goal)).
    pose proof (ty_copies T Fit) as Copy.
    assert (Ready : settled kernel_layout binders (enc_ty T)) by
      (repeat split; try discriminate; reflexivity).
    cbn [run_edits source_edit_at]. apply wp_chain.
    eapply wp_mono; [exact (push_recorded E M n V m _ 0 pl binders (types_of G) cap
      _ _ _ B Live eq_refl X Y ltac:(congruence) Ready)| |].
    + intros [N l] r [_ [Bound [Cells [es [W [Order [Keep [Both Run]]]]]]]].
      pose proof (apart_from _ _ _ _ _ _ _ _ Keep) as Outside.
      pose proof (kept_capacity E pl pa T G [] cap 0 _ _ Both) as New.
      assert (Intact : objects_intact M N).
      { intros b O. exact (proj2 (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live O Cells)). }
      assert (P : fetch N p = Some v) by (unfold fetch; now rewrite (Intact p Obj)).
      assert (Q : fetch W q = Some v) by (unfold fetch; now rewrite (Outside _ L A)).
      assert (Combine : forall s x,
        matched E pl pa q ops N l W (m + length es) K final s x ->
        matched E pl pa q (introduce path :: ops) M n V m K final s x).
      { intros s x. eapply prepend_edit; [exact Intact|exact Outside| |].
        - intros z fs Rest. eapply copy_window_at; [exact Order|exact Rest].
        - intros f Covers. eapply wp_mono; [exact (Run _ Covers)| |auto]. intros u w [Eq _]. exact Eq. }
      eapply wp_mono; [exact (IH _ _ p q N l W _ Bound New (intact_root _ _ _ Intact Obj) L A P Q)| |];
        intros; apply Combine; assumption.
    + intros [N l] x [Same [es [Order Run]]]. cbn [memory next] in Same, Order. subst N.
      split; [eapply below_later; [exact B | exact (window_time _ _ _ _ _ _ Order)]|].
      split; [intros ? ?; reflexivity|]. exists es, V, G, cap.
      split; [rewrite <- (app_nil_r es); eapply copy_window_at; [exact Order|constructor]|].
      split; [intros ? ? ?; reflexivity|]. split; [exact Live|]. split; [discriminate|].
      intros f Plan. cbn [run_edits checker_edit_at]. apply wp_chain.
      eapply wp_mono; [exact (Run _ Plan)|intros ? ? []|auto].
  - destruct (proj1 Live 0 (Buffer pl binders (types_of (T :: G)) cap) eq_refl) as [_ [[d Frame] [g Old]]].
    change (holds binders (object_size E binders) M 0 d (types_of (T :: G)) cap) in Frame.
    change (lookup pl V = Some (Cell g (locals_value (T :: G)))) in Old.
    assert (Last : types_of (T :: G) = types_of G ++ [enc_ty T]) by (symmetry; apply locals_push).
    cbn [run_edits source_edit_at]. apply wp_chain.
    eapply wp_mono; [exact (frame_pop_back_counted E _ _ M n _ _ _ _ (element_width E binders) Frame)| |].
    + intros [N l] r [_ [_ [Time Update]]]. cbn [memory next] in Time, Update.
      rewrite Last, removelast_last in Update. subst l N.
      set (N := stored binders M 0 d (types_of G) cap).
      set (W := update pl (Cell (S g) (locals_value G)) V).
      pose proof (after_pop _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Live Frame Old) as New.
      assert (Intact : objects_intact M N).
      { intros b O. exact (proj2 (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live O
          (store_cells _ _ _ _ _ _ _ _ (types_of G) Frame))). }
      assert (Outside : apart_cells pl pa V W) by (intros z D _; now apply lookup_update_other).
      assert (P : fetch N p = Some v) by (unfold fetch; now rewrite (Intact p Obj)).
      assert (Q : fetch W q = Some v) by (unfold fetch; now rewrite (Outside _ L A)).
      assert (Combine : forall s x,
        matched E pl pa q ops N n W m K final s x ->
        matched E pl pa q (close_scope :: ops) M n V m K final s x).
      { intros s x Done. eapply prepend_edit with (es := []) (n' := n) (V' := W);
          [exact Intact|exact Outside|auto| |cbn; now rewrite Nat.add_0_r].
        intros f _. cbn [length checker_edit_at]. rewrite Nat.add_0_r.
        eapply wp_pop_locals; [exact Old|reflexivity]. }
      eapply wp_mono; [exact (IH _ _ p q N n W m (stored_below _ _ _ _ _ _ _ B)
        New (intact_root _ _ _ Intact Obj) L A P Q)| |]; intros; apply Combine; assumption.
    + intros s x [_ [_ Bad]]. rewrite Last in Bad. symmetry in Bad. now apply app_cons_not_nil in Bad.
Qed.
