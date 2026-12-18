(* Use the source allocation windows at the original call's counters.
   V tracks the two buffer objects in the representation proof. N is
   the actual validator store, which has no premise buffer yet. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferStart NativeKernelValidationSpace NativeKernelBinderTraversal NativeKernelBinderWindows
  NativeKernelValidationClock NativeKernelBinderTimed NativeKernelBinderIntervals NativeKernelBinderSlots NativeKernelBinderRequest NativeKernelBinderOutcome.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque wp external_source external_checker pop_source.

Theorem align_intervals : forall E v G cap a ops K final b,
  intervals E v G cap a ops K final b ->
  forall pl q M n V m N g,
    let p := input_slot 4 in
    below n M -> stacks_at E (State M n) (State V m) 0 1 G [] cap 0 ->
    rooted_object M p -> fetch M p = Some v -> fetch V p = Some v ->
    root q <> pl -> fetch N q = Some v -> lookup pl N = Some (Cell g (locals_value G)) ->
    wp (run_edits (source_edit_at E p) ops)
      (fun s _ => aligned E pl q ops N g a b K n (next s) None)
      (fun s d => aligned E pl q ops N g a b K n (next s) (Some d)) (State M n).
Proof.
  intros E v G cap a ops K final b Run.
  induction Run as [G cap a b Time|T path G cap ops K final a i j b At Fit Lo Paid Tail IH
    |T G cap a ops K final b Tail IH];
    intros pl q M n V m N g p B Live Obj Parent Shadow Away Arg Old.
  - apply wp_ret. exists []. split; [constructor; exact Time|]. intros f _.
    cbn [result_at length]. rewrite Nat.add_0_r, (update_self _ _ _ Old). now constructor.
  - assert (X : fetch M (subplace p path) = Some (enc_ty T)) by
      (now rewrite (read_subplace _ _ _ _ Parent)).
    assert (Y : fetch V (subplace p path) = Some (enc_ty T)) by
      (now rewrite (read_subplace _ _ _ _ Shadow)).
    assert (Z : fetch N (subplace q path) = Some (enc_ty T)) by
      (now rewrite (read_subplace _ _ _ _ Arg)).
    pose proof (ty_copies T Fit) as Copy.
    assert (Ready : settled kernel_layout binders (enc_ty T)) by
      (repeat split; try discriminate; reflexivity).
    destruct (proj1 Live 0 (Buffer 0 binders (types_of G) cap) eq_refl) as [Space [[d Frame] _]].
    change (holds binders (object_size E binders) M 0 d (types_of G) cap) in Frame.
    assert (Size : length G <= cap).
    { pose proof (holds_size _ _ _ _ _ _ _ Frame) as Len.
      unfold types_of in Len. now rewrite length_map, length_rev in Len. }
    cbn [run_edits source_edit_at]. apply wp_chain.
    eapply wp_mono; [eapply paired_wp;
      [exact (push_recorded E M n V m _ 0 0 binders (types_of G) cap _ _ _ B Live eq_refl X Y
         ltac:(congruence) Ready)
      |exact (frame_push_copy_indexed E _ _ _ _ _ _ _ _ _ _ (element_width E binders)
        Frame B X ltac:(congruence) Ready)]| |].
    + intros [D l] r [[_ [Bound [Cells [es [W [_ [Keep [Both _]]]]]]]] [Win _]].
      destruct (plan_counter _ _ _ _ _ _ _ _ _ _ _ _ _ _ Size Space Paid Old Z Win)
        as [row [Order [Len Step]]].
      pose proof (apart_from _ _ _ _ _ _ _ _ Keep) as Outside.
      pose proof (kept_capacity E 0 1 T G [] cap 0 _ _ Both) as New.
      destruct (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live Obj Cells) as [Root Same]. cbn [memory] in Same.
      assert (P : fetch D p = Some v) by (unfold fetch; now rewrite Same).
      assert (Q : fetch W p = Some v).
      { unfold fetch. rewrite (Outside (root p) ltac:(discriminate) ltac:(discriminate)). exact Shadow. }
      eapply wp_mono; [exact (IH pl q D l W _ (stack_after N pl g G T) (S g)
        Bound New Root P Q Away ltac:(unfold stack_after; now rewrite fetch_update_away)
        (update_same _ _ _ _ Old))| |];
        (intros; eapply attach_push; [exact Lo|exact Order|exact Len|exact Step|assumption]).
    + intros [D l] x [_ [Win _]].
      destruct (plan_counter _ _ _ _ _ _ _ _ _ _ _ _ _ _ Size Space Paid Old Z Win)
        as [row [Order [Len Step]]].
      exact (failed_push _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lo
        (intervals_time _ _ _ _ _ _ _ _ _ Tail) Order Len Step).
  - destruct (proj1 Live 0 (Buffer 0 binders (types_of (T :: G)) cap) eq_refl)
      as [_ [[d Frame] [old Loc]]].
    change (holds binders (object_size E binders) M 0 d (types_of (T :: G)) cap) in Frame.
    change (lookup 0 V = Some (Cell old (locals_value (T :: G)))) in Loc.
    assert (Last : types_of (T :: G) = types_of G ++ [enc_ty T]) by (symmetry; apply locals_push).
    cbn [run_edits source_edit_at]. apply wp_chain.
    eapply wp_mono; [exact (frame_pop_back_counted E _ _ M n _ _ _ _ (element_width E binders) Frame)| |].
    + intros [D l] r [_ [_ [Time Update]]]. cbn [memory next] in Time, Update.
      rewrite Last, removelast_last in Update. subst l D.
      set (D := stored binders M 0 d (types_of G) cap).
      set (W := update 0 (Cell (S old) (locals_value G)) V).
      pose proof (after_pop _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Live Frame Loc) as New.
      destruct (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live Obj
          (store_cells _ _ _ _ _ _ _ _ (types_of G) Frame)) as [Root Same]. cbn [memory] in Same.
      assert (P : fetch D p = Some v) by (unfold fetch, D; now rewrite Same).
      assert (Q : fetch W p = Some v) by
        (unfold W; rewrite fetch_update_away; [exact Shadow|discriminate]).
      eapply wp_mono; [exact (IH pl q D n W m (update pl (Cell (S g) (locals_value G)) N) (S g)
        (stored_below _ _ _ _ _ _ _ B) New Root P Q Away ltac:(now rewrite fetch_update_away)
        (update_same _ _ _ _ Old))| |]; (intros; eapply attach_pop; [exact Old|assumption]).
    + intros s x [_ [_ Bad]]. rewrite Last in Bad. symmetry in Bad. now apply app_cons_not_nil in Bad.
Qed.
