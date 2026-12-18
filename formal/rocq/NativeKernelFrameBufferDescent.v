(* The same two heaps are threaded through all nested pushes. Each step
   reads the next subobject of the original proposition, including when
   the binder stack has moved. Both executions stop at the first error. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition source_layers E ts p :=
  enter_layers (external_source E binders 0) ts p.
Definition checker_layers E f pl ts q :=
  enter_layers (external_checker (scheduled E f) pl) ts q.

Definition entered E pl pa ts G H cl ca p q Q M n V m s :=
  below (next s) (memory s) /\
  fetch (memory s) (innermost ts p) = Some (enc_of_prop Q) /\
  lookup (root p) (memory s) = lookup (root p) M /\
  exists es W, layer_events E (length G) cl (length ts) n (next s) es /\
    apart_cells pl pa V W /\
    fetch W (innermost ts q) = Some (enc_of_prop Q) /\
    together E s (State W (m + length es))
      (stacks pl pa (scope_after ts G) H (capacity_after ts G cl) ca) /\
    forall f, covers f m es -> wp (checker_layers E f pl ts q)
      (fun u _ => u = State W (m + length es)) (fun _ _ => False) (State V m).

Definition stopped_at E pl pa ts G H cl ca p q Q n V m s d :=
  below (next s) (memory s) /\
  exists before T rest es W, ts = before ++ T :: rest /\
    layer_events E (length G) cl (S (length before)) n (next s) es /\
    apart_cells pl pa V W /\
    fetch (memory s) (innermost before p) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
    fetch W (innermost before q) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
    together E s (State W (m + length es))
      (stacks pl pa (scope_after before G) H (capacity_after before G cl) ca) /\
    forall f, covers f m es -> wp (checker_layers E f pl ts q) (fun _ _ => False)
      (fun u e => u = State W (m + length es) /\ same_allocation (Some d) (Some e)) (State V m).

Theorem descend : forall E pl pa ts H ca Q,
  every ty_fits ts ->
  forall G cl M n V m p q,
  below n M -> together E (State M n) (State V m) (stacks pl pa G H cl ca) ->
  rooted_object M p -> root q <> pl -> root q <> pa ->
  fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  wp (source_layers E ts p)
    (fun s _ => entered E pl pa ts G H cl ca p q Q M n V m s)
    (stopped_at E pl pa ts G H cl ca p q Q n V m)
    (State M n).
Proof.
  intros E pl pa ts H ca Q Fits. induction ts as [|T ts IH];
    intros G cl M n V m p q B Live Object ZL ZA P R.
  - apply wp_ret. split; [exact B|]. split; [exact P|]. split; [reflexivity|]. exists [], V.
    split; [constructor|]. split; [intros z _ _; reflexivity|]. split; [exact R|].
    unfold capacity_after. cbn [scope_after rev app length]. rewrite Nat.add_0_r.
    rewrite Nat.max_l by exact (stack_length _ _ _ _ _ _ _ _ _ Live).
    split; [exact Live|]. intros f _. apply wp_ret. reflexivity.
  - destruct Fits as [Fit Tail].
    destruct (read_layer _ _ _ _ P) as [A BodyS].
    destruct (read_layer _ _ _ _ R) as [C BodyV].
    pose proof (ty_copies T Fit) as Ok.
    assert (Settled : settled kernel_layout binders (enc_ty T)) by
      (repeat split; try discriminate; reflexivity).
    assert (Len : length (types_of G) = length G) by
      (unfold types_of; now rewrite length_map, length_rev).
    unfold source_layers. cbn [enter_layers]. apply wp_chain.
    eapply wp_mono; [exact (push_recorded E M n V m _ 0 pl binders (types_of G) cl
      _ _ _ B Live eq_refl A C ltac:(congruence) Settled)| |].
    + intros [N l] r [_ [Bound [Cells [es [W [Order [Keep [Both Run]]]]]]]].
      cbn [next memory] in Bound, Cells, Order. rewrite Len in Order.
      pose proof (apart_from _ _ _ _ _ _ _ _ Keep) as Outside.
      pose proof (kept_capacity E pl pa T G H cl ca _ _ Both) as New.
      destruct (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live Object Cells) as [Obj Unchanged].
      assert (B1 : fetch N (body p) = Some (enc_of_prop (quantified ts Q))).
      { unfold fetch. change (root (body p)) with (root p). now rewrite Unchanged. }
      assert (B2 : fetch W (body q) = Some (enc_of_prop (quantified ts Q))).
      { unfold fetch. change (root (body q)) with (root q). now rewrite (Outside _ ZL ZA). }
      eapply wp_mono; [exact (IH Tail (T :: G) _ N l W _ (body p) (body q) Bound New Obj ZL ZA B1 B2)| |].
      * intros s _ [Bs [Goal [Preserve [fs [U [Trace [Stable [Check [Last Replay]]]]]]]]].
        split; [exact Bs|]. split; [exact Goal|].
        split; [exact (eq_trans Preserve Unchanged)|]. exists (es ++ fs), U.
        split; [eapply more_requests; [exact Order|exact Trace]|].
        split; [exact (apart_trans _ _ _ _ _ Outside Stable)|]. split; [exact Check|].
        rewrite scope_cons, capacity_cons, length_app, Nat.add_assoc. split; [exact Last|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Rest].
        unfold checker_layers. cbn [enter_layers]. apply wp_chain.
        eapply wp_mono; [exact (Run f F)| |intros ? ? []]. intros u w [-> _]. exact (Replay f Rest).
      * intros s d [Bs [before [Y [rest [fs [U [Cut [Trace [Stable [Goal [Check [Last Replay]]]]]]]]]]]].
        split; [exact Bs|]. exists (T :: before), Y, rest, (es ++ fs), U.
        split; [cbn; now rewrite Cut|]. split; [eapply more_requests; [exact Order|exact Trace]|].
        split; [exact (apart_trans _ _ _ _ _ Outside Stable)|]. split; [exact Goal|]. split; [exact Check|].
        rewrite scope_cons, capacity_cons, length_app, Nat.add_assoc. split; [exact Last|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Rest].
        unfold checker_layers. cbn [enter_layers]. apply wp_chain.
        eapply wp_mono; [exact (Run f F)| |intros ? ? []]. intros u w [-> _]. exact (Replay f Rest).
    + intros [N l] d [Same [es [Order Run]]]. cbn [memory next] in Same, Order. subst N.
      rewrite Len in Order.
      assert (Trace : layer_events E (length G) cl 1 n l es).
      { rewrite <- (app_nil_r es). eapply more_requests; [exact Order|constructor]. }
      split; [eapply below_later; [exact B|exact (proj1 (layer_bounds _ _ _ _ _ _ _ Trace))]|].
      exists [], T, ts, es, V. split; [reflexivity|]. split; [exact Trace|].
      split; [intros ? _ _; reflexivity|]. split; [exact P|]. split; [exact R|].
      unfold capacity_after. cbn [scope_after rev app]. rewrite Nat.max_l by
        exact (stack_length _ _ _ _ _ _ _ _ _ Live).
      split; [exact Live|]. intros f Cov. unfold checker_layers. cbn [enter_layers]. apply wp_chain.
      eapply wp_mono; [exact (Run f Cov)|intros ? ? []|auto].
Qed.
