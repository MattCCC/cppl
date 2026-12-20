From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
From CppL Require Import NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelObjects NativeKernelEncoding NativeKernelChecker.
From CppL Require Import NativeKernelTrees NativeKernelInterface NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend.
From CppL Require Import NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence.
From CppL Require Import NativeKernelFrameBufferCopy NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers.
From CppL Require Import NativeKernelFrameBufferDescent.
From CppL Require Import NativeKernelBufferStacks NativeKernelFrameBufferReturn NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelStackBacking.
From CppL Require Import NativeKernelStackUnwind NativeKernelBufferStackRoom NativeKernelStackRetention.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque frame_run.

(* Intersect contracts on the same invocation, including the raised
   case. Different budgets for the two derivations are harmless. *)
Theorem paired_posts : forall A (op : exec A) s (P Q : state -> A -> Prop)
  (X Y : state -> exception_kind -> Prop),
  wp op P X s -> wp op Q Y s ->
  wp op (fun t a => P t a /\ Q t a) (fun t x => X t x /\ Y t x) s.
Proof.
  intros * [a [[i First] Left]] [b [[j Second] Right]].
  pose proof (First (Nat.max i j) (Nat.le_max_l i j)) as Eq.
  rewrite (Second _ (Nat.le_max_r i j)) in Eq. injection Eq as ->.
  exists a. split;[now exists i|]. destruct a; try exact Left; exact (conj Left Right).
Qed.

Theorem push_within : forall E M n t pl pa G H cl ca p T,
  below n M -> stacks_at E (State M n) t pl pa G H cl ca -> length G < cl ->
  fetch M p = Some (enc_ty T) -> ty_fits T ->
  wp (external_source E binders 0 p)
    (fun s _ => same_backing M (memory s))
    (fun s _ => memory s = M) (State M n).
Proof.
  intros * B Both Spare Read Fits.
  destruct (proj1 Both 0 (Buffer pl binders (types_of G) cl) eq_refl) as [_ [[d Live] _]].
  change (holds binders (object_size E binders) M 0 d (types_of G) cl) in Live.
  assert (Len : length (types_of G) = length G) by
    (unfold types_of; now rewrite length_map, length_rev).
  assert (Settled : settled kernel_layout binders (enc_ty T)) by
    (repeat split; try discriminate; reflexivity).
  pose proof (ty_copies T Fits) as Copy.
  eapply wp_mono;[exact (frame_push_copy_spec E _ _ M n 0 d _ _ p (enc_ty T)
    (element_width E binders) Live B Read ltac:(congruence) Settled)| |].
  - intros s r [_ [_ [[_ New]|[Full _]]]];[|lia].
    rewrite New. exact (local_rewrite _ _ _ _ _ _ _ _ _ _ _ _ Both Live).
  - intros s x [_ [Same _]]. exact Same.
Qed.

Theorem fill_backing : forall E pl pa ts H ca Q,
  every ty_fits ts ->
  forall G cl M n V m p q,
  length G + length ts <= cl ->
  below n M -> stacks_at E (State M n) (State V m) pl pa G H cl ca ->
  rooted_object M p -> root q <> pl -> root q <> pa ->
  fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  wp (source_layers E ts p)
    (fun s _ => same_backing M (memory s))
    (fun s _ => same_backing M (memory s)) (State M n).
Proof.
  intros E pl pa ts H ca Q Fits. induction ts as [|T ts IH];
    intros G cl M n V m p q Space B Live Object ZL ZA P R.
  - apply wp_ret. exact (conj eq_refl eq_refl).
  - destruct Fits as [Fit Tail]. cbn [length] in Space.
    destruct (read_layer _ _ _ _ P) as [A BodyS].
    destruct (read_layer _ _ _ _ R) as [C BodyV].
    pose proof (ty_copies T Fit) as Ok.
    assert (Settled : settled kernel_layout binders (enc_ty T)) by
      (repeat split; try discriminate; reflexivity).
    unfold source_layers. cbn [enter_layers]. apply wp_chain.
    eapply wp_mono; [exact (paired_posts _ _ _ _ _ _ _
      (push_recorded E M n V m _ 0 pl binders (types_of G) cl
        _ _ _ B Live eq_refl A C ltac:(congruence) Settled)
      (push_within _ _ _ _ _ _ _ _ _ _ _ _ B Live ltac:(lia) A Fit))| |].
    + intros [N l] r [[_ [Bound [Cells [es [W [_ [Keep [Both _]]]]]]]] Same].
      cbn [next memory] in Bound, Cells, Same.
      pose proof (apart_from _ _ _ _ _ _ _ _ Keep) as Outside.
      pose proof (kept_capacity E pl pa T G H cl ca _ _ Both) as New.
      rewrite Nat.max_l in New by lia.
      destruct (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Live Object Cells) as [Obj Unchanged].
      assert (B1 : fetch N (body p) = Some (enc_of_prop (quantified ts Q))).
      { unfold fetch. change (root (body p)) with (root p). now rewrite Unchanged. }
      assert (B2 : fetch W (body q) = Some (enc_of_prop (quantified ts Q))).
      { unfold fetch. change (root (body q)) with (root q). now rewrite (Outside _ ZL ZA). }
      eapply wp_mono;[exact (IH Tail (T::G) cl N l W _ (body p) (body q)
        ltac:(cbn [length];lia) Bound New Obj ZL ZA B1 B2)| |].
      * intros s v Last. exact (backing_chain _ _ _ Same Last).
      * intros s x Last. exact (backing_chain _ _ _ Same Last).
    + intros s x [_ Same]. rewrite Same. exact (conj eq_refl eq_refl).
Qed.
