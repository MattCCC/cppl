(* Replay the stack part of the call on the original checker heap.
   Only time can advance between edits. In particular these gaps
   cannot change an argument, a binder slot or its generation. *)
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
  NativeKernelValidationClock.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition stack_action E pl q op :=
  match op with
  | introduce path => external_checker E pl (subplace q path)
  | close_scope => pop_checker E pl
  end.

Inductive timed (E : platform) (pl : nat) (q : place) :
    list binder_edit -> state -> state -> Prop :=
| elapsed N n m : n <= m -> timed E pl q [] (State N n) (State N m)
| performed op ops N n i s t :
    n <= i ->
    wp (stack_action E pl q op) (fun u r => u = s /\ r = RVal VUnit)
      (fun _ _ => False) (State N i) ->
    timed E pl q ops s t ->
    timed E pl q (op :: ops) (State N n) t.

Lemma timed_before : forall E pl q ops N n t,
  timed E pl q ops (State N n) t ->
  forall l, l <= n -> timed E pl q ops (State N l) t.
Proof.
  intros E pl q ops N n t Trace l Lt. inversion Trace; subst.
  - constructor. lia.
  - eapply performed; [|eassumption|eassumption]. lia.
Qed.

Lemma timed_app : forall E pl q xs s t,
  timed E pl q xs s t ->
  forall ys u, timed E pl q ys t u -> timed E pl q (xs ++ ys) s u.
Proof.
  intros E pl q xs s t Left. induction Left; intros ys u Right; cbn [app].
  - eapply timed_before; eassumption.
  - eapply performed; eauto.
Qed.

Lemma paid_trace : forall E h x i j q, paid_push E h x i j ->
  append_trace E i binders h q x None (j - i).
Proof.
  intros E h x i j q [Reserve [Ready Copy]].
  unfold append_trace, copy_tick, into_result. rewrite Reserve, Ready.
  destruct (owns_storage x); intuition lia.
Qed.

Lemma timed_push : forall E N pl g G q path T i j,
  lookup pl N = Some (Cell g (locals_value G)) ->
  fetch N (subplace q path) = Some (enc_ty T) ->
  paid_push E (length G) (enc_ty T) i j ->
  wp (stack_action E pl q (introduce path))
    (fun s r => s = State (update pl (Cell (S g) (locals_value (T :: G))) N) j /\ r = RVal VUnit)
    (fun _ _ => False) (State N i).
Proof.
  intros E N pl g G q path T i j Old Read Paid.
  pose proof (paid_trace _ _ _ _ _ (subplace q path) Paid) as Trace.
  assert (Ready : settled kernel_layout binders (enc_ty T)) by
    (repeat split; try discriminate; reflexivity).
  assert (Live : copying (enc_ty T) <> CopyMoved) by
    (rewrite (proj1 (proj2 Paid)); discriminate).
  replace (length G) with (length (types_of G)) in Trace by
    (unfold types_of; now rewrite length_map, length_rev).
  eapply wp_mono; [exact (external_copy E N i pl g binders (types_of G) _ _ None _
    Old Read Live Ready Trace)| |].
  - intros s r [_ [-> ->]]. split; [|reflexivity].
    unfold updated, types_of. rewrite locals_push.
    pose proof (paid_later _ _ _ _ _ Paid). replace (i + (j-i)) with j by lia. reflexivity.
  - intros s e [_ [Bad|[[p [r [Bad _]]]|[p [r [Bad _]]]]]]; discriminate.
Qed.

Lemma change_count : forall P path,
  length (traversal P path) = binder_changes (native_of_prop P).
Proof.
  induction P; intros path; cbn [traversal binder_changes native_of_prop length];
    rewrite ?length_app, ?IHP, ?IHP1, ?IHP2; cbn [length]; lia.
Qed.

Theorem timed_traversal : forall E P path v q pl N G g n m,
  path_get path v = Some (enc_of_prop P) ->
  fetch N q = Some v -> root q <> pl ->
  lookup pl N = Some (Cell g (locals_value G)) ->
  issued E (native_of_prop P) (length G) n m ->
  timed E pl q (traversal P path) (State N n)
    (State (update pl (Cell (g + binder_changes (native_of_prop P)) (locals_value G)) N) m).
Proof.
  intros E P. induction P as [|T P IH|T P IH|A IA B IB|A IA B IB|A IA B IB|];
    intros path v q pl N G g n m At Read Apart Old Paid;
    cbn [traversal native_of_prop binder_changes issued] in *.
  1,7: rewrite Nat.add_0_r, (update_self _ _ _ Old); now constructor.
  1,2: destruct Paid as [i [j [Lo [Cost Body]]]];
    eapply performed; [exact Lo|eapply timed_push; [exact Old|
      rewrite (read_subplace _ _ _ _ Read); unfold binder_path; rewrite path_get_app, At; reflexivity|exact Cost]|];
    eapply timed_app; [eapply IH with (G := T :: G) (v := v);
      [unfold child_path; rewrite path_get_app, At; reflexivity|
       rewrite fetch_update_away; assumption|exact Apart|eapply update_same; exact Old|exact Body]|];
    eapply performed; [apply le_n|eapply wp_pop_locals; [eapply update_same; eapply update_same; exact Old|split; reflexivity]|];
    rewrite !update_update; replace (S (S g + binder_changes (native_of_prop P)))
       with (g + S (S (binder_changes (native_of_prop P)))) by lia;
    constructor; lia.
  all: destruct Paid as [i [Left Right]]; eapply timed_app;
    [eapply IA with (v := v);
      [unfold child_path; rewrite path_get_app, At; reflexivity|exact Read|exact Apart|exact Old|exact Left]|].
  all: rewrite Nat.add_assoc; rewrite <- (update_update pl
      (Cell (g + binder_changes (native_of_prop A) + binder_changes (native_of_prop B)) (locals_value G))
      (Cell (g + binder_changes (native_of_prop A)) (locals_value G)) N);
    eapply IB with (v := v);
      [unfold child_path; rewrite path_get_app, At; reflexivity|
       rewrite fetch_update_away; assumption|exact Apart|eapply update_same; exact Old|exact Right].
Qed.
