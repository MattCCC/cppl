(* A source push selects a reservation and possibly a copy. Both fit
   in the interval of the corresponding successful checker push. A
   failed reservation leaves the copy counter unused. *)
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
  NativeKernelValidationClock NativeKernelBinderTimed NativeKernelBinderIntervals NativeKernelBinderSlots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma paired_wp : forall A (op : exec A) s P Q X Y,
  wp op P X s -> wp op Q Y s ->
  wp op (fun t r => P t r /\ Q t r) (fun t e => X t e /\ Y t e) s.
Proof.
  intros A op s P Q X Y [a [Run L]] [b [[j R] H]].
  exists a. split; [exact Run|]. destruct Run as [i Run].
  pose proof (R (i+j) ltac:(lia)) as Eq. rewrite (Run (i+j) ltac:(lia)) in Eq.
  injection Eq as <-. destruct a; auto.
Qed.

Lemma trace_length : forall E h x i j F q d k,
  paid_push E h x i j -> append_trace F i binders h q x d k ->
  i + k <= j /\ (d = None -> i + k = j).
Proof.
  intros E h x i j F q d k Paid Trace.
  pose proof (paid_trace _ _ _ _ _ q Paid) as Earlier.
  pose proof (paid_later _ _ _ _ _ Paid) as Lt.
  unfold append_trace in *. rewrite (proj1 Paid) in Earlier.
  destruct (serve F i 0 [Append binders (S h)]) as [e|].
  - destruct Trace as [-> Failed]. split; [lia|].
    intros ->. destruct Failed as [Bad|[[p [r [Bad _]]]|[p [r [Bad _]]]]]; discriminate.
  - destruct Earlier as [Size _]. destruct Trace as [-> _]. lia.
Qed.

Definition stack_after N pl g G T := update pl (Cell (S g) (locals_value (T :: G))) N.

Definition response E pl p N g G T i j o :=
  wp (external_checker E pl p)
    (fun s r => o = None /\ s = State (stack_after N pl g G T) j /\ r = RVal VUnit)
    (fun s e => memory s = N /\ i < next s <= j /\ same_allocation o (Some e)) (State N i).

Lemma plan_counter : forall E G cap T start stop p i j o pl N g q,
  length G <= cap -> fits_storage E binders cap ->
  paid_push E (length G) (enc_ty T) i j ->
  lookup pl N = Some (Cell g (locals_value G)) -> fetch N q = Some (enc_ty T) ->
  append_window E binders (object_size E binders) cap (S (length (types_of G)))
    (RLoc p) (enc_ty T) start stop o ->
  exists es, copy_schedule E binders (length G) cap start stop es /\ i + length es <= j /\
    forall f, covers f i es -> response (scheduled E f) pl q N g G T i j o.
Proof.
  intros E G cap T start stop p i j o pl N g q Size Space Cost Old Read Win.
  assert (Len : length (types_of G) = length G) by
    (unfold types_of; now rewrite length_map, length_rev).
  rewrite Len in Win.
  destruct (external_plan E _ i _ _ _ _ _ _ _ Size Space Win)
    as (a & b & tail & Order & _ & Run).
  set (es := (a, Some (cap - length G)) :: tail).
  exists es. split; [exists a, b, tail; exact (conj eq_refl Order)|].
  split.
  - exact (proj1 (trace_length _ _ _ _ _ _ _ _ _ Cost (Run _ q (replay_covers i es)))).
  - intros f Covers. specialize (Run f q Covers).
    destruct (trace_length _ _ _ _ _ _ _ _ _ Cost Run) as [Bound Exact].
    rewrite <- Len in Run.
    assert (Ready : settled kernel_layout binders (enc_ty T)) by
      (repeat split; try discriminate; reflexivity).
    assert (Live : copying (enc_ty T) <> CopyMoved) by
      (rewrite (proj1 (proj2 Cost)); discriminate).
    eapply wp_mono; [exact (external_copy _ N i pl g binders (types_of G) _ _ _ _ Old Read Live Ready Run)| |].
    + intros s r [Ok [-> ->]]. split; [exact Ok|]. split; [|reflexivity].
      unfold updated, types_of, stack_after, locals_value. rewrite locals_push, (Exact Ok). reflexivity.
    + intros s e [-> Bad]. split; [reflexivity|]. split; [cbn [next]; lia|exact Bad].
Qed.
