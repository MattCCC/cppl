(* A source exception corresponds to a completed prefix followed by
   a failing checker push. No subsequent operation may be required.
   All positions use the original parameter heap and clock. *)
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
  NativeKernelValidationClock NativeKernelBinderTimed NativeKernelBinderIntervals NativeKernelBinderSlots NativeKernelBinderRequest.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition interrupted E pl q ops N a b d :=
  exists prefix path rest M i,
    ops = prefix ++ introduce path :: rest /\
    timed E pl q prefix (State N a) (State M i) /\
    wp (stack_action E pl q (introduce path))
      (fun _ _ => False)
      (fun s e => memory s = M /\ i < next s <= b /\ same_allocation (Some d) (Some e))
      (State M i).

Definition result_at E pl q ops N g a b K o :=
  match o with
  | None => timed E pl q ops (State N a)
      (State (update pl (Cell (g + length ops) (locals_value K)) N) b)
  | Some d => interrupted E pl q ops N a b d
  end.

Definition aligned E pl q ops N g a b K start stop o :=
  exists xs, sparse E start stop a b xs /\
    forall f, assigned f xs -> result_at (scheduled E f) pl q ops N g a b K o.

Lemma attach : forall E pl q op ops N g a i U j b K o,
  a <= i ->
  wp (stack_action E pl q op)
    (fun s r => s = State (update pl (Cell (S g) (locals_value U)) N) j /\ r = RVal VUnit)
    (fun _ _ => False) (State N i) ->
  result_at E pl q ops (update pl (Cell (S g) (locals_value U)) N) (S g) j b K o ->
  result_at E pl q (op :: ops) N g a b K o.
Proof.
  intros E pl q op ops N g a i U j b K [d|] Before Step Rest.
  - destruct Rest as (prefix & path & suffix & M & u & Eq & Run & Fail).
    exists (op :: prefix), path, suffix, M, u.
    split; [now rewrite Eq|]. split; [eapply performed; eassumption|exact Fail].
  - cbn [result_at] in *. rewrite update_update in Rest.
    cbn [length]. rewrite Nat.add_succ_r. eapply performed; [exact Before|exact Step|exact Rest].
Qed.

Lemma attach_push : forall E pl q path ops N g G T a i j b K n m z es o,
  a <= i -> copy_schedule E binders (length G) z n m es ->
  i + length es <= j ->
  (forall f, covers f i es ->
    response (scheduled E f) pl (subplace q path) N g G T i j None) ->
  forall stop, aligned E pl q ops (stack_after N pl g G T) (S g) j b K m stop o ->
    aligned E pl q (introduce path :: ops) N g a b K n stop o.
Proof.
  intros E pl q path ops N g G T a i j b K n m z es o Lo Plan Fit Step stop [xs [Order Replay]].
  exists ((i, es) :: xs). split.
  - eapply at_counter; [exact Lo|exact Plan|eapply sparse_earlier; eassumption].
  - intros f [First Later]. eapply attach; [exact Lo| |exact (Replay _ Later)].
    eapply wp_mono; [exact (Step f First)|intros s r [_ Yes]; exact Yes|].
    intros s x [_ [_ [Bad|[[p [r [Bad _]]]|[p [r [Bad _]]]]]]]; discriminate.
Qed.

Lemma failed_push : forall E pl q path ops N g G T a i j b K n m z es d,
  a <= i -> j <= b -> copy_schedule E binders (length G) z n m es ->
  i + length es <= j ->
  (forall f, covers f i es ->
    response (scheduled E f) pl (subplace q path) N g G T i j (Some d)) ->
  aligned E pl q (introduce path :: ops) N g a b K n m (Some d).
Proof.
  intros E pl q path ops N g G T a i j b K n m z es d Lo Hi Plan Fit Step.
  exists [(i, es)]. split.
  - eapply at_counter; [exact Lo|exact Plan|constructor; lia].
  - intros f [First _]. exists [], path, ops, N, i. split; [reflexivity|].
    split; [now constructor|]. eapply wp_mono; [exact (Step f First)| |].
    + intros s r [Bad _]. discriminate.
    + intros s x [Same [Time Bad]]. split; [exact Same|]. split; [lia|exact Bad].
Qed.

Lemma attach_pop : forall E pl q ops N g G T a b K n m o,
  lookup pl N = Some (Cell g (locals_value (T :: G))) ->
  aligned E pl q ops (update pl (Cell (S g) (locals_value G)) N) (S g) a b K n m o ->
  aligned E pl q (close_scope :: ops) N g a b K n m o.
Proof.
  intros E pl q ops N g G T a b K n m o Old [xs [Order Replay]].
  exists xs. split; [exact Order|]. intros f Plan.
  eapply attach; [apply le_n| |exact (Replay f Plan)].
  eapply wp_pop_locals; [exact Old|split; reflexivity].
Qed.
