(* Align formula paths, capacity, and the intervals extracted from the
   accepted validator. Intervening calls need not have zero cost. *)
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
  NativeKernelValidationClock NativeKernelBinderTimed.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive intervals (E : platform) (v : value) :
    list ty -> nat -> nat -> list binder_edit -> list ty -> nat -> nat -> Prop :=
| idle G cap n m :
    n <= m -> intervals E v G cap n [] G cap m
| push_at T path G cap ops H final n i j m :
    path_get path v = Some (enc_ty T) -> ty_fits T ->
    n <= i -> paid_push E (length G) (enc_ty T) i j ->
    intervals E v (T :: G) (Nat.max cap (S (length G))) j ops H final m ->
    intervals E v G cap n (introduce path :: ops) H final m
| pop_at T G cap n ops H final m :
    intervals E v G cap n ops H final m ->
    intervals E v (T :: G) cap n (close_scope :: ops) H final m.

Lemma intervals_start : forall E v G cap n ops H final m,
  intervals E v G cap n ops H final m ->
  forall k, k <= n -> intervals E v G cap k ops H final m.
Proof.
  intros E v G cap n ops H final m X. induction X; intros k Bound.
  - constructor. lia.
  - eapply push_at; [eassumption|assumption| |eassumption|eassumption]. lia.
  - apply pop_at. auto.
Qed.

Lemma intervals_join : forall E v G cap n xs H mid i,
  intervals E v G cap n xs H mid i ->
  forall ys K final m, intervals E v H mid i ys K final m ->
    intervals E v G cap n (xs ++ ys) K final m.
Proof.
  intros E v G cap n xs H mid i X. induction X; intros ys K stop k Y; cbn [app].
  - eapply intervals_start; eassumption.
  - eapply push_at; eauto.
  - apply pop_at. auto.
Qed.

Lemma intervals_time : forall E v G cap n ops H final m,
  intervals E v G cap n ops H final m -> n <= m.
Proof.
  intros E v G cap n ops H final m Run. induction Run; try assumption.
  match goal with Cost : paid_push _ _ _ _ _ |- _ => apply paid_later in Cost end. lia.
Qed.

Theorem issued_intervals : forall E P path v G cap n m,
  prop_fits P -> path_get path v = Some (enc_of_prop P) ->
  length G <= cap -> issued E (native_of_prop P) (length G) n m ->
  intervals E v G cap n (traversal P path) G (required P G cap) m.
Proof.
  intros E P. induction P as [|T P IH|T P IH|A IA B IB|A IA B IB|A IA B IB|];
    intros path v G cap n m Fit At Size Run; cbn [issued native_of_prop] in Run.
  1,7: unfold required; cbn [native_of_prop binder_peak]; rewrite Nat.add_0_r, Nat.max_l by lia;
       constructor; exact Run.
  1,2: destruct Fit as [FT FP]; destruct Run as [i [j [Lo [Cost Rest]]]];
    cbn [traversal]; eapply push_at with (T := T);
    [unfold binder_path; rewrite path_get_app, At; reflexivity|exact FT|exact Lo|exact Cost|].
  1,2: unfold required at 1; cbn [native_of_prop binder_peak]; rewrite <- (entering_capacity G T P);
    eapply intervals_join; [apply IH; [exact FP|unfold child_path; rewrite path_get_app, At; reflexivity
      |cbn; lia|exact Rest]|apply pop_at; constructor; lia].
  all: destruct Fit as [FA FB]; destruct Run as [i [Left Right]];
    cbn [traversal]; unfold required at 1; cbn [native_of_prop binder_peak];
    rewrite <- sibling_capacity; eapply intervals_join;
    [apply IA; [exact FA|unfold child_path; rewrite path_get_app, At; reflexivity|exact Size|exact Left]
    |apply IB; [exact FB|unfold child_path; rewrite path_get_app, At; reflexivity|unfold required; lia|exact Right]].
Qed.
