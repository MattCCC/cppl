(* Replay cannot understate the size reached by any prefix or leave a
   binder live after a closed traversal. *)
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

Fixpoint bounds_after (ops : list binder_edit) (height cap : nat) : option (nat * nat) :=
  match ops with
  | [] => Some (height, cap)
  | introduce _ :: rest => bounds_after rest (S height) (Nat.max cap (S height))
  | close_scope :: rest =>
      match height with
      | 0 => None
      | S h => bounds_after rest h cap
      end
  end.

Lemma exact_bounds : forall v G cap ops H final,
  visits v G cap ops H final -> bounds_after ops (length G) cap = Some (length H, final).
Proof. intros v G cap ops H final Run. induction Run; auto. Qed.

Theorem closed_bounds : forall P H final, prop_fits P ->
  visits (enc_of_prop P) [] 0 (traversal P []) H final ->
  H = [] /\ final = binder_peak (native_of_prop P).
Proof.
  intros P H final Fit Run. apply exact_bounds in Run.
  rewrite (exact_bounds _ _ _ _ _ _ (whole_traversal _ Fit)) in Run.
  destruct H; inversion Run; auto.
Qed.

Example siblings_reuse : forall T U, ty_fits T -> ty_fits U ->
  let P := PAnd (PAll T PFalse) (PEx U PFalse) in
  visits (enc_of_prop P) [] 0 (traversal P []) [] 1.
Proof.
  intros T U FT FU P. exact (whole_traversal P (conj (conj FT I) (conj FU I))).
Qed.

Example nested_grows : forall T U, ty_fits T -> ty_fits U ->
  let P := PEx T (PAll U PFalse) in
  visits (enc_of_prop P) [] 0 (traversal P []) [] 2.
Proof. intros T U FT FU P. exact (whole_traversal P (conj FT (conj FU I))). Qed.

Example nested_cannot_reuse : forall T U,
  let P := PEx T (PAll U PFalse) in
  ~ visits (enc_of_prop P) [] 0 (traversal P []) [] 1.
Proof. intros T U P Run. apply exact_bounds in Run. discriminate. Qed.

Example empty_cannot_pop : forall v, ~ visits v [] 0 [close_scope] [] 0.
Proof. intros v Run. apply exact_bounds in Run. discriminate. Qed.

Example missing_close : forall T,
  ~ visits (enc_of_prop (PEx T PFalse)) [] 0 [introduce (binder_path [] 6)] [] 1.
Proof. intros T Run. apply exact_bounds in Run. discriminate. Qed.

Example wrong_variant : forall T,
  ~ visits (enc_of_prop (PEx T PFalse)) [] 0 [introduce (binder_path [] 1); close_scope] [] 1.
Proof. intros T Run. inversion Run. discriminate. Qed.
