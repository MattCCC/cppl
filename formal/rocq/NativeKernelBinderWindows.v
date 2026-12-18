(* One allocator history for all of a formula's scopes. Each copied
   binder contributes a capacity check and its own copy requests. A
   pop consumes neither a checker clock tick nor an allocator entry. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferStart NativeKernelValidationSpace NativeKernelBinderTraversal.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition source_edit_at E p op :=
  match op with
  | introduce path => external_source E binders 0 (subplace p path)
  | close_scope => pop_source E
  end.

Definition checker_edit_at E f pl q op :=
  match op with
  | introduce path => external_checker (scheduled E f) pl (subplace q path)
  | close_scope => pop_checker (scheduled E f) pl
  end.

Inductive windows E : nat -> nat -> list event -> Prop :=
| no_window n : windows E n n []
| copy_window_at n m k size cap es fs :
    copy_schedule E binders size cap n m es ->
    windows E m k fs -> windows E n k (es ++ fs).

Lemma window_time : forall E size cap n m es,
  copy_schedule E binders size cap n m es -> n <= m.
Proof.
  intros E size cap n m es (i & j & tail & _ & A & B & C & _).
  pose proof (chronological_bounds _ _ _ C). lia.
Qed.

Definition replayed_edits E pl q ops V m events W x :=
  forall f, covers f m events ->
    wp (run_edits (checker_edit_at E f pl q) ops)
      (fun u _ => u = State W (m + length events) /\ x = None)
      (fun u y => u = State W (m + length events) /\ same_allocation x (Some y))
      (State V m).

Definition matched E pl pa q ops M n V m K final s x :=
  below (next s) (memory s) /\ objects_intact M (memory s) /\
  exists events W G cap,
    windows E n (next s) events /\ apart_cells pl pa V W /\
    stacks_at E s (State W (m + length events)) pl pa G [] cap 0 /\
    (x = None -> G = K /\ cap = final) /\
    replayed_edits E pl q ops V m events W x.

Local Opaque wp.

Lemma intact_root : forall M N p, objects_intact M N -> rooted_object M p -> rooted_object N p.
Proof.
  intros M N p Keep Obj. pose proof (Keep p Obj) as Eq.
  destruct Obj as [Ne Own]. split; [exact Ne|]. now rewrite Eq.
Qed.

Lemma prepend_edit : forall E pl pa q op ops M n V m M' n' V' es K final s x,
  objects_intact M M' -> apart_cells pl pa V V' ->
  (forall z fs, windows E n' z fs -> windows E n z (es ++ fs)) ->
  (forall f, covers f m es -> wp (checker_edit_at E f pl q op)
    (fun u _ => u = State V' (m + length es)) (fun _ _ => False) (State V m)) ->
  matched E pl pa q ops M' n' V' (m + length es) K final s x ->
  matched E pl pa q (op :: ops) M n V m K final s x.
Proof.
  intros E pl pa q op ops M n V m M' n' V' es K final s x Objects Outside Clock Step
    (Bound & Keep & fs & W & G & cap & Rest & Same & Live & Done & Replay).
  split; [exact Bound|]. split.
  - intros p Obj. rewrite (Keep p (intact_root _ _ _ Objects Obj)). now apply Objects.
  - exists (es ++ fs), W, G, cap. split; [exact (Clock _ _ Rest)|].
    split; [exact (apart_trans _ _ _ _ _ Outside Same)|].
    rewrite length_app, Nat.add_assoc. split; [exact Live|]. split; [exact Done|].
    intros f Plan. destruct (covers_app _ _ _ _ Plan) as [First Last].
    cbn [run_edits]. apply wp_chain. eapply wp_mono; [exact (Step _ First)| |intros ? ? []].
    intros u _ ->. rewrite length_app, Nat.add_assoc. exact (Replay f Last).
Qed.
