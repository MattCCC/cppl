(* The successful stack traversal leaves a concrete array with zero
   live elements. Clear it and pair it with the original checker frame
   at the generation and counter reached after validation. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement NativeKernelPublicReuse NativeKernelPublicCapacity
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma pair_empty : forall E s u cap ds L ctx lim l h V m,
  stacks_at E s u 0 1 [] [] cap 0 ->
  proof_state ds L [] [] ctx lim l h V m ->
  stacks_at E s (State V m) l h [] [] cap 0.
Proof.
  intros E s u cap ds L ctx lim l h V m [Rep Apart] [_ [_ [_ [_ [Ne [Left [Right _]]]]]]].
  pose proof (Rep 0 (Buffer 0 binders [] cap) eq_refl) as [Fit [Loc _]].
  pose proof (Rep 2 (Buffer 1 hypotheses [] 0) eq_refl) as [Empty [Prem _]].
  pose proof (proj2 (Apart 0 (Buffer 0 binders [] cap) 2 (Buffer 1 hypotheses [] 0)
    eq_refl eq_refl ltac:(discriminate))) as Sep.
  split.
  - intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
    + exact (conj Fit (conj Loc Left)).
    + exact (conj Empty (conj Prem Right)).
  - intros [|[|[|i]]] b [|[|[|j]]] d I J Different; try discriminate; try contradiction;
      injection I as <-; injection J as <-.
    + split; [exact Ne|exact Sep].
    + split; [exact (not_eq_sym Ne)|exact (separate_swap _ _ _ Sep)].
Qed.

Lemma reset_empty : forall E s u cap N l g m,
  stacks_at E s u 0 1 [] [] cap 0 ->
  wp (clear_source E)
    (fun s' _ => s' = s /\
      wp (clear_checker E l)
        (fun v _ => v = State (local_frame N l (S g)) m)
        (fun _ _ => False) (State (local_frame N l g) m))
    (fun _ _ => False) s.
Proof.
  intros E [M n] u cap N l g m Live.
  destruct (proj1 Live 0 (Buffer 0 binders [] cap) eq_refl) as [_ [[d Frame] _]].
  change (holds binders (object_size E binders) M 0 d [] cap) in Frame.
  eapply wp_mono; [exact (frame_clear_counted E _ _ M n _ _ _ _ (element_width E binders) Frame)| |auto].
  intros [W k] r [_ [T H]]. cbn [next memory] in T, H.
  rewrite (stored_self _ _ _ _ _ _ _ Frame) in H. subst k W. split; [reflexivity|].
  assert (Read : lookup l (local_frame N l g) = Some (Cell g (locals_value []))).
  { cbn [local_frame lookup]. now rewrite Nat.eqb_refl. }
  eapply wp_mono; [exact (vector_clear_spec E kernel_layout _ m _ _ binders [] Read)| |auto].
  intros v a [_ ->]. cbn [update local_frame]. now rewrite Nat.eqb_refl.
Qed.

Definition binder_pass E P := run_edits (source_edit_at E (input_slot 4)) (traversal P []).

Theorem binder_buffers : forall E ds rev L P e N l g m ctx lim,
  prop_fits P ->
  proof_state ds L [] [] ctx lim l (S m) (evidence_frame N l (S g) (S m) 0) (S (S m)) ->
  let V := fresh_checker ds rev L P e in
  let edits := traversal P [] in
  let cap := binder_peak (native_of_prop P) in
  wp (binder_pass E P)
    (fun s _ =>
      matched E 0 1 (input_slot 4) edits (fresh_source P) 5 V 6 [] cap s None /\
      below (next s) (memory s) /\ rooted_object (memory s) (input_slot 4) /\
      fetch (memory s) (input_slot 4) = Some (enc_of_prop P) /\
      wp (clear_source E)
        (fun s' _ => s' = s /\
          wp (clear_checker E l)
            (fun v _ => v = State (local_frame N l (S g)) (S m))
            (fun _ _ => False) (State (local_frame N l g) (S m)) /\
          stacks_at E s' (State (evidence_frame N l (S g) (S m) 0) (S (S m))) l (S m) [] [] cap 0)
        (fun _ _ => False) s)
    (fun s x => matched E 0 1 (input_slot 4) edits (fresh_source P) 5 V 6 [] cap s (Some x))
    (State (fresh_source P) 5).
Proof.
  intros E ds rev L P e N l g m ctx lim Fit Start V edits cap.
  destruct (spare_object 0 P) as [Object Fetch].
  eapply wp_mono; [exact (visit_history E _ _ _ _ _ _ (whole_traversal _ Fit)
    0 1 (input_slot 4) (input_slot 4) (fresh_source P) 5 V 6
    (spare_below 0 P) (fresh_stacks E ds rev L P e) Object
    ltac:(discriminate) ltac:(discriminate) Fetch eq_refl)| |auto].
  intros s val Run. split; [exact Run|].
  destruct Run as (Bound & Keep & events & W & G & size & _ & _ & Live & Done & _).
  destruct (Done eq_refl) as [-> ->]. split; [exact Bound|].
  split; [exact (intact_root _ _ _ Keep Object)|].
  split; [unfold fetch; rewrite (Keep _ Object); exact Fetch|].
  eapply wp_mono; [exact (reset_empty E _ _ _ N l g (S m) Live)| |auto].
  intros s' _ [-> Clear]. split; [reflexivity|]. split; [exact Clear|].
  exact (pair_empty _ _ _ _ _ _ _ _ _ _ _ _ Live Start).
Qed.
