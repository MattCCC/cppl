(* The goal lives outside both buffers. The empty premise buffer is
   reserved here as a separate slot and stays unused until validation
   has returned. Neither stack has allocated an array on entry. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition fresh_source P : heap :=
  [(0, Cell 0 (frame None 0 0)); (2, Cell 0 (frame None 0 0)); (4, Cell 0 (enc_of_prop P))].

Definition fresh_checker ds revision L P e : heap :=
  [(0, Cell 0 (locals_value [])); (1, Cell 0 (premises_value []));
   (2, Cell 0 (enc_context ds revision)); (3, Cell 0 (enc_limits L));
   (4, Cell 0 (enc_of_prop P)); (5, Cell 0 (enc_evid e))].

Definition input_slot (i : nat) := Place i (Some 0) [].
Definition input_ref i := RLoc (input_slot i).

Lemma fresh_stacks : forall E ds revision L P e,
  stacks_at E (State (fresh_source P) 5) (State (fresh_checker ds revision L P e) 6)
    0 1 [] [] 0 0.
Proof.
  intros E ds rev L P e. set (M := fresh_source P). set (V := fresh_checker ds rev L P e).
  assert (Sep : separate M 0 2).
  { intros z _ Z. assert (O : points M 2 None) by (exists 0, 0, 0; reflexivity).
    discriminate (points_unique _ _ _ _ O Z). }
  split.
  - intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
    + exact (empty_buffer E binders M 5 0 0 V 6 0 0 eq_refl eq_refl).
    + exact (empty_buffer E hypotheses M 5 2 0 V 6 1 0 eq_refl eq_refl).
  - intros [|[|[|i]]] b [|[|[|j]]] d I J Ne; try discriminate; try contradiction;
      injection I as <-; injection J as <-.
    + split; [discriminate|exact Sep].
    + split; [discriminate|exact (separate_swap _ _ _ Sep)].
Qed.

Lemma fresh_inputs : forall ds revision L P e,
  context_fits ds -> limits_fit L -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  below 5 (fresh_source P) /\ rooted_object (fresh_source P) (input_slot 4) /\
  proof_state ds L [] [] (input_ref 2) (input_ref 3) 0 1 (fresh_checker ds revision L P e) 6.
Proof.
  intros ds rev L P e C D Depth. split.
  - unfold fresh_source. repeat (apply below_cons; [|lia]). apply below_nil.
  - split.
    + split; [discriminate|]. exists 0, C_Proposition, [(F_node, enc_prop_node (native_of_prop P))]. reflexivity.
    + split.
      * unfold fresh_checker. repeat (apply below_cons; [|lia]). apply below_nil.
      * split; [split; [exact C|now exists rev]|].
        split; [split; [exact D|reflexivity]|]. split; [exact Depth|].
        split; [discriminate|]. split; [now exists 0|]. split; [now exists 0|].
        unfold fits_size, input_ref, input_slot. cbn. repeat split; lia.
Qed.

Definition clear_source E :=
  frame_run E binders (object_size E binders) fb_clear [RLoc (at_cell 0)].
Definition clear_checker policy pl := call_method policy kernel_layout MClear (RLoc (at_cell pl)) [].

(* The last normal pop has already removed all locals. The source keeps
   its backing array. The checker invalidates the old generation even
   for an empty vector and leaves the other arguments untouched. *)
Theorem clear_restored : forall E policy ds L pc pd pl pa V m cl s t,
  restored E ds L [] [] pc pd pl pa V m cl 0 s t ->
  wp (clear_source E)
    (fun s' r => s' = s /\ r = RVal VUnit /\
       wp (clear_checker policy pl)
         (fun u w => next u = next t /\ w = RVal VUnit /\
           restored E ds L [] [] pc pd pl pa V m cl 0 s' u)
         (fun _ _ => False) t)
    (fun _ _ => False) s.
Proof.
  intros E policy ds L pc pd pl pa V m cl [M n] [W k] [B [Live [Time [Keep Start]]]].
  destruct (proj1 Live 0 (Buffer pl binders [] cl) eq_refl) as [_ [[d Frame] [g Vec]]].
  change (holds binders (object_size E binders) M 0 d [] cl) in Frame.
  change (lookup pl W = Some (Cell g (locals_value []))) in Vec.
  pose proof Start as [_ [_ [_ [_ [_ [_ [[h Assumed] _]]]]]]].
  eapply wp_mono; [exact (frame_clear_counted E _ _ M n _ _ _ _ (element_width E binders) Frame)| |auto].
  intros [N j] r [-> [T H]]. cbn [next memory] in T, H.
  rewrite (stored_self _ _ _ _ _ _ _ Frame) in H. subst j N.
  split; [reflexivity|]. split; [reflexivity|].
  eapply wp_mono; [exact (vector_clear_spec policy kernel_layout W k pl g binders [] Vec)| |auto].
  intros u a [-> ->]. split; [reflexivity|]. split; [reflexivity|].
  set (U := update pl (Cell (S g) (locals_value [])) W).
  assert (F : framed W pl pa (locals_value []) (premises_value []) (State U k)).
  { exists (S g), h. cbn [memory] in Assumed. now rewrite (update_self _ _ _ Assumed). }
  pose proof (retag_stacks _ _ _ _ _ _ _ _ _ _ _ Live F) as New.
  pose proof (framed_outside _ _ _ _ _ _ F) as Stable.
  split; [exact B|]. split; [exact New|]. split; [exact Time|].
  split; [exact (apart_trans _ _ _ _ _ Keep Stable)|].
  exact (resume_state E ds L [] [] pc pd pl pa W k _ U k [] [] cl 0 Start (le_n k)
    (apart_preserved pl pa [] [] _ _ Stable) New I I).
Qed.
