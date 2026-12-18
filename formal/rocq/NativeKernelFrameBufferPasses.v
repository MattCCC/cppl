(* The same goal, proof and limits drive the two passes. Replay starts
   with empty stacks and retains the capacity from validation. The
   simulated operations are the matching universal prefix. Both leaf
   calls still use the checker's primitives. *)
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
  NativeKernelFrameBufferPublication.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Keep conversion at the boundary of the execution specifications. *)
Local Opaque kernel wp next_check checker_layers source_layers
  nested_run stopped_at enc_of_prop enc_evid validation_path checked_under checks
  signature_of peel evid_of_native native_of_prop.

Lemma prefix_capacity : forall ts, capacity_after ts [] 0 = length ts /\
  capacity_after ts [] (length ts) = length ts.
Proof.
  intros ts. unfold capacity_after, scope_after. rewrite app_nil_r, length_rev. lia.
Qed.

Definition evidence_path E ds L ts Q e s t :=
  let p := input_slot 4 in
  let V := memory t in
  let m := next t in
  wp (source_layers E ts p)
    (fun s' _ => nested_run E ds L [] [] (input_ref 2) (input_ref 3) 0 1 V m
      ts (length ts) 0 p p (input_slot 5) Q e 0 (next s) s')
    (stopped_at E 0 1 ts [] [] (length ts) 0 p p Q (next s) V m)
    s.

Definition both_passes E ds revision L ts Q e :=
  let P := quantified ts Q in
  let k := introductions ts e in
  validation_path E ds revision L ts Q k /\
  forall s t, ready_goal E ds revision L P k (capacity_after ts [] 0) s t ->
    evidence_path E ds L ts Q e s t.

(* Extract the source and checker arguments from the postcondition of
   clear. Their generations are the ones that entered validation. *)
Lemma cleared_arguments : forall E ds revision L P e cl s t,
  ready_goal E ds revision L P e cl s t ->
  rooted_object (memory s) (input_slot 4) /\
  fetch (memory s) (input_slot 4) = Some (enc_of_prop P) /\
  fetch (memory t) (input_slot 4) = Some (enc_of_prop P) /\
  fetch (memory t) (input_slot 5) = Some (enc_evid e).
Proof.
  intros E ds rev L P e cl s t [_ [Own [_ [_ [_ [Keep _]]]]]].
  split.
  - split; [discriminate|]. exists 0, C_Proposition, [(F_node, enc_prop_node (native_of_prop P))]. exact Own.
  - unfold fetch. cbn [input_slot root].
    rewrite Own, (Keep 4 ltac:(discriminate) ltac:(discriminate)),
      (Keep 5 ltac:(discriminate) ltac:(discriminate)). repeat split.
Qed.

Definition publication_stacks c v :=
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    valid (signature_of (definitions c)) (scope_after ts []) Q = true /\
    (exists b, evid_of_native e = Some b /\
      checks (definitions c) (limits c) (scope_after ts []) [] Q b) /\
    both_passes (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    sound_goal c P.

Theorem published_stacks : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  publication_stacks c v.
Proof.
  intros c after r v Call Run Result.
  destruct (published_inputs check_under_holds c after r v Call Run Result)
    as (P & k & Value & Goal & (Ctx & Lim & Max & Fit & ProofTerm) & Decode & Good & Checked).
  pose proof (checked_sound _ _ _ Call Goal Good Decode Checked) as Sound.
  destruct (peel P (evidence c) (S (max_term_depth (limits c)))) as [[ts Q] e] eqn:Prefix.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as [Eq [Ev [Types Depth]]].
  exists P, ts, Q, e. split; [exact Value|]. split; [exact Goal|]. split; [exact Prefix|].
  split; [exact Eq|]. split; [exact Ev|].
  subst P. rewrite Ev in Decode, ProofTerm.
  destruct (checked_body ts (definitions c) (limits c) [] Q e k Good Decode Checked) as [Body Inner].
  split; [exact Body|]. split; [exact Inner|]. split; [|exact Sound].
  split; [exact (validate_nested (machine c) _ (revision c) _ ts Q e Ctx Lim Max Fit ProofTerm Types Depth)|].
  intros [M n] [V m] Ready.
  destruct (cleared_arguments _ _ _ _ _ _ _ _ _ Ready) as [Obj [Source [Read EvRead]]].
  destruct Ready as [_ [_ [Bound [Live [_ [_ Start]]]]]].
  rewrite (proj1 (prefix_capacity ts)) in Live.
  assert (A : away (input_ref 4) 0 1) by (split; discriminate).
  assert (K : away (input_ref 5) 0 1) by (split; discriminate).
  unfold evidence_path.
  exact (nested_check (machine c) (definitions c) (limits c) [] [] (input_ref 2) (input_ref 3) 0 1 V m ts (length ts) 0
    (input_slot 4) (input_slot 4) (input_slot 5) Q e 0 M n Start Bound Live Obj
    A K
    Source Read EvRead Fit ProofTerm Depth).
Qed.
