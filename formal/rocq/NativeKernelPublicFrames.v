(* Construct a representation of the empty arrays at the entry to
   check_under. The checker heap is the original one with the exact
   stack cell identities and generations recovered from check. *)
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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition spare_heap cap P : heap :=
  (0, Cell 0 (frame (if Nat.eqb cap 0 then None else Some 1) 0 cap)) ::
  (2, Cell 0 (frame None 0 0)) :: (4, Cell 0 (enc_of_prop P)) ::
  (if Nat.eqb cap 0 then [] else [(1, Cell 0 (slots binders [] cap))]).

Lemma spare_below : forall cap P, below 5 (spare_heap cap P).
Proof.
  intros [|cap] P; unfold spare_heap; cbn [Nat.eqb];
    repeat (apply below_cons; [|lia]); apply below_nil.
Qed.

Lemma spare_object : forall cap P,
  rooted_object (spare_heap cap P) (input_slot 4) /\
  fetch (spare_heap cap P) (input_slot 4) = Some (enc_of_prop P).
Proof.
  intros cap P. split; [|reflexivity]. split; [discriminate|].
  exists 0, C_Proposition, [(F_node, enc_prop_node (native_of_prop P))]. reflexivity.
Qed.

Lemma spare_buffers : forall E N l g h ga m cap P,
  l <> h -> fits_storage E binders cap ->
  stacks_at E (State (spare_heap cap P) 5) (State (evidence_frame N l g h ga) m)
    l h [] [] cap 0.
Proof.
  intros E N l g h ga m cap P Ne Size.
  set (M := spare_heap cap P). set (V := evidence_frame N l g h ga).
  assert (Sep : separate M 0 2).
  { intros z _ Z. assert (O : points M 2 None) by (exists 0, 0, 0; reflexivity).
    discriminate (points_unique _ _ _ _ O Z). }
  assert (Left : lookup l V = Some (Cell g (locals_value []))).
  { unfold V, evidence_frame. rewrite lookup_cons_ne by lia.
    cbn [local_frame lookup]. now rewrite Nat.eqb_refl. }
  assert (Right : lookup h V = Some (Cell ga (premises_value []))).
  { cbn [V evidence_frame lookup]. now rewrite Nat.eqb_refl. }
  split.
  - intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
    + split; [exact Size|]. split; [|now exists g].
      exists (if Nat.eqb cap 0 then None else Some 1). constructor.
      * now exists 0.
      * apply Nat.le_0_l.
      * now apply stack_fits.
      * constructor.
      * destruct cap; [reflexivity|]. split; [discriminate|now exists 0].
    + exact (empty_buffer E hypotheses M 5 2 0 V m h ga eq_refl Right).
  - intros [|[|[|i]]] b [|[|[|j]]] d I J Different; try discriminate; try contradiction;
      injection I as <-; injection J as <-.
    + split; [exact Ne|exact Sep].
    + split; [exact (not_eq_sym Ne)|exact (separate_swap _ _ _ Sep)].
Qed.

Lemma evidence_extends : forall l N g h ga,
  below l N -> l < h ->
  extends N (evidence_frame N l g h ga) /\ below (S h) (evidence_frame N l g h ga).
Proof.
  intros l N g h ga B Ne.
  assert (Live : below h (local_frame N l g)).
  { apply below_cons; [eapply below_later; [exact B|lia]|lia]. }
  split.
  - eapply extends_cons; [|exact B|lia]. eapply extends_cons; [apply extends_refl|exact B|lia].
  - apply below_cons; [eapply below_later; [exact Live|lia]|lia].
Qed.

Definition inputs_live E ds L ctx q k lim P e N l g h :=
  let V := evidence_frame N l g h 0 in
  proof_state ds L [] [] (RLoc ctx) (RLoc lim) l h V (S h) /\
  away (RLoc q) l h /\ away (RLoc k) l h /\
  fetch V q = Some (enc_of_prop P) /\ fetch V k = Some (enc_evid e) /\
  stacks_at E (State (spare_heap (binder_peak (native_of_prop P)) P) 5)
    (State V (S h)) l h [] [] (binder_peak (native_of_prop P)) 0.

Lemma live_arguments : forall E ds L rev ctx q k lim P e N l g h,
  below l N -> l < h -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_of_prop P) ->
  fetch N k = Some (enc_evid e) -> fetch N lim = Some (enc_limits L) ->
  fits_storage E binders (binder_peak (native_of_prop P)) ->
  inputs_live E ds L ctx q k lim P e N l g h.
Proof.
  intros E ds L rev ctx q k lim P e N l g h B Before C D Limit A G K H Space.
  destruct (evidence_extends l N g h 0 B Before) as [Ext Bound].
  pose proof (fetch_root _ _ _ _ A B) as RC. pose proof (fetch_root _ _ _ _ G B) as RQ.
  pose proof (fetch_root _ _ _ _ K B) as RK. pose proof (fetch_root _ _ _ _ H B) as RD.
  unfold inputs_live. split.
  - split; [exact Bound|].
    split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ A Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ H Ext)]|].
    split; [exact Limit|]. split; [lia|].
    split; [exists g; unfold evidence_frame; rewrite lookup_cons_ne by lia;
        cbn [local_frame lookup]; now rewrite Nat.eqb_refl|].
    split; [exists 0; cbn [evidence_frame lookup]; now rewrite Nat.eqb_refl|].
    cbn [every away length]. unfold fits_size. repeat split; try lia.
  - split; [split; lia|]. split; [split; lia|].
    split; [exact (fetch_extends _ _ _ _ G Ext)|]. split; [exact (fetch_extends _ _ _ _ K Ext)|].
    apply spare_buffers; [lia|exact Space].
Qed.
