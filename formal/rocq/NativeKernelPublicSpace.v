(* Derive the array bound from the call issued by check. It includes
   inner existential and universal binders under every connective. *)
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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma validation_peak : forall (under_ok : forall E, check_under_at E)
  E N l ctx q k lim rev P ds L,
  below l N -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_prop P) ->
  fetch N lim = Some (enc_limits L) -> fits_prop P ->
  guards E N l ctx q k lim rev P ->
  fits_storage E binders (binder_peak P).
Proof.
  intros under_ok E N l ctx q k lim rev P ds L B C D Limit A G H Fit
    (g & m & gl & ga & last & r & a & Time & Later & Run & Passed & Rest).
  pose proof (fetch_root _ _ _ _ A B) as RC.
  pose proof (fetch_root _ _ _ _ G B) as RQ.
  pose proof (fetch_root _ _ _ _ H B) as RD.
  assert (Ext : extends N (local_frame N l 0)).
  { unfold local_frame. eapply extends_cons; [apply extends_refl | exact B | lia]. }
  assert (Start : alone_state ds L [] (RLoc ctx) (RLoc lim) l (local_frame N l 0) (S l)).
  { split; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|].
    split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ A Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ H Ext)]|].
    split; [exact Limit|]. split; [exists 0; cbn [local_frame lookup]; now rewrite Nat.eqb_refl|].
    split; [exact I|]. split; [unfold fits_size; cbn; lia|]. cbn [away]. repeat split; lia. }
  assert (Empty : fits_storage E binders (length (@nil ty))).
  { unfold fits_storage. cbn. unfold difference_max, size_bits. lia. }
  assert (Away : away (RLoc q) l l) by (split; lia).
  pose proof (validate_space type_of_ok describe_kind_holds E P ds L [] (RLoc ctx) l
    (RLoc q) (RLoc lim) 0 _ _ Start Empty (fetch_extends _ _ _ _ G Ext) Fit Away ltac:(cbn; lia)) as Checked.
  destruct (wp_alike E _ _ _ _ _ _
    (validate_from_zero type_of_ok describe_kind_holds under_ok E ctx (at_cell l) q lim) Checked)
    as [o [[d Result] Verdict]].
  destruct Run as [j Run]. pose proof (Run (j+d) ltac:(lia)) as Eq.
  rewrite (Result (j+d) ltac:(lia)) in Eq. injection Eq as ->.
  destruct Verdict as [_ [_ [[_ Space]|[v [Refusal _]]]]]; [exact Space|].
  destruct Passed as [w Yes]. congruence.
Qed.

Lemma public_peak : forall (under_ok : forall E, check_under_at E) c P,
  public_execution c -> goal c = native_of_prop P -> supported_call c P ->
  fits_storage (machine c) binders (binder_peak (goal c)).
Proof.
  intros under_ok c P (N & l & w & ctx & q & k & lim & Inputs & Inspected & Run) Goal (C & D & Limit & Fit & _).
  destruct Inputs as (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & B & _ & A & G & _ & H).
  exact (validation_peak under_ok _ _ _ _ _ _ _ _ _ _ _
    (below_later _ _ _ B (Nat.lt_le_incl _ _ (proj1 Inspected))) C D Limit A G H
    (eq_ind_r fits_prop (proj2 (prop_fits_iff P) Fit) Goal) Run).
Qed.

Lemma prefix_peak : forall ts Q,
  binder_peak (native_of_prop (quantified ts Q)) = length ts + binder_peak (native_of_prop Q).
Proof. induction ts; intros; cbn [quantified native_of_prop binder_peak length Nat.add]; auto. Qed.

Example sibling_peak : forall T, binder_peak (NAnd (NAll T NFalse)
    (NEx T (NAll T NFalse))) = 2.
Proof. intros. reflexivity. Qed.
