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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement
  NativeKernelPublicReuse.
From CppL Require Import NativeKernelBufferPointers NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident NativeKernelBufferAccess NativeKernelBufferMapped NativeKernelBufferLedger.
From CppL Require Import NativeKernelBufferStacks NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom.
From CppL Require Import NativeKernelStackRetention NativeKernelStackUnwind NativeKernelPublicCapacity.
From CppL Require Import NativeKernelStackCheckpoint NativeKernelStackReturn.
From CppL Require Import NativeKernelStackNested.
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackReused NativeKernelStackPolicy.
From CppL Require Import NativeKernelStackPublication NativeKernelAllocationReplay NativeKernelUniversalPublication NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelLivePublication NativeKernelMemoryEntry.
From CppL Require Import NativeCxxRepresentation.
From CppL Require Import NativeKernelStackGuards NativeKernelStackTruth NativeKernelMemoryImage NativeKernelImageStorage NativeKernelObservedInputs NativeKernelPublicStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


(* A caller can check a snapshot before supplying any recorded answer.
   Safety therefore cannot be inferred merely by filtering bad answers. *)
Definition safe_response c o :=
  public_exit c o /\ o <> Undefined /\ o <> Terminated /\
  advances_store (before c) (exit_state (before c) o) /\
  (forall p, expired (before c) p -> expired (exit_state (before c) o) p) /\
  (forall p, fetch (memory (exit_state (before c) o)) p = fetch (memory (before c)) p) /\
  forall t r v, o = Returned t r -> verdict_of r = Publishes v -> publication c t r v.

Lemma checked_response : forall c o, live (before c) -> supplied c -> checked_run c o ->
  safe_response c o.
Proof.
  intros * Live Supply Done.
  destruct (run_safe _ _ Supply Done) as [Safe [U T]].
  destruct (run_preserves _ _ Live Supply Done) as (_ & Progress & Fetch & Expired).
  split;[exact Safe|]. split;[exact U|]. split;[exact T|]. split;[exact Progress|].
  split;[exact Expired|]. split;[exact Fetch|]. intros t r v -> Pub.
  exact (run_publication _ _ _ _ Supply Done Pub).
Qed.

Definition source_response c o :=
  safe_response c o /\
  (forall t x, o = Raised t x -> failure_of (machine c) x) /\
  forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
    guarded_acceptance c v /\ forall f, replayed_acceptance c t r v f.

Theorem returned_response : forall c d o, live (before c) -> supplied c ->
  public_entry c d (before c) = Some o -> source_response c o.
Proof.
  intros * Live Supply Done.
  destruct (finished_entry _ _ Supply d Done) as [Stop [_ Failure]].
  split;[exact (checked_response _ _ Live Supply (SourceDepth _ _ d Done))|].
  split;[exact Failure|]. intros t r v -> Pub. exact (guarded_replay _ _ _ _ Supply Stop Pub).
Qed.

Definition source_total c :=
  exists o, ends (public_entry c) (before c) o /\ source_response c o /\
    forall d z, public_entry c d (before c) = Some z -> z = o.

Theorem source_termination : forall c, live (before c) -> supplied c -> source_total c.
Proof.
  intros * Live Supply. destruct (captured_supplied _ Supply) as [o [[n End] _]].
  exists o. split;[exists n;exact End|]. split.
  - exact (returned_response _ _ _ Live Supply (End n (le_n n))).
  - intros d z Early. pose proof (kernel_deeper _ _ _ _ _ _ _ (Nat.le_max_l d n) Early) as Later.
    specialize (End (Nat.max d n) (Nat.le_max_r _ _)). unfold public_entry in End.
    rewrite End in Later. now injection Later.
Qed.

Definition orders_total c :=
  forall linear pick tables traversal choices queries inner validate bind types,
    exists o, ends (system_check linear pick tables traversal choices queries inner validate bind types c)
      (before c) o /\ safe_response c o.

Theorem order_termination : forall c, live (before c) -> supplied c -> orders_total c.
Proof.
  intros * Live Supply linear pick tables traversal choices queries inner validate bind types.
  destruct (system_supplied _ Supply linear pick tables traversal choices queries inner validate bind types)
    as [o [Stop _]].
  exists o. split;[exact Stop|]. apply (checked_response _ _ Live Supply).
  destruct linear as [l|].
  - exact (SystemEnd _ _ l pick tables traversal choices queries inner validate bind types Stop).
  - exact (SelectedEnd _ _ pick tables traversal choices queries inner validate bind types Stop).
Qed.

Definition entry_family c :=
  forall f, source_total (scheduled_call c f) /\ orders_total (scheduled_call c f).

Theorem checked_entry_family : forall c im, check_caller c im (before c) = true ->
  source_total c /\ orders_total c /\ entry_family c.
Proof.
  intros * Hit. pose proof (caller_supplied _ _ Hit) as Supply.
  pose proof (proj1 (proj1 (caller_exact _ _) Hit)) as Live.
  split;[exact (source_termination _ Live Supply)|].
  split;[exact (order_termination _ Live Supply)|]. intros f.
  exact (conj (source_termination (scheduled_call c f) Live (resupply _ f Supply))
    (order_termination (scheduled_call c f) Live (resupply _ f Supply))).
Qed.
