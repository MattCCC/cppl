(* Index an outcome by its request even when two requests have equal
   arguments. The accepted term and the proof replay belong to that
   request. Adjacent requests may use different layouts and plans. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelUniversalPublication
  NativeKernelLivePublication NativeKernelCallerLifetime NativeKernelCallerHistory
  NativeKernelArgumentOwners NativeKernelMemoryEntry NativeKernelPublicHistory
  NativeKernelObservedInputs NativeKernelImagePublication NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelPublicSlices NativeKernelStackExecution NativeKernelStackSeries
  NativeKernelRequestBatch NativeKernelBatchTrace.
Import ListNotations.
Local Open Scope nat_scope.

Section Results.
Context {A : Type}.
Variable run : A -> call -> exec rv.

Theorem batch_position : forall s qs events last j q actual o,
  record_batch run s qs events last ->
  nth_error qs j = Some q -> nth_error events j = Some (actual,o) ->
  exists at_entry, actual = at_store (input q) at_entry /\
    memory at_entry = memory s /\ next s <= next at_entry /\ next at_entry <= next last /\
    ready at_entry q /\ request_end run at_entry q o /\
    stack_exit actual (layout q) o.
Proof.
  intros * Run Req Result.
  destruct (batch_event run _ _ _ _ _ _ Run Req) as (u & z & At & Rest).
  rewrite Result in At. injection At as -> ->. now exists u.
Qed.

Theorem batch_views : forall s qs events last j q actual o,
  record_batch run s qs events last ->
  nth_error qs j = Some q -> nth_error events j = Some (actual,o) ->
  forall i, public_view actual (memory (before actual)) (layout q) i =
    public_view (input q) (memory s) (layout q) i /\
    public_view (input q) (memory last) (layout q) i = public_view (input q) (memory s) (layout q) i.
Proof.
  intros * Run Req Result i.
  destruct (batch_position _ _ _ _ _ _ _ _ Run Req Result) as (u & -> & Same & _).
  destruct (batch_memory _ _ _ _ _ Run) as [Final _].
  cbn [at_store before]. now rewrite Same, Final.
Qed.

Theorem batch_publication : forall s qs events last j q actual t r p,
  record_batch run s qs events last ->
  nth_error qs j = Some q -> nth_error events j = Some (actual,Returned t r) ->
  verdict_of r = Publishes p ->
  publication (at_store (input q) s) t r p.
Proof.
  intros * Run Req Result Yes.
  destruct (batch_position _ _ _ _ _ _ _ _ Run Req Result)
    as (u & -> & Same & _ & _ & _ & _ & Event & _).
  destruct Event as (_ & _ & _ & _ & _ & _ & Publish & _).
  destruct (Publish t r p eq_refl Yes) as [[Kept Reads] Published].
  exact (conj (conj (eq_trans Kept Same) Reads) Published).
Qed.

Theorem batch_refuses_countermodel : forall s qs events last j q actual t r C (M : model C) P,
  record_batch run s qs events last ->
  nth_error qs j = Some q -> nth_error events j = Some (actual,Returned t r) ->
  context_of (definitions (input q)) C -> goal (input q) = native_of_prop P ->
  ~ Semantics.holds (m_carrier _ M) (m_interp _ M) [] P ->
  verdict_of r = Refuses.
Proof.
  intros * Run Req Result Context Goal FalseInM.
  destruct (batch_position _ _ _ _ _ _ _ _ Run Req Result)
    as (u & Eq & Same & _ & _ & _ & _ & Event & _).
  destruct Event as (_ & Safe & _).
  destruct (returned_verdict _ _ _ Safe) as [No|Yes]; [exact No|].
  destruct (batch_publication _ _ _ _ _ _ _ _ _ _ Run Req Result Yes)
    as (_ & _ & _ & Q & k & G & _ & Replay).
  change (goal (input q) = native_of_prop Q) in G. rewrite Goal in G.
  apply (f_equal prop_of_native) in G. rewrite !prop_of_encoded in G. injection G as ->.
  exfalso. exact (FalseInM (proj2 (Replay C Context) M)).
Qed.

Theorem batch_agreement : forall s qs events last j q actual t r p
    s' qs' events' last' j' q' other u v z,
  record_batch run s qs events last ->
  nth_error qs j = Some q -> nth_error events j = Some (actual,Returned t r) ->
  verdict_of r = Publishes p ->
  record_batch run s' qs' events' last' ->
  nth_error qs' j' = Some q' -> nth_error events' j' = Some (other,Returned u v) ->
  verdict_of v = Publishes z -> input q = input q' -> r = v /\ p = z.
Proof.
  intros * Run Req Result Yes Run' Req' Result' Yes' Same.
  destruct (batch_publication _ _ _ _ _ _ _ _ _ _ Run Req Result Yes) as (_ & R & P & _).
  destruct (batch_publication _ _ _ _ _ _ _ _ _ _ Run' Req' Result' Yes') as (_ & V & Z & _).
  rewrite R,V,P,Z,Same. split; reflexivity.
Qed.
End Results.
