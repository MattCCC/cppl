(* The interpreter validates all views, then executes each request
   at its own entry state. The proof assembles an entire trace without
   assuming individual successful returns or giving a depth bound. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch
  NativeKernelMixedCall NativeKernelBatchTrace NativeKernelMixedBatch NativeKernelConfiguredEntry
  NativeKernelConfiguredStack NativeKernelConfiguredBatch NativeKernelBatchPublication
  NativeKernelBatchReschedule NativeKernelJointEntry NativeCxxOperandSelection NativeKernelNormalPublication.
Import ListNotations.
Local Open Scope nat_scope.

Record joint_plan := {
  nested_choices : nat -> list selection;
  rounding_choices : nat -> selection;
  outside_choices : schedule
}.

Definition joint_policy (x : joint_plan) : mode + configuration :=
  inr {| engine := joint_normalize (nested_choices x) (rounding_choices x);
         valid_engine := joint_api (nested_choices x) (rounding_choices x);
         requested := outside_choices x |}.

Theorem dispatch_joint : forall x c o,
  ends (dispatch (joint_policy x) c) (before c) o <->
    joint_end (nested_choices x) (rounding_choices x) (outside_choices x) c o.
Proof. reflexivity. Qed.

Section Replace.
Variable change : request mode -> joint_plan.

Definition replace_policy (q : request mode) := joint_policy (change q).
Definition revised := map (reschedule replace_policy).

Theorem revised_unique : forall qs s, batch_valid s qs = true <->
  exists! result, dispatch_end (revised qs) s (fst result) (snd result).
Proof. exact (reschedule_total replace_policy dispatch dispatch_total). Qed.

Theorem revised_agreement : forall qs s xs t u ys v i r p r' p',
  mixed_end qs s xs t -> dispatch_end (revised qs) u ys v ->
  publishes_at xs i r p -> publishes_at ys i r' p' -> r = r' /\ p = p'.
Proof.
  intros * Run Other X Y.
  exact (reschedule_publication replace_policy issue dispatch _ _ _ _ _ _ _ _ _ _ _ _
    (proj1 (proj2 (checked_mixed_batch _ _) _ _ Run))
    (proj1 (proj2 (dispatch_completion _ _) _ _ Other)) X Y).
Qed.

Theorem revised_execution : forall qs s ys v i q,
  dispatch_end (revised qs) s ys v -> nth_error qs i = Some q ->
  exists here o, nth_error ys i = Some (at_store (input q) here,o) /\
    memory here = memory s /\ next s <= next here /\ next here <= next v /\
    ready here q /\
    joint_end (nested_choices (change q)) (rounding_choices (change q))
      (outside_choices (change q)) (at_store (input q) here) o /\
    stack_exit (at_store (input q) here) (layout q) o.
Proof.
  intros * Run Index.
  destruct (dispatch_event _ _ _ _ _ _ Run (reschedule_read replace_policy _ _ _ Index))
    as (here & o & At & Same & Lo & Hi & Check & End & Safe).
  exists here,o. split; [exact At|]. split; [exact Same|].
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Check|].
  split; [exact (proj1 (dispatch_joint (change q) (at_store (input q) here) o) End)|exact Safe].
Qed.

Theorem revised_from_completion : forall qs s xs t,
  mixed_end qs s xs t ->
  exists ys v, dispatch_end (revised qs) s ys v /\
    length ys = length xs /\ memory v = memory t /\
    (forall p, expired s p -> expired v p) /\
    (forall i r p r' p', publishes_at xs i r p -> publishes_at ys i r' p' -> r = r' /\ p = p').
Proof.
  intros qs s xs t Run.
  destruct (checked_mixed_batch qs s) as [[_ Valid] Sound].
  destruct (proj1 (revised_unique qs s) (Valid (ex_intro _ xs (ex_intro _ t Run))))
    as [[ys v] [Other _]].
  destruct (Sound _ _ Run) as [_ [Len [Mem _]]].
  destruct (proj2 (dispatch_completion _ _) _ _ Other) as [_ [Size [Same [_ [_ [Old _]]]]]].
  exists ys,v. split; [exact Other|]. split.
  - change (length ys = length (map (reschedule replace_policy) qs)) in Size.
    now rewrite Size, map_length, Len.
  - split; [change (memory v = memory s) in Same; now rewrite Same, Mem|].
    split; [exact Old|]. intros. eapply revised_agreement; eassumption.
Qed.

End Replace.
