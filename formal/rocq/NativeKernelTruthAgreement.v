(* Compare captured calls at any completed depth with selected calls
   at completion. The two stores may use different layouts and clocks.
   Compare the abstract state, without requiring identical map shapes. *)
From Stdlib Require Import List String Arith ZArith Lia.
From CppL Require Import Syntax Linear NativeExecution NativeCxxPlatform NativeCxxValue
  NativeCxxMachine NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLogic NativeKernelInterface NativeKernelDepth NativeKernelLinearState
  NativeKernelLinear NativeKernelBuilderTargets NativeKernelFactTargets NativeKernelCheckRefinement
  NativeKernelTruthDepth NativeKernelTruthQueries NativeKernelTruthOutcomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition condition_target E plan :=
  match plan with
  | None => kernel E (linear_function "Builder::truth" 0)
  | Some choices => test_with E choices
  end.

Lemma target_truth : forall ds L G E plan, truth_via ds L G (condition_target E plan).
Proof.
  intros ds L G E [choices|]; [exact (scheduled_truth ds L G E choices)|exact (truth_holds ds L G E)].
Qed.

(* Chosen schedules have an eventual outcome. In the captured
   interpreter an earlier completed call already identifies it. *)
Inductive condition_run E c a h N n o : Prop :=
| CapturedAt d : condition_target E None (truth_args c a h) d (State N n) = Some o ->
    condition_run E c a h N n o
| PlannedAt plan : ends (condition_target E (Some plan) (truth_args c a h)) (State N n) o ->
    condition_run E c a h N n o.

Theorem condition_terminates : forall ds L G N n c r St a t E h plan,
  truth_input ds L G N n c r St a t ->
  exists o, ends (condition_target E plan (truth_args c a h)) (State N n) o /\
    condition_run E c a h N n o /\ truth_outcome ds L G N n c r St t h o.
Proof.
  intros * Input.
  destruct (condition_exit _ _ _ _ _ _ _ _ _ _ _ h (target_truth ds L G E plan) Input)
    as (o & End & Post).
  exists o. split; [exact End|]. split; [|exact Post].
  destruct plan as [choices|]; [now apply (PlannedAt _ _ _ _ _ _ _ choices)|].
  destruct End as [d At]. apply (CapturedAt _ _ _ _ _ _ _ d). apply At. lia.
Qed.

Theorem completed_condition : forall ds L G N n c r St a t E h o,
  truth_input ds L G N n c r St a t -> condition_run E c a h N n o ->
  truth_outcome ds L G N n c r St t h o.
Proof.
  intros * Input Run. destruct Run as [d At|choices End].
  - destruct (condition_terminates _ _ _ _ _ _ _ _ _ _ E h None Input)
      as (z & [k After] & _ & Safe).
    cbn [condition_target] in At,After.
    pose proof (kernel_deeper _ _ _ _ d (d+k) _ (Nat.le_add_r d k) At) as Longer.
    rewrite After in Longer by lia. now injection Longer as ->.
  - exact (condition_completed _ _ _ _ _ _ _ _ _ _ _ _ _
      (target_truth ds L G E (Some choices)) Input End).
Qed.

Theorem agreement_after_strip : forall ds L G St t h u k
    E N n c r a s F M m b j x v,
  truth_input ds L G N n c r St a t -> truth_input ds L G M m b j St x u ->
  strip_not t h = strip_not u k ->
  condition_run E c a h N n (Returned s truth_unit) ->
  condition_run F b x k M m (Returned v truth_unit) ->
  exists S2, builder_at (memory s) c ds L G r S2 /\ builder_at (memory v) b ds L G j S2 /\
    eventually (translated ds L G St t h) S2 /\ eventually (translated ds L G St u k) S2.
Proof.
  intros * First Second Same Left Right.
  apply (completed_condition _ _ _ _ _ _ _ _ _ _ _ _ _ First) in Left.
  apply (completed_condition _ _ _ _ _ _ _ _ _ _ _ _ _ Second) in Right.
  apply condition_success in Left as (A & OutA & ModelA).
  apply condition_success in Right as (B & OutB & ModelB).
  destruct (strip_not u k) as [y z] eqn:YZ.
  pose proof (proj1 (translated_suffix _ _ _ _ _ _ _ _ _ Same) ModelA) as HA.
  pose proof (proj1 (translated_suffix _ _ _ _ _ _ _ _ _ YZ) ModelB) as HB.
  pose proof (condition_result_unique _ _ _ _ _ _ _ _ HA HB) as Equal. subst B.
  exists A. auto.
Qed.

Theorem completed_allocation : forall ds L G N n c r St a t E h u e,
  truth_input ds L G N n c r St a t -> condition_run E c a h N n (Raised u e) ->
  only_allocation e /\ restored N n c r u /\ gives (memory u) a (enc_of_term t).
Proof.
  intros * Input Run.
  destruct (completed_condition _ _ _ _ _ _ _ _ _ _ _ _ _ Input Run) as [Keep Cause].
  split; [exact Cause|]. split; [exact Keep|].
  exact (proj1 (restored_argument _ _ _ _ _ _ _ _ _ _ _ Input Keep)).
Qed.

Theorem completed_error : forall ds L G N n c r St a t E h u v,
  truth_input ds L G N n c r St a t -> condition_run E c a h N n (Returned u (truth_error v)) ->
  core_error v /\ restored N n c r u /\ gives (memory u) a (enc_of_term t).
Proof.
  intros * Input Run.
  destruct (completed_condition _ _ _ _ _ _ _ _ _ _ _ _ _ Input Run)
    as [Keep [[Bad _]|[w [Eq Cause]]]]; [discriminate|].
  injection Eq as ->. split; [exact Cause|]. split; [exact Keep|].
  exact (proj1 (restored_argument _ _ _ _ _ _ _ _ _ _ _ Input Keep)).
Qed.

Theorem success_after_negations : forall ds L G N n c r St a t E h u x p,
  truth_input ds L G N n c r St a t -> condition_run E c a h N n (Returned u truth_unit) ->
  strip_not t h = (x,p) ->
  exists S2 start, builder_at (memory u) c ds L G r S2 /\
    truth_height N a <= start /\ forall l, start <= l ->
      translated ds L G St t h l = Some S2 /\
      translated ds L G St x p (l - negation_count t) = Some S2.
Proof.
  intros * Input Run Strip.
  pose proof (completed_condition _ _ _ _ _ _ _ _ _ _ _ _ _ Input Run) as Done.
  apply condition_success in Done as (S2 & Out & start & Model).
  destruct Input as (_ & _ & _ & Arg & _).
  exists S2,start. split; [exact Out|]. split.
  - exact (translated_height _ _ _ _ _ _ _ _ _ _ _ Arg (Model start (le_n start))).
  - intros l Large. specialize (Model l Large). split; [exact Model|].
    unfold translated in Model. rewrite truth_prefix_fuel, Strip in Model. exact Model.
Qed.
