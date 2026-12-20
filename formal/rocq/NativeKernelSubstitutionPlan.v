From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls NativeKernelSubstitutionLayer NativeKernelNestedSubstitution NativeKernelSubstitutionSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


(* Children need not have a common finite height bound. A leaf resumes
   the source interpreter, including its original depth discipline. *)
Inductive substitution_plan : Type :=
| ResumeSource
| PlanCalls (pick : substitution_frame -> bool) (descend : substitution_frame -> substitution_plan).

Fixpoint plan_calls refuse plan :=
  match plan with
  | ResumeSource => base_calls refuse
  | PlanCalls pick descend => choose_calls (fun frame =>
      advance_calls (pick frame) refuse (plan_calls refuse (descend frame)))
  end.

Theorem plans_correct : forall refuse plan, correct_calls (plan_calls refuse plan).
Proof.
  intros refuse plan. induction plan as [|pick descend IH].
  - apply base_correct.
  - apply choose_correct. intro frame. apply advance_correct. apply IH.
Qed.

Definition continue_plan refuse pick descend :=
  choose_calls (fun frame =>
    advance_calls (pick frame) refuse (descend frame)).

Theorem continuation_correct : forall refuse pick descend,
  (forall frame, correct_calls (descend frame)) ->
  correct_calls (continue_plan refuse pick descend).
Proof. intros. apply choose_correct. intros. apply advance_correct. apply H. Qed.

Fixpoint bounded_plan (height : nat) (pick : order_schedule) path :=
  match height with
  | O => ResumeSource
  | S k => PlanCalls (fun frame => pick (frame::path))
      (fun frame => bounded_plan k pick (frame::path))
  end.

Inductive height_at_most : nat -> substitution_plan -> Prop :=
| height_resume : forall k, height_at_most k ResumeSource
| height_calls : forall k pick descend,
    (forall frame, height_at_most k (descend frame)) ->
    height_at_most (S k) (PlanCalls pick descend).

Lemma bounded_height : forall k pick path, height_at_most k (bounded_plan k pick path).
Proof. induction k; intros; constructor; auto. Qed.

Lemma bounded_height_exact : forall k pick path h,
  height_at_most h (bounded_plan k pick path) -> k <= h.
Proof.
  induction k as [|k IH]; intros pick path h Height; [lia|].
  cbn [bounded_plan] in Height. inversion Height as [|m ord rec Children]; subst.
  specialize (Children (SubFrame 1%positive [] (State [] 0%nat))).
  apply le_n_S. eapply IH. exact Children.
Qed.

(* One branch for every possible incoming clock, with a different
   remaining number of choices. *)
Definition clock_plan (pick : order_schedule) :=
  PlanCalls (fun frame => pick [frame])
    (fun frame => bounded_plan (next (frame_initial frame)) pick [frame]).

Theorem clock_plan_unbounded : forall pick k, ~ height_at_most k (clock_plan pick).
Proof.
  intros * Height. inversion Height as [|m ord rec Children]; subst.
  specialize (Children (SubFrame 1%positive [] (State [] (S m)))).
  pose proof (bounded_height_exact _ _ _ _ Children) as Bound.
  cbn [frame_initial next] in Bound. lia.
Qed.

Fixpoint splice_plan (p q : substitution_plan) :=
  match p with
  | ResumeSource => q
  | PlanCalls pick children => PlanCalls pick (fun frame => splice_plan (children frame) q)
  end.

Theorem splice_height : forall h p, height_at_most h p ->
  forall k q, height_at_most k q -> height_at_most (h+k) (splice_plan p q).
Proof.
  intros * Height. induction Height as [h|h pick rec Children IH]; intros k q Bound.
  - cbn [splice_plan]. generalize (Nat.le_add_l k h). generalize (h+k). intros n Larger.
    revert n Larger. induction Bound as [k|k ord kids Hall Hkids]; intros n Larger.
    + constructor.
    + destruct n; [lia|]. constructor. intro frame. apply Hkids. lia.
  - cbn [splice_plan]. constructor. intro frame. now apply IH.
Qed.
