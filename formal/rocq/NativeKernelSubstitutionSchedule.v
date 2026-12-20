From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls NativeKernelSubstitutionLayer NativeKernelNestedSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Theorem advance_correct : forall order refuse g, correct_calls g ->
  correct_calls (advance_calls order refuse g).
Proof.
  intros * [TS [PS [TI [PI Lit]]]].
  pose proof (raise_term_shift order refuse g TS) as Shift.
  exact (conj Shift (conj (raise_proposition_shift order refuse g TS PS)
    (conj (raise_term_instantiate order refuse g TI Lit)
      (conj (raise_proposition_instantiate order refuse g TI PI)
        (lift_literal order refuse g Shift))))).
Qed.

(* Select the parameter order at the start of each body. History records
   the source entry, its argument handles and the actual incoming state. *)
Record substitution_frame := SubFrame {
  frame_source : positive;
  frame_operands : list rv;
  frame_initial : state
}.

Definition incoming := substitution_frame -> substitution_calls.

Definition use_entry (f : incoming) i (get : substitution_calls -> substitution_entry) a b c : exec rv :=
  fun d s => get (f (SubFrame i [a;b;c] s)) a b c d s.

Definition choose_calls (f : incoming) :=
  Calls (use_entry f (substitution_function "shift" 0) ts)
        (use_entry f (substitution_function "shift" 1) ps)
        (use_entry f (substitution_function "instantiate" 0) ti)
        (use_entry f (substitution_function "instantiate" 1) pi).

Lemma pure_choice : forall (f : incoming) i (get : substitution_calls -> substitution_entry) a b c M m P X,
  pure (get (f (SubFrame i [a;b;c] (State M m))) a b c) M m P X ->
  pure (use_entry f i get a b c) M m P X.
Proof. intros. exact H. Qed.

Theorem choose_correct : forall f, (forall frame, correct_calls (f frame)) -> correct_calls (choose_calls f).
Proof.
  intros f Good. unfold correct_calls. repeat split.
  - intros a b c t u k M m. cbn [choose_calls ts].
    pose proof (Good (SubFrame (substitution_function "shift" 0) [a;b;c] (State M m))) as G.
    exact (proj1 G a b c t u k M m).
  - intros a b c t u k M m. cbn [choose_calls ps].
    pose proof (Good (SubFrame (substitution_function "shift" 1) [a;b;c] (State M m))) as G.
    exact (proj1 (proj2 G) a b c t u k M m).
  - intros a b c t u k M m. cbn [choose_calls ti].
    pose proof (Good (SubFrame (substitution_function "instantiate" 0) [a;b;c] (State M m))) as G.
    exact (proj1 (proj2 (proj2 G)) a b c t u k M m).
  - intros a b c t u k M m. cbn [choose_calls pi].
    pose proof (Good (SubFrame (substitution_function "instantiate" 1) [a;b;c] (State M m))) as G.
    exact (proj1 (proj2 (proj2 (proj2 G))) a b c t u k M m).
  - intros a b M m t n. cbn [choose_calls ts].
    pose proof (Good (SubFrame (substitution_function "shift" 0) [a;b;RVal (VInt (KI 32) 0)] (State M m))) as G.
    exact (proj2 (proj2 (proj2 (proj2 G))) a b M m t n).
Qed.

Definition order_schedule := list substitution_frame -> bool.

Fixpoint scheduled_calls (levels : nat) refuse (pick : order_schedule) path :=
  match levels with
  | O => base_calls refuse
  | S k => choose_calls (fun frame =>
      let path' := frame::path in
      advance_calls (pick path') refuse (scheduled_calls k refuse pick path'))
  end.

Theorem schedule_correct : forall levels refuse pick path,
  correct_calls (scheduled_calls levels refuse pick path).
Proof.
  induction levels as [|k IH]; intros refuse pick path.
  - apply base_correct.
  - apply choose_correct. intro frame. apply advance_correct. apply IH.
Qed.
