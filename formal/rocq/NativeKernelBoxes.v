(* The functions of kernel/include/cppl/kernel/box.hpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" name nth) (only parsing).

Lemma inlined_box : inlined (here "Box::constructor" 0).
Proof. constructor. Qed.
#[export] Hint Resolve inlined_box : inlined_functions.

(* Every access goes through get, which refers to the object in the box. *)
Lemma box_get_spec : forall refuse fuel p v M0 M n,
  fetch M0 p = Some (box v) -> extends M0 M -> below n M ->
  pure (kernel refuse fuel (here "Box::get" 0) [RLoc p]) M n (refers M0 v) only_allocation.
Proof. intros refuse fuel p v M0 M n F X B. enter. go. leave. eexists. eauto. Qed.
#[export] Hint Resolve box_get_spec : kernel_specs.
Lemma box_star_spec : forall refuse fuel p v M0 M n,
  fetch M0 p = Some (box v) -> extends M0 M -> below n M ->
  pure (kernel refuse fuel (here "Box::operator*" 0) [RLoc p]) M n (refers M0 v) only_allocation.
Proof. intros refuse fuel p v M0 M n F X B. enter. go. leave. eexists. eauto. Qed.
#[export] Hint Resolve box_star_spec : kernel_specs.
(* A box that was moved from is live and empty: access is refused by an
   exception. *)
Definition empty_box : value := VObj C_Box [(F_own, VUniq None)].
Lemma box_get_empty : forall refuse fuel p M0 M n,
  fetch M0 p = Some empty_box -> extends M0 M -> below n M ->
  pure (kernel refuse fuel (here "Box::get" 0) [RLoc p]) M n (fun _ => False) (fun e => e = InvalidBoxFailure).
Proof. intros refuse fuel p M0 M n F X B. enter. go. leave. reflexivity. Qed.

(* What the generic copy and == of objects do with a box is what the box's own
   copy constructor and operator== do. *)
Lemma box_copy_spec : forall refuse fuel p c fs M0 M n,
  fetch M0 p = Some (box (VObj c fs)) -> extends M0 M -> below n M -> copying (VObj c fs) = CopyOk ->
  pure (kernel refuse fuel (here "Box::constructor" 1) [RLoc p]) M n (yields (box (VObj c fs))) only_allocation.
Proof. intros refuse fuel p c fs M0 M n F X B C. enter. go. all: leave; reflexivity. Qed.
Lemma box_equal_spec : forall refuse fuel p q c fs d gs P M0 M n,
  fetch M0 p = Some (box (VObj c fs)) -> fetch M0 q = Some (box (VObj d gs)) -> extends M0 M -> below n M ->
  decides (same_value (VObj c fs) (VObj d gs)) P ->
  pure (kernel refuse fuel (here "Box::operator==" 0) [RLoc p; RLoc q]) M n
    (fun r => exists b, r = RVal (VBool b) /\ (b = true <-> P)) only_allocation.
Proof. intros refuse fuel p q c fs d gs P M0 M n F G X B E. enter. go. all: leave; eauto. Qed.
