From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
From CppL Require Import NativeKernelRowFault.
From CppL Require Import NativeKernelSubtractDiagnosticSpec NativeKernelDepth NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelExpressionRead NativeKernelExpressionExit.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Open Scope list_scope.
Definition precise_exit E R D x y (o : outcome state rv) :=
  match o with
  | Returned _ r => precise_answer R D x y r
  | Raised _ e => only_allocation e /\ served E e
  | _ => False
  end.

Theorem answered_at_depth : forall E lhs rhs M n R D x y,
  below n M -> gives M lhs (enc_expression R x) -> gives M rhs (enc_expression D y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  forall depth o, builder_subtract E lhs rhs depth (State M n) = Some o ->
  precise_exit E R D x y o.
Proof.
  intros * B L H FR I X FD J Y depth o Done.
  destruct (subtract_diagnostic_spec E lhs rhs R x D y M n B L H FR I X FD J Y)
    as [out [[k Finish] Post]].
  destruct (completed_subtraction _ _ _ _ _ _ Done) as [d More].
  specialize (More (d+k) ltac:(lia)). rewrite Finish in More by lia.
  injection More as Eq. subst out. destruct o as [s r|s e| |];try contradiction.
  - exact (proj2 (proj2 Post)).
  - pose proof (proj2 (proj2 Post)) as Bad.
    exact (conj Bad (kernel_refused _ _ _ _ _ _ _ Done Bad)).
Qed.

Theorem live_diagnosis : forall V m E lhs rhs R D x y,
  live (State V m) ->
  inspect_expression V lhs = Some (R,x) -> inspect_expression V rhs = Some (D,y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  exists o, ends (builder_subtract E lhs rhs) (State V m) o /\
    (forall depth z, builder_subtract E lhs rhs depth (State V m) = Some z -> z = o) /\
    subtraction_exit E lhs rhs R D x y (State V m) o /\ precise_exit E R D x y o.
Proof.
  intros * Live L H FR I X FD J Y.
  destruct (live_subtraction V m E lhs rhs R D x y Live L H FR I X FD J Y)
    as (o & End & Unique & Post).
  exists o. split;[exact End|]. split;[exact Unique|]. split;[exact Post|].
  destruct End as [d Run]. apply inspect_expression_exact in L,H.
  exact (answered_at_depth E lhs rhs V m R D x y (stacked_below V m Live) L H
    FR I X FD J Y d o (Run d (le_n d))).
Qed.

Theorem diagnostic_shape : forall R D x y r,
  precise_answer R D x y r -> difference_answer R D x y r.
Proof.
  intros * [[Eq [Ord Fit]]|[[Eq _]|[Eq _]]].
  - left. exact (conj Eq (conj Fit Ord)).
  - right. exists (malformed (detail Coefficient)). split;[exact Eq|].
    exists 6%Z,(detail Coefficient). split;[lia|reflexivity].
  - right. exists (malformed (detail Constant)). split;[exact Eq|].
    exists 6%Z,(detail Constant). split;[lia|reflexivity].
Qed.
