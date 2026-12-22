From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).
Local Open Scope nat_scope.

Definition index_arguments M a b i n :=
  gives M a (VInt (KU 32) (Z.of_nat i)) /\
  (exists l, (l = KU 32 \/ l = KI 32) /\ gives M b (VInt l (Z.of_nat n))) /\
  fits_index i /\ fits_index n.

Definition index_outcome M m i n : outcome state rv :=
  if Nat.ltb (i+n) index_bound then Returned (State M (S (S (S (S m))))) (RVal (V_index (i+n)))
  else Raised (State M (S (S (S (S m))))) SubstitutionFailure.

Theorem indexed_body_ends : forall order refuse call M m a b i n,
  below m M -> index_arguments M a b i n ->
  ends (index_ordered order refuse call a b) (State M m) (index_outcome M m i n).
Proof.
  intros * Below [A [[l [L B]] [I N]]].
  destruct (index_order_clock order refuse call a b i n (KU 32) l M m Below A B I N eq_refl L)
    as [[t r|t e| |] [End H]]; try contradiction; destruct H as [-> [-> Bound]];
    unfold index_outcome; destruct (Nat.ltb_spec (i+n) index_bound); try lia; exact End.
Qed.

Definition ordered_add (order : bool) refuse a b :=
  if order then index_reversed refuse (kernel refuse) a b else kernel refuse index_id [a;b].

Theorem index_stabilizes : forall order refuse M m a b i n,
  below m M -> index_arguments M a b i n ->
  ends (ordered_add order refuse a b) (State M m) (index_outcome M m i n).
Proof.
  intros * Below Args. destruct order.
  - exact (indexed_body_ends true refuse (kernel refuse) M m a b i n Below Args).
  - apply kernel_ends. exact (indexed_body_ends false refuse (kernel refuse) M m a b i n Below Args).
Qed.

Theorem index_independent : forall order order' refuse refuse' M m a b i n,
  below m M -> index_arguments M a b i n ->
  exists fuel, forall d d', fuel <= d -> fuel <= d' ->
    ordered_add order refuse a b d (State M m) = ordered_add order' refuse' a b d' (State M m).
Proof.
  intros * Below Args.
  destruct (index_stabilizes order refuse M m a b i n Below Args) as [k Step].
  destruct (index_stabilizes order' refuse' M m a b i n Below Args) as [l Step'].
  exists (Nat.max k l). intros * D D'. rewrite Step,Step' by lia. reflexivity.
Qed.

Theorem index_only_result : forall order refuse M m a b i n o,
  below m M -> index_arguments M a b i n ->
  (ends (ordered_add order refuse a b) (State M m) o <-> o = index_outcome M m i n).
Proof.
  intros * Below Args.
  pose proof (index_stabilizes order refuse M m a b i n Below Args) as Exact.
  split; [intros [k Step]|intros ->; assumption].
  destruct Exact as [l Step']. specialize (Step (Nat.max k l) (Nat.le_max_l _ _)).
  rewrite Step' in Step by lia. now injection Step.
Qed.

Theorem index_return_iff : forall order refuse M m a b i n t r,
  below m M -> index_arguments M a b i n ->
  (ends (ordered_add order refuse a b) (State M m) (Returned t r) <->
    i+n < index_bound /\ t = State M (S (S (S (S m)))) /\ r = RVal (V_index (i+n))).
Proof.
  intros * Below Args. rewrite (index_only_result _ _ _ _ _ _ _ _ _ Below Args).
  unfold index_outcome. destruct (Nat.ltb_spec (i+n) index_bound); split.
  - intros Outcome. injection Outcome. intuition.
  - intros [_ [-> ->]]. reflexivity.
  - discriminate.
  - intros [Impossible _]. lia.
Qed.

Theorem index_exception_iff : forall order refuse M m a b i n t e,
  below m M -> index_arguments M a b i n ->
  (ends (ordered_add order refuse a b) (State M m) (Raised t e) <->
    index_bound <= i+n /\ t = State M (S (S (S (S m)))) /\ e = SubstitutionFailure).
Proof.
  intros * Below Args. rewrite (index_only_result _ _ _ _ _ _ _ _ _ Below Args).
  unfold index_outcome. destruct (Nat.ltb_spec (i+n) index_bound); split.
  - discriminate.
  - intros [Impossible _]. lia.
  - intros Outcome. injection Outcome. intuition.
  - intros [_ [-> ->]]. reflexivity.
Qed.
