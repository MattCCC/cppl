From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Bounds.
Variable A : Type.
Variable us : list operand.
Variable k : list rv -> exec A.
Variable s : state.

(* Short circuit at a missing answer. A raised exception is an answer.
   Classification of an answer is a separate proof obligation. *)
Fixpoint missing (d : nat) (plans : list (list nat)) : option (list nat) :=
  match plans with
  | [] => None
  | p::ps =>
    match compile_plan A p us k d s with
    | None => Some p
    | Some _ => missing d ps
    end
  end.

Definition check_depth d := missing d (ballots (length us)).
Definition all_at d := forall pick, exists o, adaptive_order A pick us k d s = Some o.

Theorem missing_sound : forall d plans p, missing d plans = Some p ->
  In p plans /\ compile_plan A p us k d s = None.
Proof.
  intros d plans. induction plans as [|q qs IH];intros p Hit;[discriminate|].
  cbn [missing] in Hit. destruct (compile_plan A q us k d s) eqn:Step.
  - destruct (IH _ Hit). split;[now right|assumption].
  - injection Hit as ->. split;[now left|assumption].
Qed.

Theorem missing_complete : forall d plans, missing d plans = None <->
  forall p, In p plans -> exists o, compile_plan A p us k d s = Some o.
Proof.
  intros d plans. induction plans as [|p ps IH].
  - split;[intros _ q Bad;contradiction|reflexivity].
  - cbn [missing]. destruct (compile_plan A p us k d s) as [o|] eqn:Step.
    + rewrite IH. split.
      * intros All q [<-|Inside];[now exists o|now apply All].
      * intros All q Inside. apply All. now right.
    + split;[discriminate|]. intros All. destruct (All p (or_introl eq_refl)) as [v Bad].
      congruence.
Qed.

Theorem check_counterexample : forall d plan, check_depth d = Some plan ->
  valid_positions (length us) plan /\ adaptive_order A (scripted plan) us k d s = None.
Proof.
  intros * Hit. destruct (missing_sound _ _ _ Hit) as [Inside Miss].
  apply ballot_membership in Inside. split;[assumption|].
  now rewrite (compiled_replay _ _ _ Inside).
Qed.

Theorem check_depth_iff : forall d, check_depth d = None <-> all_at d.
Proof.
  intro d. split.
  - unfold check_depth. rewrite missing_complete.
    intros All pick. destruct (adaptive_ballot A pick us d s) as (p & Hit & Same).
    rewrite Same. exact (All p Hit).
  - intros All. destruct (check_depth d) as [p|] eqn:Hit;[|reflexivity].
    destruct (All (scripted p)) as [o Done].
    rewrite (proj2 (check_counterexample _ _ Hit)) in Done. discriminate.
Qed.

Theorem check_failure_iff : forall d, (exists p, check_depth d = Some p) <->
  exists pick, adaptive_order A pick us k d s = None.
Proof.
  intros d. split.
  - intros [p Hit]. exists (scripted p). exact (proj2 (check_counterexample _ _ Hit)).
  - intros [pick Miss]. destruct (check_depth d) as [p|] eqn:Hit;[now exists p|].
    destruct (proj1 (check_depth_iff d) Hit pick) as [o Done]. congruence.
Qed.

Fixpoint scan_depth (limit : nat) : nat :=
  match limit with
  | 0 => 0
  | S n => match check_depth n with None => scan_depth n | Some _ => S n end
  end.

Lemma scan_bound : forall limit, scan_depth limit <= limit.
Proof.
  induction limit as [|n IH];[reflexivity|]. cbn [scan_depth]. destruct (check_depth n);lia.
Qed.

Theorem scan_success : forall limit, all_at limit -> all_at (scan_depth limit).
Proof.
  induction limit as [|n IH];[trivial|]. cbn [scan_depth].
  destruct (check_depth n) eqn:Check;[trivial|]. intros _. apply IH. now apply check_depth_iff.
Qed.

Theorem scan_predecessor : forall limit, scan_depth limit = 0 \/
  exists plan, check_depth (scan_depth limit - 1) = Some plan.
Proof.
  induction limit as [|n IH];[now left|]. cbn [scan_depth].
  destruct (check_depth n) as [p|] eqn:Check;[|assumption].
  right. exists p. now replace (S n - 1) with n by lia.
Qed.

Lemma ready_above : (forall pick, persistent (adaptive_order A pick us k)) ->
  forall d j, all_at d -> d <= j -> all_at j.
Proof.
  intros Stable d j Ready High pick. destruct (Ready pick) as [o Done].
  exists o. exact (Stable pick _ _ _ Done _ High).
Qed.

Theorem scan_optimal : (forall pick, persistent (adaptive_order A pick us k)) ->
  forall limit, all_at limit -> forall j, all_at j <-> scan_depth limit <= j.
Proof.
  intros Stable limit Ready j. split.
  - intros All. destruct (scan_predecessor limit) as [Zero|[p Bad]];[lia|].
    destruct (Nat.le_gt_cases (scan_depth limit) j);[assumption|].
    pose proof (ready_above Stable j (scan_depth limit - 1) All ltac:(lia)) as Earlier.
    apply check_depth_iff in Earlier. congruence.
  - exact (ready_above Stable _ _ (scan_success limit Ready)).
Qed.

Theorem scan_unique : (forall pick, persistent (adaptive_order A pick us k)) ->
  forall a b, all_at a -> all_at b -> scan_depth a = scan_depth b.
Proof.
  intros Stable a b L R. apply Nat.le_antisymm.
  - apply (proj1 (scan_optimal Stable _ L _)). now apply scan_success.
  - apply (proj1 (scan_optimal Stable _ R _)). now apply scan_success.
Qed.

End Bounds.
