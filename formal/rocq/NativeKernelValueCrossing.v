From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The initialization may fail. Only a successful conversion has to
   preserve old cells and leave a fresh address for its parameter. *)
Definition keeps_input (m : exec value) d s :=
  forall t v, m d s = Some (Returned t v) ->
    extends (memory s) (memory t) /\ below (next t) (memory t).

Lemma keeps_same : forall (m : exec value) d s,
  below (next s) (memory s) ->
  (forall t v, m d s = Some (Returned t v) -> t = s) -> keeps_input m d s.
Proof. intros * B Same t v Run. rewrite (Same _ _ Run). split; [apply extends_refl|assumption]. Qed.

Lemma keeps_abort : forall (m : exec value) d s,
  (forall t v, m d s <> Some (Returned t v)) -> keeps_input m d s.
Proof. intros * Bad t v Run. contradiction (Bad t v Run). Qed.

Lemma live_after_conversion : forall plan (m : exec value) d s t v,
  live_plan s plan -> keeps_input m d s -> m d s = Some (Returned t v) ->
  live_plan (extended t v) plan.
Proof.
  intros * Live Keep Run. destruct (Keep _ _ Run) as [Ext Bound].
  apply live_slot; [exact Bound|]. eapply live_later; eassumption.
Qed.

Section Crossing.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).
Variables l r : list named_parameter.
Variable x : string.
Variable ty : rty.
Variable m : exec value.
Variable env : environment.
Variable k : environment -> exec rv.

Definition assembled p := activate r ((x,BObj ty p)::activate l env).

Definition ordinary_slot :=
  bind_named E layout l env (fun e =>
    chain m (fun v => with_cell v (fun p =>
      bind_named E layout r ((x,BObj ty p)::e) k))).

(* The two lists carry the actual checks on either side of the
   conversion. Only their concatenation must be a permutation. *)
Definition shifted_slot early late :=
  bind_named E layout early [] (fun _ =>
    chain m (fun v => with_cell v (fun p =>
      bind_named E layout late [] (fun _ => k (assembled p))))).

Definition slot_outcome := chain m (fun v => with_cell v (fun p => k (assembled p))).

Lemma ordinary_live : forall d s,
  live_plan s (l ++ r) -> keeps_input m d s ->
  ordinary_slot d s = slot_outcome d s.
Proof.
  intros d s Live Keep. apply live_split in Live as [L R].
  unfold ordinary_slot, slot_outcome. rewrite activate_live by exact L.
  unfold chain. destruct (m d s) as [[t v| | |]|] eqn:Run; try reflexivity.
  rewrite <- !opened_value. unfold close_value.
  rewrite activate_live by exact (live_after_conversion _ _ _ _ _ _ R Keep Run).
  reflexivity.
Qed.

Lemma shifted_live : forall early late d s,
  live_plan s (early ++ late) -> keeps_input m d s ->
  shifted_slot early late d s = slot_outcome d s.
Proof.
  intros early late d s Live Keep. apply live_split in Live as [L R].
  unfold shifted_slot, slot_outcome. rewrite activate_live by exact L.
  unfold chain. destruct (m d s) as [[t v| | |]|] eqn:Run; try reflexivity.
  rewrite <- !opened_value. unfold close_value.
  rewrite activate_live by exact (live_after_conversion _ _ _ _ _ _ R Keep Run).
  reflexivity.
Qed.

Theorem cross_value : forall early late d s,
  Permutation (l ++ r) (early ++ late) -> live_plan s (l ++ r) ->
  keeps_input m d s -> shifted_slot early late d s = ordinary_slot d s.
Proof.
  intros * Order Live Keep. rewrite ordinary_live by assumption.
  apply shifted_live; [eapply live_reorder; eassumption|assumption].
Qed.
End Crossing.
