From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma failed_tail : forall E layout ty r (k : place -> exec rv) d s,
  place_input r = true -> (forall p, k p d s = Some Undefined) ->
  bind_reference E layout ty r k d s = Some Undefined.
Proof.
  intros E layout ty [v|q|q] k d s Direct Stop; try discriminate.
  all: destruct ty; try apply Stop;
    cbv beta iota delta [bind_reference chain peek];
    destruct (fetch (memory s) q) as [v|]; try reflexivity.
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity|apply Stop].
Qed.

Theorem unresolved_pack : forall N sc ps rs,
  forallb (fun p => is_reference (par_type p)) ps = true -> forallb place_input rs = true ->
  reference_plan N sc ps rs = None ->
  forall E layout env (k : environment -> exec rv) d s,
    bind_params N layout E sc ps rs env k d s = Some Undefined.
Proof.
  intros N sc ps. induction ps as [|p ps IH]; intros [|r rs] Refs Places Miss E layout env k d s;
    try discriminate; try reflexivity.
  apply andb_true_iff in Refs as [Ref R]. apply andb_true_iff in Places as [Place P].
  cbn [reference_plan] in Miss. rewrite Ref in Miss.
  cbn [bind_params]. unfold declare. rewrite Ref.
  destruct (resolved N sc (par_type p)) as [ty|]; [|reflexivity].
  apply failed_tail; [assumption|]. intros q. apply IH; try assumption.
  destruct r; try discriminate; cbn [direct_place] in Miss;
    destruct (reference_plan N sc ps rs); first [discriminate|reflexivity].
Qed.

Theorem rejected_pack : forall plan s,
  test_plan s plan = false -> forall E layout env k d,
  bind_named E layout plan env k d s = Some Undefined.
Proof.
  intros * Reject E layout env k d.
  assert (Fail : bind_named E layout plan env k d s <> Some Undefined -> False).
  { intros Run. apply live_required in Run. apply test_plan_exact in Run. congruence. }
  destruct (bind_named E layout plan env k d s) as [[| | |]|];
    try reflexivity; exfalso; apply Fail; discriminate.
Qed.

Definition entry_plan N sc ps rs s :=
  match reference_plan N sc ps rs with
  | Some plan => if test_plan s plan then Some plan else None
  | None => None
  end.

Theorem plan_valid : forall N sc ps rs s plan,
  entry_plan N sc ps rs s = Some plan <->
  reference_plan N sc ps rs = Some plan /\ live_plan s plan.
Proof.
  intros. unfold entry_plan. rewrite <- test_plan_exact.
  destruct (reference_plan N sc ps rs) as [l|]; [|intuition discriminate].
  destruct (test_plan s l) eqn:Test; split; try discriminate.
  - intros H. now injection H as <-.
  - intros [Eq _]. exact Eq.
  - intros [H Valid]. injection H as <-. congruence.
Qed.

Theorem direct_binding_result : forall N sc ps rs,
  forallb (fun p => is_reference (par_type p)) ps = true -> forallb place_input rs = true ->
  forall E layout env (k : environment -> exec rv) d s,
  bind_params N layout E sc ps rs env k d s =
    match entry_plan N sc ps rs s with
    | Some plan => k (activate plan env) d s
    | None => Some Undefined
    end.
Proof.
  intros * Refs Places E layout env k d s. unfold entry_plan.
  destruct (reference_plan N sc ps rs) as [l|] eqn:Take.
  - rewrite (captured_reference_plan _ _ _ _ _ Take), named_sequence.
    destruct (test_plan s l) eqn:Live.
    + apply activate_live. now apply test_plan_exact.
    + now apply rejected_pack.
  - now apply unresolved_pack.
Qed.
