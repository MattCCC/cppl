From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Functions.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

(* Completing defaults can run arbitrary expressions. The replacement
   only takes effect after their results have been determined. *)
Lemma complete_pointwise : forall sc f args (k h : list rv -> exec rv),
  (forall rs d s, k rs d s = h rs d s) ->
  forall d s, complete N global layout E T call sc f args k d s =
    complete N global layout E T call sc f args h d s.
Proof.
  intros sc f. unfold complete. generalize (fn_defaults f).
  intros defaults. induction defaults as [|[e|] tail IH]; intros [|a args] k h Same d s;
    cbn beta iota; try reflexivity; try apply Same.
  all: try solve [apply IH; intros; apply Same].
  unfold chain. destruct (eval N global layout E T call sc [] e d s) as [[u r| | |]|];
    try reflexivity.
  exact (IH [] (fun rs => k (r::rs)) (fun rs => h (r::rs))
    (fun rs => Same (r::rs)) d u).
Qed.

Lemma receiver_pointwise : forall v (k h : place -> exec rv),
  (forall p d s, k p d s = h p d s) ->
  forall d s, with_cell v k d s = with_cell v h d s.
Proof. intros * Same d s. unfold with_cell. now rewrite Same. Qed.

Definition binder_type :=
  scope -> list param -> list rv -> environment -> (environment -> exec rv) -> exec rv.

(* Abstract both occurrences of the rv binder in the interpreter.
   Calls made while evaluating the statement body keep their dispatcher. *)
Definition with_binder (f : func) (args : list rv) : binder_type -> exec rv :=
  ltac:(let src := eval unfold run_function in
          (run_function N global layout E T call f args) in
        let lifted := eval pattern (@bind_params N layout E rv) in src in
        lazymatch lifted with ?body _ => exact body end).

Lemma original_binder : forall f args,
  with_binder f args (@bind_params N layout E rv) =
    run_function N global layout E T call f args.
Proof. reflexivity. Qed.

Definition ordered_function pick f args :=
  with_binder f args (schedule_params N layout E pick).

Theorem ordered_function_exact : forall pick f args d s,
  ordered_function pick f args d s = run_function N global layout E T call f args d s.
Proof.
  intros pick f args d s. rewrite <- original_binder.
  unfold ordered_function, with_binder.
  destruct (fn_body f) as [body|], (kind_of N (scope_of f) (fn_return f)) as [kind|];
    try reflexivity.
  enough (Same : forall m n : exec rv,
    (forall d s, m d s = n d s) ->
    (if fn_noexcept f then quiet m else m) d s =
    (if fn_noexcept f then quiet n else n) d s).
  - apply Same. intros d' s'.
    destruct (String.eqb (fn_class f) "" || fn_static f) eqn:Class.
    + apply complete_pointwise. intros. apply schedule_params_exact.
    + destruct (String.eqb (fn_name f) (String.append (fn_class f) "::constructor")).
      * destruct (intern N (fn_class f)); [|reflexivity].
        apply complete_pointwise. intros rs j t. unfold with_cell.
        now rewrite schedule_params_exact.
      * destruct args as [|[v|p|p] args]; cbn [located]; try reflexivity;
          try (apply receiver_pointwise; intros);
          apply complete_pointwise; intros; apply schedule_params_exact.
  - intros m n Eq. destruct (fn_noexcept f); [unfold quiet; now rewrite Eq|apply Eq].
Qed.
End Functions.
