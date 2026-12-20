From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition guard_exit (flag : bool) (m : exec rv) :=
  if flag then quiet m else m.

Lemma protect_inspections : forall d s us, Forall (inspection d s) us ->
  forall flag k,
    guard_exit flag (in_turn false us k) d s =
    in_turn false us (fun rs => guard_exit flag (k rs)) d s.
Proof.
  intros * Ins. induction Ins as [|u us U More IH]; intros flag k; [reflexivity|].
  cbn [in_turn]. destruct U as [[r Run]|Bad].
  - specialize (IH flag (fun rs => k (r::rs))).
    destruct flag; unfold guard_exit, quiet, chain in *; rewrite Run; exact IH.
  - destruct flag; unfold guard_exit, quiet, chain; now rewrite Bad.
Qed.

Lemma inspect_arity : forall d s us, Forall (inspection d s) us ->
  forall k h : list rv -> exec rv, (forall rs, length us = length rs -> k rs d s = h rs d s) ->
  in_turn false us k d s = in_turn false us h d s.
Proof.
  intros * Ins. induction Ins as [|u us U More IH]; intros k h Same; [now apply Same|].
  cbn [in_turn]. unfold chain. destruct U as [[r Run]|Bad]; [rewrite Run|now rewrite Bad].
  apply IH. intros xs Len. apply Same. cbn [length]. now rewrite Len.
Qed.

Section Free.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Lemma saturated : forall sc f args,
  length (fn_defaults f) = length args ->
  forall k : list rv -> exec rv, complete N global layout E T call sc f args k = k args.
Proof.
  intros sc f. unfold complete. generalize (fn_defaults f). intros defaults.
  induction defaults as [|[e|] tail IH]; intros [|r args] Len k;
    try discriminate; try reflexivity; cbn beta iota;
    exact (IH args (Nat.succ_inj _ _ Len) (fun rs => k (r::rs))).
Qed.

Definition continue_body sc ty stmt env : exec rv :=
  chain (exec_stmt N global layout E T call sc ty None env stmt
    (fun _ => NativeCxxMachine.ret CNext)) (returned ty).

Lemma saturated_free : forall f stmt ty,
  fn_body f = Some stmt -> kind_of N (scope_of f) (fn_return f) = Some ty ->
  (String.eqb (fn_class f) "" || fn_static f)%bool = true ->
  forall args, length (fn_defaults f) = length args ->
  run_function N global layout E T call f args =
    guard_exit (fn_noexcept f) (bind_params N layout E (scope_of f) (fn_params f) args []
      (continue_body (scope_of f) ty stmt)).
Proof.
  intros * Body Ty Free args Len. unfold run_function. rewrite Body, Ty, Free.
  rewrite saturated by exact Len. reflexivity.
Qed.

Definition immediate_call pick f stmt ty xs :=
  guard_exit (fn_noexcept f) (interleaved N layout E (scope_of f) pick xs []
    (continue_body (scope_of f) ty stmt)).

Theorem immediate_free : forall f stmt ty,
  fn_body f = Some stmt -> kind_of N (scope_of f) (fn_return f) = Some ty ->
  (String.eqb (fn_class f) "" || fn_static f)%bool = true ->
  forall xs, map fst xs = fn_params f -> length (fn_defaults f) = length xs ->
  forall pick d s, Forall (ref_operand d s) xs ->
  immediate_call pick f stmt ty xs d s =
    in_turn false (map snd xs) (run_function N global layout E T call f) d s.
Proof.
  intros * Body Ty Free xs Params Count pick d s Good.
  pose proof (direct_operands _ _ _ Good) as Ops.
  unfold immediate_call.
  assert (Same : forall m n : exec rv, m d s = n d s ->
    guard_exit (fn_noexcept f) m d s = guard_exit (fn_noexcept f) n d s)
    by (intros m n Eq; unfold guard_exit,quiet; destruct (fn_noexcept f); now rewrite Eq).
  transitivity (guard_exit (fn_noexcept f)
    (bind_after N layout E (scope_of f) xs [] (continue_body (scope_of f) ty stmt)) d s).
  - apply Same. now apply interleaved_exact.
  - unfold bind_after. rewrite protect_inspections by exact Ops.
    apply inspect_arity; [exact Ops|]. intros rs Len. rewrite length_map in Len.
    rewrite (saturated_free _ _ _ Body Ty Free rs (eq_trans Count Len)), Params. reflexivity.
Qed.
End Free.
