From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition can_bind (M : heap) (ty : rty) p :=
  match ty with
  | RAny => true
  | _ => match fetch M p with
         | None => false
         | Some v => has_type ty v || match v with VMoved => true | _ => false end
         end
  end.

Lemma can_bind_exact : forall M ty p, can_bind M ty p = true <-> binds ty p M.
Proof.
  intros M ty p. unfold binds, can_bind.
  assert (Case :
    (match fetch M p with
     | None => false
     | Some v => has_type ty v || match v with VMoved => true | _ => false end
     end = true) <->
    exists v, fetch M p = Some v /\
      (has_type ty v || match v with VMoved => true | _ => false end) = true).
  { destruct (fetch M p) as [v|].
    - split; [intros; now exists v|intros [w [Eq T]]; now injection Eq as <-].
    - split; [discriminate|intros [w [Eq _]]; discriminate]. }
  rewrite <- Case. destruct ty; intuition congruence.
Qed.

Definition test_plan s :=
  forallb (fun item : named_parameter =>
    can_bind (memory s) (fst (snd item)) (snd (snd item))).

Theorem test_plan_exact : forall s plan, test_plan s plan = true <-> live_plan s plan.
Proof.
  intros s plan. unfold test_plan, live_plan. rewrite forallb_forall, Forall_forall.
  split; intros Good x Member; apply can_bind_exact; apply Good; assumption.
Qed.

Lemma test_join : forall s l r,
  test_plan s (l ++ r) = (test_plan s l && test_plan s r)%bool.
Proof. intros. apply forallb_app. Qed.

Definition transferable s ty arg l r :=
  match ty with RSpan => false | _ => true end &&
  safe_argument s arg && fits_clock s && test_plan s (l ++ r).

Lemma transferable_exact : forall s ty arg l r,
  transferable s ty arg l r = true <->
  ty <> RSpan /\ safe_argument s arg = true /\ below (next s) (memory s) /\
  live_plan s (l ++ r).
Proof.
  intros. unfold transferable. rewrite !andb_true_iff, test_plan_exact.
  assert (C : fits_clock s = true <-> below (next s) (memory s))
    by (split; [apply fits_bound|apply bound_fits]).
  rewrite C. destruct ty; intuition congruence.
Qed.

Theorem checked_shift : forall N layout E sc ps args l qs rs r p ty,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some ty -> is_reference (par_type p) = false ->
  forall arg env (k : environment -> exec rv) early late d s,
  transferable s ty arg l r = true -> Permutation (l ++ r) (early ++ late) ->
  shifted_slot E layout l r (par_name p) ty (into E layout ty arg) env k early late d s =
    bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s.
Proof.
  intros * L R TypeOf Plain arg env k early late d s Check Order.
  apply transferable_exact in Check as [NonSpan [Safe [Bound Live]]].
  eapply shifted_parameters; try eassumption. now apply argument_kept.
Qed.
