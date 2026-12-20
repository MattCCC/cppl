From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint path_name (test : expr -> bool) (e : expr) :=
  match e with
  | EMember base _ => path_name test base
  | EId _ _ => test e
  | _ => false
  end.

Definition gives_place (m : exec rv) d s :=
  (exists p, m d s = Some (Returned s (RLoc p))) \/ m d s = Some Undefined.

Lemma member_place : forall ref f p d s,
  gives_place (field_access ref f (RLoc p)) d s.
Proof.
  intros [|] f p d s; [|left; eexists; reflexivity].
  unfold gives_place, field_access, chain, peek.
  destruct (fetch (memory s) (member p f)) as [v|]; [destruct v|right; reflexivity];
    left; eexists; reflexivity.
Qed.

Lemma place_direct : forall u d s, gives_place (act u) d s -> direct_at d s u.
Proof.
  intros u d s [[p Run]|Bad].
  - split; [left; now exists (RLoc p)|].
    intros r Eq. rewrite Run in Eq. now injection Eq as <-.
  - split; [now right|]. intros r Eq. congruence.
Qed.

Section Paths.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Lemma local_member : forall e, path_name (object_name env) e = true ->
  forall d s, gives_place (eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env e) d s.
Proof.
  induction e; intros Test d st; try discriminate.
  - match type of Test with context [EId ?x ?args] =>
      destruct (named_role E sc env (EId x args) Test) as [_ [_ [_ [p Run]]]] end.
    left. exists p. unfold local_role, argument_role, operand_of in Run.
    cbn [act] in Run. now rewrite Run.
  - rewrite eval_member. unfold gives_place. unfold chain at 1 2.
    specialize (IHe Test d st). destruct IHe as [[p Run]|Bad].
    + rewrite Run. match goal with |- context [intern kernel_names ?x] =>
        destruct (intern kernel_names x) end; [apply member_place|right;reflexivity].
    + right. now rewrite Bad.
Qed.

Lemma path_shape : forall e, path_name (object_name env) e = true ->
  drops_self env e = false /\ names_object e = true /\ moved_names e = [].
Proof.
  induction e; intros Test; try discriminate.
  - split; [|split;reflexivity].
    match type of Test with context [EId ?x ?args] =>
      exact (proj1 (named_role E sc env (EId x args) Test)) end.
  - destruct (IHe Test) as [_ [Name Spent]]. cbn [drops_self names_object moved_names]. auto.
Qed.

Lemma path_operand : forall e, path_name (object_name env) e = true ->
  drops_self env e = false /\ kind (local_role E sc env e) = Name /\
  spent (local_role E sc env e) = [] /\ forall d s, direct_at d s (local_role E sc env e).
Proof.
  intros e Test. destruct (path_shape _ Test) as [Keep [Tag Spent]].
  split; [assumption|]. split.
  - destruct e; try discriminate; cbn [local_role argument_role operand_of kind role_of];
      try reflexivity; now rewrite Tag.
  - split.
    + unfold local_role, argument_role, operand_of. cbn [spent]. now rewrite Spent.
    + intros. apply place_direct. now apply local_member.
Qed.
End Paths.
