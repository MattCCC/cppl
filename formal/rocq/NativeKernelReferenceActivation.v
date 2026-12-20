From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The binding checks and activation of names can be separated when
   every reference already designates an admissible location. Names
   must still be installed in declaration order, even with aliases. *)
Fixpoint activate (plan : list named_parameter) (env : environment) :=
  match plan with
  | [] => env
  | (x,(ty,p))::ps => activate ps ((x,BRef ty p)::env)
  end.

Definition live_plan (s : state) :=
  Forall (fun item : named_parameter => binds (fst (snd item)) (snd (snd item)) (memory s)).

Lemma activate_append : forall l r env,
  activate (l ++ r) env = activate r (activate l env).
Proof.
  induction l as [|[x [ty p]] l IH]; intros r env; [reflexivity|].
  cbn [app activate]. apply IH.
Qed.

Lemma live_split : forall s l r,
  live_plan s (l ++ r) <-> live_plan s l /\ live_plan s r.
Proof. intros. apply Forall_app. Qed.

Lemma live_reorder : forall s l r,
  Permutation l r -> live_plan s l -> live_plan s r.
Proof.
  unfold live_plan. intros * Order Good. rewrite Forall_forall in *.
  intros a InR. apply Good. eapply Permutation_in; [symmetry; exact Order|exact InR].
Qed.

Lemma live_later : forall l s t,
  extends (memory s) (memory t) -> live_plan s l -> live_plan t l.
Proof.
  unfold live_plan. intros * Ext Good. rewrite Forall_forall in *.
  intros a Member. eapply binds_later; [exact (Good _ Member)|assumption].
Qed.

Lemma live_slot : forall l s v,
  below (next s) (memory s) -> live_plan s l -> live_plan (extended s v) l.
Proof. intros. eapply live_later; [apply extend_slot|]; assumption. Qed.

Theorem activate_live : forall plan s,
  live_plan s plan -> forall E layout env k d,
  bind_named E layout plan env k d s = k (activate plan env) d s.
Proof.
  induction plan as [|[x [ty p]] ps IH]; intros s Live E layout env k d; [reflexivity|].
  inversion Live as [|? ? Here Later]; subst. cbn [bind_named activate].
  rewrite bind_success by exact Here. now apply IH.
Qed.

Theorem live_required : forall plan s E layout env k d,
  bind_named E layout plan env k d s <> Some Undefined -> live_plan s plan.
Proof.
  induction plan as [|[x [ty p]] ps IH]; intros s E layout env k d Run; [constructor|].
  cbn [bind_named] in Run.
  pose proof (bind_required E layout _ _ _ _ _ _ Run) as Here.
  rewrite bind_success in Run by exact Here. constructor; [exact Here|].
  eapply IH. exact Run.
Qed.
