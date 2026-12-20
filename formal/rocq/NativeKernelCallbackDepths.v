From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelFiniteReplay NativeKernelDirectCutoff.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Prove the environment condition for the two named-lambda forms used
   by the interpreter, including its recursive self parameter. *)
Definition local_callback E := closure kernel_names kernel_global kernel_layout E kernel_tables (kernel E).

Lemma closure_step : forall E b sc kind ps args env env' d h,
  d <= h -> clean_stmt b = true ->
  same_names (refusal_evidence E) d h env env' ->
  follows (refusal_evidence E) d h
    (local_callback E sc kind ps b env args) (local_callback E sc kind ps b env' args).
Proof.
  intros * Ge Clean Same.
  pose proof (proj1 (proj2 (syntax_follows E (refusal_evidence E)
    (storage_request E) (other_request E) d h Ge kernel_names kernel_global kernel_layout
    kernel_tables (kernel E) (kernel E) (fun i a => kernel_valid E i a d h Ge))) b) as Body.
  unfold local_callback. apply follows_closure;try assumption;
    [apply storage_request|apply other_request].
Qed.

Lemma closure_valid : forall E b sc kind ps args env, clean_stmt b = true ->
  valid_environment E env -> depths_valid E (local_callback E sc kind ps b env args).
Proof.
  intros * Clean Good d h Ge. exact (closure_step E b sc kind ps args env env d h Ge Clean (Good d h Ge)).
Qed.

Definition self_callback E sc kind ps b env :=
  recursive (fun self => local_callback E sc kind ps b (("self",BFun self)::env)).

Theorem recursive_valid : forall E b sc kind ps args env, clean_stmt b = true ->
  valid_environment E env -> depths_valid E (self_callback E sc kind ps b env args).
Proof.
  intros * Clean Good d h Ge. unfold self_callback.
  apply (follows_recursive _ d h Ge). intros self self' Step a.
  apply closure_step;[exact Ge|exact Clean|].
  constructor;[split;[reflexivity|exact Step]|exact (Good _ _ Ge)].
Qed.

Definition install_callback E sc env x ps kind b :=
  let ordinary := local_callback E sc kind ps b env in
  let callback := match ps with
    | Param _ y :: qs => if String.eqb y "self" then self_callback E sc kind qs b env else ordinary
    | [] => ordinary end in
  (x,BFun callback)::env.

Theorem install_valid : forall E sc env x ps kind b, clean_stmt b = true ->
  valid_environment E env -> valid_environment E (install_callback E sc env x ps kind b).
Proof.
  intros * Clean Good. unfold install_callback. apply valid_function;[exact Good|]. intros args.
  destruct ps as [|[t y] qs].
  - now apply closure_valid.
  - destruct (String.eqb y "self");[now apply recursive_valid|now apply closure_valid].
Qed.

Definition declared E :=
  lambda_declaration kernel_names kernel_global kernel_layout E kernel_tables (kernel E).

Lemma installed_execution : forall E sc env k x ps r b kind, result_of kernel_names sc r = Some kind ->
  declared E sc env k x ps r b = k (install_callback E sc env x ps kind b).
Proof.
  intros * Kind. unfold declared,lambda_declaration. rewrite Kind.
  destruct ps as [|[t y] qs];[reflexivity|]. unfold install_callback.
  destruct (String.eqb y "self");reflexivity.
Qed.

Theorem declaration_continuation : forall E sc env (k k' : environment -> exec control) x ps r b,
  clean_stmt b = true -> valid_environment E env ->
  (forall e, valid_environment E e -> forall d s, k e d s = k' e d s) ->
  forall d s, declared E sc env k x ps r b d s = declared E sc env k' x ps r b d s.
Proof.
  intros * Clean Good Same d s.
  destruct (result_of kernel_names sc r) as [kind|] eqn:Kind.
  - rewrite (installed_execution E sc env k x ps r b kind Kind),
      (installed_execution E sc env k' x ps r b kind Kind). apply Same. now apply install_valid.
  - unfold declared,lambda_declaration. now rewrite Kind.
Qed.

Theorem callback_site_cutoff : forall id f i es E env sc x ps kind b m,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  clean_stmt b = true -> valid_environment E env ->
  outer_choice E f (install_callback E sc env x ps kind b) i es m ->
  forall s d o, m d s = Some o -> exists n, cutoff m s n o.
Proof.
  intros * Owner Site Clean Good Choice.
  exact (order_cutoff _ _ _ _ _ _ _ Owner Site (install_valid _ _ _ _ _ _ _ Clean Good) Choice).
Qed.
