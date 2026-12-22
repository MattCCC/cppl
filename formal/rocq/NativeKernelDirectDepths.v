From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxSimpleCalls NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition refusal_evidence E e := storage_failure e = true -> served E e.

Lemma storage_request : forall E op i ds e,
  serve E op i ds = Some e -> refusal_evidence E e.
Proof. intros * Step _. exists op,i,ds. exact Step. Qed.

Lemma other_request : forall E e,
  storage_failure e = false -> refusal_evidence E e.
Proof. intros * No Yes. congruence. Qed.

Definition depths_valid E (m : exec rv) :=
  forall d h, d <= h -> follows (refusal_evidence E) d h m m.

Lemma depth_result : forall E m, depths_valid E m -> forall d s o,
  m d s = Some o -> ends m s o.
Proof.
  intros * Step d s o End. exists d. intros h Ge.
  specialize (Step d h Ge s). rewrite End in Step.
  destruct o;[exact Step|exact (proj1 Step)|exact Step|exact Step].
Qed.

Lemma depth_storage : forall E m, depths_valid E m -> forall d s t e,
  m d s = Some (Raised t e) -> only_allocation e -> served E e.
Proof.
  intros * Step d s t e End Fail.
  specialize (Step d d (le_n _) s). rewrite End in Step. exact (proj2 Step Fail).
Qed.

Lemma depth_only_exit : forall E m, depths_valid E m -> forall s o, ends m s o ->
  forall d v, m d s = Some v -> v = o.
Proof.
  intros * Step s o [h Done] d v End.
  destruct (depth_result _ _ Step _ _ _ End) as [k V].
  specialize (V (h+k) ltac:(lia)). rewrite (Done (h+k) ltac:(lia)) in V. now injection V.
Qed.

Lemma kernel_valid : forall E i args, depths_valid E (kernel E i args).
Proof.
  intros E i args d h Ge.
  exact (kernel_follows E (refusal_evidence E) (storage_request E) (other_request E) d h i args Ge).
Qed.

Definition valid_environment E env :=
  forall d h, d <= h -> same_names (refusal_evidence E) d h env env.

Lemma empty_environment_valid : forall E, valid_environment E [].
Proof. intros E d h Ge. constructor. Qed.

Lemma valid_object : forall E env x t p, valid_environment E env ->
  valid_environment E ((x,BObj t p)::env).
Proof. intros * Good d h Ge. constructor;[now split|exact (Good _ _ Ge)]. Qed.

Lemma valid_reference : forall E env x t p, valid_environment E env ->
  valid_environment E ((x,BRef t p)::env).
Proof. intros * Good d h Ge. constructor;[now split|exact (Good _ _ Ge)]. Qed.

Lemma valid_function : forall E env x g, valid_environment E env ->
  (forall args, depths_valid E (g args)) ->
  valid_environment E ((x,BFun g)::env).
Proof.
  intros * Good Calls d h Ge. constructor;[|exact (Good _ _ Ge)].
  split;[reflexivity|]. intros args. exact (Calls args d h Ge).
Qed.

Lemma valid_kernel_function : forall E env x i, valid_environment E env ->
  valid_environment E ((x,BFun (kernel E i))::env).
Proof. intros. apply valid_function;[assumption|apply kernel_valid]. Qed.

Theorem expression_valid : forall E sc env e,
  valid_environment E env -> clean_expr e = true ->
  depths_valid E (act (fact_arg E sc env e)).
Proof.
  intros * Good Clean d h Ge.
  exact (evaluation_follows E (refusal_evidence E) (storage_request E) (other_request E)
    d h Ge kernel_names kernel_global kernel_layout kernel_tables (kernel E) (kernel E)
    (fun i args => kernel_valid E i args d h Ge) e sc env env Clean (Good d h Ge)).
Qed.

Definition safe_binding E (b : binding) :=
  match b with BFun g => forall args, depths_valid E (g args) | _ => True end.

Theorem valid_bindings : forall E env, valid_environment E env <->
  Forall (fun entry => safe_binding E (snd entry)) env.
Proof.
  intros E env. induction env as [|[x b] env IH].
  - split;[constructor|intros;apply empty_environment_valid].
  - split.
    + intros Good. constructor.
      * destruct b;try exact I. intros args d h Ge.
        specialize (Good d h Ge). inversion Good as [|a a' l l' [_ Same] _];subst.
        exact (Same args).
      * apply (proj1 IH). intros d h Ge. specialize (Good d h Ge). inversion Good. assumption.
    + intros H. inversion H as [|a l Head Tail];subst.
      intros d h Ge. constructor;[|exact (proj2 IH Tail d h Ge)].
      split;[reflexivity|]. destruct b;try reflexivity.
      intros args. exact (Head args d h Ge).
Qed.

Theorem valid_append : forall E prefix env,
  valid_environment E (prefix ++ env) <-> valid_environment E prefix /\ valid_environment E env.
Proof. intros. rewrite !valid_bindings. apply Forall_app. Qed.

Theorem valid_shadow : forall E x b env,
  valid_environment E ((x,b)::env) <-> safe_binding E b /\ valid_environment E env.
Proof. intros. rewrite !valid_bindings. apply Forall_cons_iff. Qed.

Definition no_callbacks (env : environment) :=
  forallb (fun entry => match snd entry with BFun _ => false | _ => true end) env.

Theorem no_callbacks_valid : forall E env, no_callbacks env = true -> valid_environment E env.
Proof.
  intros * Ordinary. apply valid_bindings. unfold no_callbacks in Ordinary.
  apply Forall_forall. intros [x b] Member.
  pose proof (proj1 (forallb_forall _ _) Ordinary (x,b) Member) as Plain.
  destruct b;try discriminate;exact I.
Qed.

Definition clean_site (p : site) := forallb clean_expr (snd p).

Theorem direct_sites_clean : forallb clean_site direct_calls = true.
Proof. vm_compute. reflexivity. Qed.

Theorem body_site_clean : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (body_sites f) -> forallb clean_expr es = true.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) direct_calls).
  { unfold direct_calls. apply in_flat_map. exists (id,f). now split. }
  exact (proj1 (forallb_forall _ _) direct_sites_clean (i,es) Member).
Qed.

Lemma arguments_valid : forall E sc env es, valid_environment E env ->
  forallb clean_expr es = true ->
  Forall (fun u => depths_valid E (act u)) (fact_args E sc env es).
Proof.
  intros * Good. induction es as [|e es IH];[constructor|].
  cbn [forallb]. rewrite andb_true_iff. intros [Clean Rest].
  unfold fact_args,call_roles. cbn [roles_in]. destruct (drops_self env e).
  - exact (IH Rest).
  - constructor;[exact (expression_valid E sc env e Good Clean)|exact (IH Rest)].
Qed.

Lemma source_valid : forall E f env i es, valid_environment E env ->
  forallb clean_expr es = true -> depths_valid E (row_source E f env i es).
Proof.
  intros * Good Clean.
  exact (expression_valid E (scope_of f) env (ECall (EFunction i) es) Good Clean).
Qed.

Lemma arranged_valid : forall E us order run,
  arranged rv us order run -> Forall (fun u => depths_valid E (act u)) us ->
  forall k, (forall rs, depths_valid E (k rs)) -> depths_valid E (run k).
Proof.
  intros * Plan. induction Plan as [|l u r rest run Plan IH];intros All k Body.
  - exact (Body []).
  - apply Forall_app in All as [L Tail]. apply Forall_cons_iff in Tail as [First R].
    assert (Both : Forall (fun u => depths_valid E (act u)) (l ++ r)) by (now apply Forall_app).
    intros d h Ge. apply follows_chain.
    + exact (First d h Ge).
    + intros x. exact (IH Both (fun rs => k (put_result (List.length l) x rs))
        (fun rs => Body _) d h Ge).
Qed.

Lemma begun_valid : forall E us (run : evaluation rv) (k : list rv -> exec rv),
  depths_valid E (run k) -> depths_valid E (NativeCxxOrderBridge.begun_run us run k).
Proof. intros * Step d h Ge s. exact (Step d h Ge (NativeCxxOrderBridge.started us s)). Qed.

Theorem permutation_valid : forall E f env i es, valid_environment E env ->
  forallb clean_expr es = true ->
  forall order run, arranged rv (entry_roles E (kernel E) f env es) order run ->
    depths_valid E (run (kernel E i)).
Proof.
  intros * Good Clean order run Plan.
  exact (arranged_valid E _ _ _ Plan (arguments_valid E (scope_of f) env es Good Clean)
    (kernel E i) (kernel_valid E i)).
Qed.

Theorem selected_valid : forall E f env i es, valid_environment E env ->
  forallb clean_expr es = true -> forall pick,
  depths_valid E (selected pick (entry_roles E (kernel E) f env es) (kernel E i)).
Proof.
  intros * Good Clean pick d h Ge s.
  destruct (selected_run pick (entry_roles E (kernel E) f env es) (kernel E i) s)
    as (order & run & Plan & AtDepth).
  rewrite !AtDepth. exact (permutation_valid E f env i es Good Clean order run Plan d h Ge s).
Qed.
