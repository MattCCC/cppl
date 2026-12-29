(* A closure that includes assignments may use the same local check.
   Recursion through an outer lambda is handled by the existing stack
   inspection. A checked body does not rely on its local aliases. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations
  NativeUnrBufferUpdateExpr NativeUnrBufferUpdateLocals NativeUnrBufferUpdateDeclaration
  NativeUnrBufferUpdateScan NativeUnrBufferClosures.
From CppL Require NativeUnrArgumentPositions NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section LocalCheck.
Variables (writable : updates) (base : nat + (place -> value -> Prop)).
Local Abbreviation strict := (TraceUpdates writable (fun _ => false)).
Local Instance focus : traversal := TraceUpdates writable (alternative writable base).
Local Instance record : monitor := update_watch base.
Local Abbreviation known := (locals writable (alternative writable base) base).
Local Abbreviation check := (scan writable base).

Lemma lift_numbers : forall e, @numbers strict record e = true -> numbers e = true.
Proof.
  apply (expr_cases
    (fun e => @numbers strict record e = true -> numbers e = true)
    (fun s => @instructions strict record s = true -> instructions s = true)
    (fun i => @init_ok strict record i = true -> init_ok i = true)
    (fun c => @condition_ok strict record c = true -> condition_ok c = true)).
  all: try solve [intros [o|] H; [exact H|reflexivity]].
  all: unfold focus, record; destruct base;cbn [numbers instructions init_ok condition_ok tracking_updates check_body update_watch
    inspect_code proof_call_site reviewing_arguments paired exits andb]; intros;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat lazymatch goal with |- _ && _ = true => apply andb_true_intro; split end;
    first [reflexivity | assumption | match goal with H : false = true |- _ => discriminate H end
      | match goal with H : ?p -> ?q |- ?q => apply H; assumption end
      | match goal with H : forallb ?p ?xs = true |- forallb ?q ?xs = true =>
          apply (list_test _ p q xs); assumption end
      | match goal with H : ?p || false = true |- _ || _ = true =>
          apply orb_true_iff; left; apply orb_true_iff in H as [T|T]; [auto|discriminate] end].
Qed.

Lemma lift_list : forall es, forallb (@numbers strict record) es = true -> forallb numbers es = true.
Proof.
  intros es H. apply forallb_forall. intros e Here. apply lift_numbers.
  exact (proj1 (forallb_forall _ _) H e Here).
Qed.

Lemma lift_decl : forall xs t x i, decl_ok writable (fun _ => false) base xs t x i = true ->
  decl_ok writable (alternative writable base) base xs t x i = true.
Proof.
  intros * Ok. apply andb_prop in Ok as [Ok Class]. apply andb_prop in Ok as [Plain Init].
  unfold decl_ok. apply andb_true_intro. split; [|exact Class]. apply andb_true_intro.
  split; [exact Plain|]. destruct i; [reflexivity|apply lift_numbers; exact Init|apply lift_list; exact Init|apply lift_list; exact Init].
Qed.

Lemma eval_strict : forall clean xs env sc e, known clean xs env ->
  @numbers strict record e = true -> respects (evaluate sc env e).
Proof. intros * Env N. exact (eval_scope e (lift_numbers e N) sc env ltac:(discriminate 1) (local_linked _ _ _ _ _ _ Env)). Qed.

Lemma insert_strict : forall clean sc xs env e,
  known clean xs env -> inserted writable base xs e = true ->
  respects (evaluate sc env e).
Proof.
  intros * Env Test. apply (insert_expr _ _ _ _ _ _ _ (proj1 Env)).
  unfold inserted, insert_expression in *. destruct e;try discriminate Test.
  destruct e;try discriminate Test.
  apply andb_prop in Test as [C Req]. apply andb_prop in C as [C All].
  apply andb_prop in C as [Method N]. apply andb_true_intro. split;[|exact Req].
  apply andb_true_intro. split;[|exact (lift_list _ All)].
  apply andb_true_intro. exact (conj Method (lift_numbers _ N)).
Qed.

Lemma condition_value : forall clean sc xs env e, known clean xs env ->
  tested_value writable base xs e = true -> respects (evaluate sc env e).
Proof.
  intros * Env Test. apply orb_prop in Test as [N|P];[exact (eval_strict _ _ _ _ _ Env N)|].
  destruct e;try discriminate P. destruct u;try discriminate P. destruct e;try discriminate P.
  cbn [Text.eval]. apply bind_scope;[|intro; apply bind_scope;[apply truth_scope|intro;apply done_scope]].
  apply bind_scope;[eapply insert_strict;[exact Env|exact P]|].
  intro. destruct (intern _ _);[apply field_scope|apply fault_scope].
Qed.

Lemma checked_value : forall clean sc xs env e, known clean xs env ->
  @numbers strict record e || inserted writable base xs e = true ->
  respects (evaluate sc env e).
Proof.
  intros * Env Test. apply orb_prop in Test as [N|P].
  - exact (eval_strict _ _ _ _ _ Env N).
  - exact (insert_strict _ _ _ _ _ Env P).
Qed.

Lemma value_pass : forall clean fixed sc xs env e,
  (clean = true -> fixed = sc) -> known clean xs env ->
  statement_value writable base clean fixed xs e = true ->
  respects (evaluate sc env e).
Proof.
  intros * Scope Env Good. destruct e; try solve [exact (checked_value _ _ _ _ _ Env Good)].
  cbn [statement_value] in Good. apply andb_prop in Good as [Choice Test].
  apply (update_expr _ _ _ _ xs _ _ _ (proj1 Env)).
  apply andb_prop in Test as [N Check]. apply andb_prop in N as [Left Right].
  unfold update_site. apply andb_true_intro. split.
  - apply andb_true_intro. exact (conj (lift_numbers _ Left) (lift_numbers _ Right)).
  - apply orb_prop in Choice as [Equal|Named].
    + now rewrite <- (Scope Equal).
    + unfold namedb in Named. unfold safe_target in *. destruct (named_slot e1); [exact Check|discriminate].
Qed.

Lemma keep_other : forall clean xs env x l,
  known clean xs env -> negb (existsb (String.eqb x) xs) = true ->
  (match l with LFun f => allowed f | LType _ => tracking_updates = false | _ => True end) ->
  (clean = true -> match l with LType _ | LTypeOf _ => False | _ => True end) ->
  known clean xs ((x,l)::env).
Proof.
  intros * [[Links Known] Types] Fresh Act Alias. split; [split|].
  - now apply linked_cons.
  - intros y InList p Bind. unfold binding_at in Bind. cbn [assoc] in Bind.
    rewrite (fresh_name _ _ Fresh y InList) in Bind. exact (Known _ InList _ Bind).
  - intros On y. cbn [Text.declared map assoc fst snd].
    destruct (String.eqb y x); [destruct l; exact (Alias On)|exact (Types On y)].
Qed.

Definition passes (s : stmt) := forall clean fixed sc xs kind current env k,
  (clean = true -> fixed = sc) -> known clean xs env -> check clean fixed xs s = true ->
  (forall ls, known clean xs ls -> respects (k ls)) ->
  respects (execute sc kind current env s k).

Lemma pass_decl : forall t x i, passes (SDecl t x i).
Proof.
  intros t x i clean fixed sc xs kind current env k Scope Env Good Ret. cbn [scan] in Good.
  destruct (data_init i) eqn:D.
  - apply untracked_decl with (clean:=clean) (xs:=xs); [exact Env|now apply lift_decl|exact Ret].
  - apply andb_prop in Good as [Fresh Init].
    destruct i as [|e| |]; try destruct e; try discriminate D.
    pose proof (lift_numbers (ELambda l l0 o s) Init) as Test.
    pose proof (local_linked _ _ _ _ _ _ Env) as Links.
    cbn [Text.exec_stmt]. destruct (Text.lambda_result _ _ _); [|apply fault_scope].
    repeat match goal with |- respects (match ?v with _ => _ end) => destruct v end.
    all: apply Ret; apply keep_other; [exact Env|exact Fresh|intro; constructor; first [assumption|discriminate 1]|intros; exact I].
Qed.

Lemma selected_decl : forall clean fixed sc a b x, (clean = true -> fixed = sc) ->
  selected_name clean fixed a b = Some x ->
  exists t i, a = SDecl t x i /\ data_init i = true /\ negb (is_reference t) = true /\
    (if String.eqb x "key" then clean && term_key sc t i else tracks sc clean t i b) = true.
Proof.
  intros * Scope Pick. destruct a; try discriminate Pick. cbn [selected_name] in Pick.
  match type of Pick with (if ?p then _ else _) = _ => destruct p eqn:T; try discriminate Pick end.
  injection Pick as ->. apply andb_prop in T as [Name Test]. apply andb_prop in Name as [D Ref].
  do 2 eexists. split; [reflexivity|]. split; [exact D|]. split;[exact Ref|].
  destruct (String.eqb x "key").
  - destruct clean;[now rewrite <- (Scope eq_refl)|discriminate].
  - apply andb_prop in Test as [_ Test]. destruct clean.
    + now rewrite <- (Scope eq_refl).
    + unfold tracks. rewrite Ref, Test,orb_true_r. reflexivity.
Qed.

Lemma pass_seq : forall a b, passes a -> passes b -> passes (SSeq a b).
Proof.
  intros a b A B clean fixed sc xs kind current env k Scope Env Good Ret. cbn [scan] in Good.
  apply andb_prop in Good as [Ta Tb]. unfold following in Tb.
  destruct (selected_name clean fixed a b) as [x|] eqn:Pick.
  - destruct (selected_decl _ _ _ _ _ _ Scope Pick) as (t & i & -> & D & Ref & Track).
    cbn [scan] in Ta. rewrite D in Ta.
    eapply local_then; [exact Env|apply lift_decl; exact Ta|exact Ref|exact Track|].
    intros ls Here. eapply B; [exact Scope|exact Here|exact Tb|].
    intros ds [[Links Names] Types]. apply Ret. split; [split; [exact Links|]|exact Types].
    intros y Has. exact (Names y (or_intror Has)).
  - cbn [Text.exec_stmt]. eapply A; [exact Scope|exact Env|exact Ta|].
    intros ls Here. eapply B; [exact Scope|exact Here|exact Tb|exact Ret].
Qed.

Lemma test_names : forall clean sc xs env c k, known clean xs env ->
  testing writable base xs c = true ->
  (forall ls b, known clean xs ls -> respects (k ls b)) ->
  respects (Text.test kernel_names kernel_global kernel_layout kernel_tables marks sc env c k).
Proof.
  intros clean sc xs env [e|t x e] k Env Test Ret;
    apply andb_prop in Test as [Test Fresh]; cbn [Text.test]; apply bind_scope;
    [exact (condition_value _ _ _ _ e Env Test)| |exact (eval_strict _ _ _ _ e Env Test)|].
  - intro. apply bind_scope; [apply truth_scope|intro; apply Ret; exact Env].
  - intro. apply declared_links. intros [|[y [| | | |]] ls] Add; try apply fault_scope.
    all: apply bind_scope; [apply truth_scope|intro; apply Ret; eapply keep_names; [exact Fresh|exact Add|exact Env]].
Qed.

Lemma inner_pass : forall s, passes s -> forall clean fixed sc xs kind current env,
  (clean = true -> fixed = sc) -> known clean xs env -> check clean fixed xs s = true ->
  respects (execute sc kind current env s (fun _ => L.done CNext)).
Proof. intros s Body * Scope Env Good. eapply Body; [exact Scope|exact Env|exact Good|intros; apply done_scope]. Qed.

Lemma pass_range : forall t ys e a, passes a -> passes (SForRange t ys e a).
Proof.
  intros t ys e a A clean fixed sc xs kind current env k Scope Env Test Ret. cbn [scan] in Test.
  apply andb_prop in Test as [T Ta]. apply andb_prop in T as [E Fresh].
  pose proof (lift_numbers _ E) as N. pose proof (local_linked _ _ _ _ _ _ Env) as Links.
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
  apply reversed_scope; [discriminate 1|exact N|exact Links| |apply bind_scope; [apply (eval_scope e N); [discriminate 1|exact Links]|intro; apply range_scope; [discriminate 1|]]].
  all: intro; destruct ys as [|x [|y ys]]; [apply binding_names|apply declared_links|apply binding_names];
    intros ls Add; exact (inner_pass a A clean fixed sc xs kind current ls Scope
      (keep_names _ _ _ _ _ _ _ _ Fresh Add Env) Ta).
Qed.

Lemma pass_groups : forall e gs, Forall (fun g => passes (snd g)) gs -> passes (SSwitch e gs).
Proof.
  intros e gs H clean fixed sc xs kind current env k Scope Env Test Ret. cbn [scan] in Test.
  apply andb_prop in Test as [E N].
  cbn [Text.exec_stmt]. apply bind_scope; [exact (eval_strict _ _ _ _ _ Env E)|]. intro r.
  apply bind_scope; [apply read_scope|]. intro v. apply then_scope; [|apply Ret; exact Env]. apply switch_scope.
  induction H as [|[ls a] gs A _ IH]; [constructor|].
  cbn [forallb] in N. apply andb_prop in N as [T N].
  constructor; [exact (inner_pass a A _ _ _ _ _ _ _ Scope Env T)|exact (IH N)].
Qed.

Theorem program_pass : forall s, passes s.
Proof.
  apply (stmt_cases (fun _ => True) passes (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros clean fixed sc xs kind current env k Scope Env Test Ret. apply Ret. exact Env.
  - exact pass_seq.
  - intros a A clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [Text.exec_stmt]. apply then_scope; [exact (inner_pass a A _ _ _ _ _ _ _ Scope Env Test)|apply Ret; exact Env].
  - intros e _ clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [Text.exec_stmt]. apply bind_scope; [exact (value_pass _ _ _ _ _ _ Scope Env Test)|intro; apply Ret; exact Env].
  - intros t x i _. apply pass_decl.
  - intros t ys e _ clean fixed sc xs kind current env k Scope Env Test Ret.
    apply andb_prop in Test as [E Fresh]. cbn [Text.exec_stmt].
    apply bind_scope; [exact (checked_value _ _ _ _ e Env E)|]. intro. apply binding_names.
    intros ls Add. apply Ret. eapply keep_names; [exact Fresh|exact Add|exact Env].
  - intros x t clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [scan] in Test. apply andb_prop in Test as [T Aliased].
    apply andb_prop in T as [Dirty Fresh]. cbn [separate_names forallb] in Fresh.
    apply andb_prop in Fresh as [Fresh _]. cbn [Text.exec_stmt].
    destruct (declared_like t); [|discriminate].
    destruct (assoc _ _) as [[| | | |]|]; try apply fault_scope.
    all: apply Ret; apply keep_other; [exact Env|exact Fresh|exact I|intro Eq; rewrite Eq in Dirty; discriminate].
  - intros clean fixed sc xs kind current env k Scope Env Test Ret. apply Ret. exact Env.
  - intros o _ clean fixed sc xs kind current env k Scope Env Test Ret. apply return_scope.
    + discriminate 1.
    + destruct o; [apply lift_numbers; exact Test|reflexivity].
    + exact (local_linked _ _ _ _ _ _ Env).
  - intros es _ clean fixed sc xs kind current env k Scope Env Test Ret. destruct kind; [|apply fault_scope].
    cbn [Text.exec_stmt]. apply bind_scope.
    + apply arguments_scope, at_env; [discriminate 1|exact (local_linked _ _ _ _ _ _ Env)|exact (list_scope_checked es (lift_list _ Test))].
    + intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
  - intros flag first c a b First _ A B clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [scan] in Test. apply andb_prop in Test as [T Tb]. apply andb_prop in T as [T Ta].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt].
    apply then_scope; [|apply Ret; exact Env]. eapply First; [exact Scope|exact Env|exact Tf|]. intros ls Ls.
    eapply test_names; [exact Ls|exact Tc|]. intros ds [|] Ds.
    + exact (inner_pass a A _ _ _ _ _ _ _ Scope Ds Ta).
    + exact (inner_pass b B _ _ _ _ _ _ _ Scope Ds Tb).
  - intros c a _ A clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [scan] in Test. apply andb_prop in Test as [Tc Ta].
    destruct c as [e|t x e]; cbn [Text.exec_stmt]; apply then_scope; [|apply Ret; exact Env| |apply Ret; exact Env].
    + apply loop_scope; [|exact (inner_pass a A _ _ _ _ _ _ _ Scope Env Ta)|apply done_scope].
      apply andb_prop in Tc as [E _]. apply bind_scope; [exact (condition_value _ _ _ _ e Env E)|apply truth_scope].
    + apply loop_scope; [apply done_scope| |apply done_scope].
      eapply test_names; [exact Env|exact Tc|]. intros ls [|] Ls; [exact (inner_pass a A _ _ _ _ _ _ _ Scope Ls Ta)|apply done_scope].
  - intros first c e a First _ _ A clean fixed sc xs kind current env k Scope Env Test Ret.
    cbn [scan] in Test. apply andb_prop in Test as [T Ta]. apply andb_prop in T as [T Te].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
    eapply First; [exact Scope|exact Env|exact Tf|]. intros ls Ls.
    apply loop_scope; [|exact (inner_pass a A _ _ _ _ _ _ _ Scope Ls Ta)|].
    + apply bind_scope; [exact (eval_strict _ _ _ _ c Ls Tc)|apply truth_scope].
    + apply bind_scope; [exact (eval_strict _ _ _ _ e Ls Te)|intro; apply done_scope].
  - intros t ys e a _ A. now apply pass_range.
  - intros e gs _ H. now apply pass_groups.
  - intros clean fixed sc xs kind current env k Scope Env Test Ret. apply done_scope.
  - intros clean fixed sc xs kind current env k Scope Env Test Ret. apply done_scope.
  - intros o _ clean fixed sc xs kind current env k Scope Env Test Ret. cbn [Text.exec_stmt]. leaf_scopes.
  - intros a hs A H clean fixed sc xs kind current env k Scope Env Test Ret. discriminate Test.
Qed.

End LocalCheck.
