(* Declarations inherit their type check from the enclosing function.
   The syntactic check here covers explicit calls only. All implicit
   numbers and dynamic operand orders were checked for arbitrary inputs. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput
  NativeKernelEncoding NativeUnrBufferOperands NativeUnrBufferPushText NativeUnrBufferDispatch NativeUnrBufferExpressions NativeUnrBufferControl.
From CppL Require NativeCxxAllocationProgram NativeUnrMarksSurvey NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation run_expr :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run_stmt :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section Measurement.
Context {review : traversal} {watch : monitor}.

Lemma measurement_point : forall P : command -> Prop,
  (forall p k, (forall v, P (k v)) -> P (Load p k)) ->
  (forall p st k, (forall q, P (k q)) -> P (Part p st k)) ->
  (forall op, P (Stuck op)) ->
  forall r k, (forall p, P (k p)) -> P (L.pointee r k).
Proof.
  intros P LoadAt PartAt Fault r k H. unfold L.pointee, L.sequel, L.done, L.fault.
  assert (Read : forall r k, (forall v, P (k v)) -> P (L.read r k)).
  { intros [v|q|q] ret K; [apply K|apply LoadAt|apply LoadAt]; exact K. }
  apply Read. intros v. destruct v; try apply Fault.
  all: repeat match goal with
    | |- context [match ?w with _ => _ end] => is_var w; destruct w
    end; try apply H; try apply Fault; try solve [apply PartAt; exact H].
  apply LoadAt. intros w. destruct w; try apply Fault; try solve [apply PartAt; exact H].
  destruct (Nat.ltb _ _); [apply PartAt; exact H|apply Fault].
Qed.

Lemma preparing_point : forall K r k, (forall p, preparing K (k p)) ->
  preparing K (L.pointee r k).
Proof.
  intro K. exact (measurement_point (preparing K) (fun _ _ H => H) (fun _ _ _ H => H) (fun _ => I)).
Qed.
Lemma preparing_value : forall K q r k, (forall v, scoped K closed (k v)) ->
  preparing K (Load (NativeCxxValue.member q F_facts)
    (fun v => L.observe MSize v (fun n => Invoke 95 [r;RVal n] k))).
Proof.
  intros K q r k Ret v.
  change (preparing K
    (L.given NativeUnrTarget.Library (size_of v) (fun n => Invoke 95 [r;RVal (VSize n)] k))).
  destruct (size_of v) as [n|]; [exact Ret|exact I].
Qed.
Lemma preparing_arrow : forall K p k, (forall q, preparing K (k (RLoc q))) ->
  preparing K (Text.arrow (arrows kernel_tables) (RLoc p) k).
Proof.
  intros K p k H. unfold Text.arrow, L.sequel. intros v. destruct v;
    try solve [apply preparing_point; exact H].
  change (arrows kernel_tables) with [(7%positive,16%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _); [|exact I]. split.
  - split; [now left; right|eexists; reflexivity].
  - intro r. apply preparing_point; exact H.
Qed.
Lemma preparing_measure : forall K env r k, (forall v, scoped K closed (k v)) ->
  preparing K (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
    (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks check_scope env) [count_argument])
    (Text.marked_method kernel_layout kernel_tables marks "FrameBuffer" "reserve" r) k).
Proof.
  intros K env r k Ret.
  change (preparing K
    (Text.variable_named kernel_names kernel_global kernel_tables check_scope env "arithmetic"
      (fun a => Text.arrow (arrows kernel_tables) a
        (fun obj => Text.field_access false F_facts obj (fun b =>
          L.read b (fun v => L.observe MSize v (fun n => Invoke 95 [r;RVal n] k))))))).
  unfold Text.variable_named. destruct (assoc "arithmetic" env) as [[| | | |]|];
    try exact I; apply preparing_arrow; intro q; exact (preparing_value K q r k Ret).
Qed.
End Measurement.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition body_ok (f : func) :=
  at_heap_level f ||
    (negb (NativeCxxParser.member_of (fn_class f) (mk_classes marks)) &&
     match fn_body f with Some s => instructions s | None => true end).

Definition no_local_buffers (f : func) :=
  at_heap_level f || match fn_body f with Some s => unmarked_locals s | None => true end.

Theorem checked_entries : forallb (fun x => negb (body_selected (fst x)) ||
  (body_ok (snd x) && (all_entries || no_local_buffers (snd x)))) kernel_functions = true.
Proof. unfold body_ok, no_local_buffers. destruct review as [[[]]| | |? ? [|]| | |], watch as [[[] []]|addr|addr| |base| ]; vm_compute; reflexivity. Qed.

Lemma destroy_scope : forall A (last : L.prog unit) (p : L.prog A),
  inspecting_exit (cleanup_call (last (fun _ => Cleaned))) (respects last) ->
  respects p -> respects (L.destroying last p).
Proof.
  intros A last p Last Body K k Ret. split; [exact I|]. split.
  - change (inspecting_exit (cleanup_call (last (fun _ => Cleaned)))
      (forall e, scoped (Unwinding e :: K) closed (last (fun _ => Cleaned)))).
    unfold inspecting_exit in *. destruct exits.
    + split; [exact (proj1 Last)|]. intro e. apply (proj2 Last). intros. exact I.
    + intro e. apply Last. intros. exact I.
  - apply Body. intro a. apply quiet_scope; [exact (exit_rest _ _ Last)|]. intro. apply Ret.
Qed.

Lemma plain_object : forall A t v (k : place -> L.prog A),
  (forall p, respects (k p)) -> respects (Text.with_object kernel_tables marks None t v k).
Proof.
  intros A t v k Ret. unfold Text.with_object. apply cell_scope. intro p.
  cbn [Text.constructor_of Text.destructor_of]. destruct (destructor kernel_tables t) as [p0|] eqn:D; [|apply Ret].
  apply destroy_scope; [|apply Ret].
  assert (Last : respects (L.sequel (Text.call p0 [RLoc p]) (fun _ => L.done tt))).
  { apply bind_scope; [|intro; apply done_scope]. apply ordinary_call. destruct t; try discriminate D.
    eapply ordinary_user; [|exact D]. destruct review; vm_compute; reflexivity. }
  unfold inspecting_exit. destruct exits; [split; [|exact Last]|exact Last].
  assert (Dtor : destructors kernel_tables = [(9%positive,25%positive)]) by (vm_compute; reflexivity).
  destruct t; try discriminate D. cbn [destructor] in D. rewrite Dtor in D.
  cbn [for_class] in D. destruct (Pos.eqb _ _) eqn:C; [|discriminate D].
  injection D as <-. exists 25%positive,p. split; [right; reflexivity|reflexivity].
Qed.

Lemma test_scope : forall sc env c k, valid_scope sc -> condition_ok c = true -> linked env ->
  (forall ls b, linked ls -> respects (k ls b)) ->
  respects (Text.test kernel_names kernel_global kernel_layout kernel_tables marks sc env c k).
Proof.
  intros sc env [e|t x e] k Scope Test Env Ret; cbn [Text.test]; apply bind_scope;
    [apply (eval_scope e Test); assumption| |apply (eval_scope e Test); assumption|].
  - intro. apply bind_scope; [apply truth_scope|intro; apply Ret; exact Env].
  - intro. apply declare_scope. intros [|[y [| | | |]] ls] L; try apply fault_scope.
    all: apply bind_scope; [apply truth_scope|intro; apply Ret; exact (L Env)].
Qed.

Lemma finish_scope : forall kind r, respects (Text.finish kernel_layout kind r).
Proof. intros. unfold Text.finish. leaf_scopes. Qed.

Lemma leaving_scope : forall sc x p, valid_scope sc -> respects (Text.leaving marks sc x p).
Proof.
  intros sc x p Scope. unfold Text.leaving. destruct (given_here _ _ _) eqn:Given; [|apply load_scope].
  assert (Out : client_only = false).
  { destruct client_only eqn:Here; [|reflexivity].
    rewrite (proj2 (proj2 (proj2 (no_dispatch _ (Scope Here))))) in Given. discriminate. }
  destruct (table_entry _ _ _) eqn:T; [|apply load_scope].
  apply bind_scope; [apply ordinary_call; exact (table_number _ _ _ Out T (fun _ => eq_refl))|apply read_scope].
Qed.

Lemma return_scope : forall sc kind current env o k, valid_scope sc -> instructions (SReturn o) = true -> linked env ->
  respects (run_stmt sc kind current env (SReturn o) k).
Proof.
  intros sc kind current env [e|] k Scope Test Env; [|apply done_scope].
  pose proof (eval_scope e Test sc env Scope Env) as E.
  destruct e; try solve [apply bind_scope; [exact E|apply finish_scope]].
  destruct kind; try solve [apply bind_scope; [exact E|apply finish_scope]].
  cbn [Text.exec_stmt]. destruct (assoc _ _) as [[| | | |]|];
    try solve [apply bind_scope; [exact E|apply finish_scope]].
  apply bind_scope; [apply leaving_scope; exact Scope|]. intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
Qed.

Definition facts_decl :=
  SDecl (TyName "FrameBuffer" [TyName "Proposition" []]) "facts" INone.
Definition facts_call :=
  SExpr (ECall (EMember (EId "facts" []) "reserve") [count_argument]).

Lemma pair_shape : forall a b, pair_site a b = true ->
  a = facts_decl /\ exists tail, b = SSeq facts_call tail.
Proof.
  intros a b H. unfold pair_site in H. apply andb_prop in H as [Open Site].
  unfold facts_open in Open.
  repeat lazymatch type of Open with
  | (match ?e with _ => _ end) = true => destruct e; try discriminate Open
  end.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
  repeat match goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  cbn beta iota in Site.
  lazymatch goal with
  | es : list expr |- _ =>
    pose proof (reserve_syntax "facts" [] es (or_intror (or_introl eq_refl)) Site) as ->
  end.
  split; [reflexivity|eexists; reflexivity].
Qed.

Lemma facts_scope : forall (r : inspection) kind current env k, @linked r watch env ->
  (forall ls, @linked r watch ls -> @respects r watch control (k ls)) ->
  @respects r watch control
    (run_stmt check_scope kind current env facts_decl
      (fun ls => run_stmt check_scope kind current ls facts_call k)).
Proof.
  intros r kind current env k Env Ret K finish Done. unfold facts_decl.
  assert (Mark : named_class (mk_classes marks)
    (TyName "FrameBuffer" [TyName "Proposition" []]) = Some "FrameBuffer") by (vm_compute; reflexivity).
  assert (Ty : local_type kernel_names check_scope (Text.declared env)
    (TyName "FrameBuffer" [TyName "Proposition" []]) = Some (RVec (RClass C_Proposition))) by reflexivity.
  rewrite (NativeUnrMarksSurvey.declaration_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Mark eq_refl (or_introl eq_refl) Ty).
  apply object_branch; [|exact Done]. intros a K' ret Back Fresh.
  set (ls := ("facts", LObj (RVec (RClass C_Proposition)) (at_cell a)) :: env).
  assert (Tail : @scoped r watch K' closed (k ls ret)).
  { apply Ret; [apply linked_cons; [exact Env|exact I]|exact Back]. }
  refine (@measure_operand r watch eq_refl ls (RLoc (at_cell a)) (Fresh eq_refl _) K'
    (fun _ => k ls ret) (fun _ => Tail)).
  destruct watch; [exact I|exact I| |exact I|exact I|exact I].
  exact (@preparing_measure r (UntilReserve addr) K' ls (RLoc (at_cell a))
    (fun _ => k ls ret) (fun _ => Tail)).
Qed.

Section Function.
Variable sc : scope.
Hypothesis Scope : valid_scope sc.
Variable binders : list (string * cty).
Hypothesis LocalType : forall x t n env, In (x,t) binders ->
  named_class (mk_classes marks) t = Some n ->
  match review with
  | Inspect _ | SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ => sc = check_scope /\ n = "FrameBuffer" /\ exists c, local_type kernel_names sc env t = Some (RVec (RClass c))
  | WithoutCheck | ClientRegion => False
  end.

Definition contained s := incl (stmt_binders s) binders.
Definition executes s := contained s -> instructions s = true ->
  forall kind current env k, linked env -> (forall ls, linked ls -> respects (k ls)) -> respects (run_stmt sc kind current env s k).

Lemma local_object : forall t x i, executes (SDecl t x i).
Proof.
  intros t x i InScope Test kind current env k Env Ret.
  assert (Binder : In (x,t) binders) by (apply InScope; left; reflexivity).
  cbn [instructions] in Test.
  assert (Unmarked : forall u, Text.constructed_class marks t i = None ->
    respects (L.sequel (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks sc env u i)
      (fun v => Text.with_object kernel_tables marks (Text.constructed_class marks t i) u v
        (fun p => k ((x,LObj (declared_type kernel_names kernel_global kernel_tables sc
          (Text.declared env) u i) p) :: env))))).
  { intros u N. rewrite N. apply bind_scope; [apply init_scope; [exact Test|exact Scope|exact Env]|].
    intro. apply plain_object. intro. apply Ret. apply linked_cons; [exact Env|exact I]. }
  destruct (Text.constructed_class marks t i) as [n|] eqn:Class.
  - destruct i as [|e|es|[|e es]]; try discriminate Class;
      destruct (is_reference t) eqn:Ref.
    all: lazymatch type of Ref with
    | _ = true => cbn [Text.exec_stmt]; rewrite Ref; apply fault_scope
    | _ = false => pose proof (LocalType x t n (Text.declared env) Binder Class) as TypeHere;
       eapply declared_object;
       [destruct review; [reflexivity|contradiction|reflexivity|reflexivity|reflexivity|reflexivity|contradiction]|exact Class|
        destruct review; [exact (proj2 TypeHere)|contradiction|exact (proj2 TypeHere)|exact (proj2 TypeHere)|exact (proj2 TypeHere)|exact (proj2 TypeHere)|contradiction]|
        exact Ref|auto|intros ls L; apply Ret; exact (L Env)]
    end.
  - pose proof (fun u => Unmarked u eq_refl) as Plain. rewrite <- Class in Plain.
    assert (Reference : forall e, numbers e = true ->
      respects (L.sequel (run_expr sc env e)
        (fun r => Text.declare kernel_names kernel_layout marks sc t x r env k))).
    { intros e E. apply bind_scope; [apply (eval_scope e E); assumption|intro; apply declare_scope; intros ls L; apply Ret; exact (L Env)]. }
    destruct i as [|e|es|es]; try destruct e; cbn [Text.exec_stmt].
    all: lazymatch goal with
    | |- respects (if is_reference ?ty then _ else _) =>
      destruct (is_reference ty);
      [lazymatch goal with |- respects (L.fault _) => apply fault_scope | _ => apply Reference; exact Test end
      |destruct (local_type kernel_names sc (Text.declared env) t); [apply Plain|apply fault_scope]]
    | _ => destruct (Text.lambda_result _ _ _); [|apply fault_scope];
      repeat match goal with |- respects (match ?v with _ => _ end) => destruct v end;
      apply Ret; (apply linked_cons; [exact Env|intro; constructor; assumption])
    end.
Qed.

Definition inner kind current env s := run_stmt sc kind current env s (fun _ => L.done CNext).

Lemma inner_scope : forall s, executes s -> contained s -> instructions s = true ->
  forall kind current env, linked env -> respects (inner kind current env s).
Proof. intros s E C N kind curr env Env. apply E; [exact C|exact N|exact Env|intros; apply done_scope]. Qed.

Lemma reversed_scope : forall e env body forward, numbers e = true -> linked env ->
  (forall p, respects (body p)) -> respects forward ->
  respects (on_reversed e (fun a => L.sequel (run_expr sc env a)
    (fun r => L.sequel (L.elements r) (fun ps => L.for_each (rev ps) body))) forward).
Proof.
  intros e env body forward N Env B F. destruct e; try exact F.
  destruct e; try exact F. destruct l as [|a [|b es]]; try exact F.
  cbn [on_reversed]. destruct (String.eqb _ _); [|exact F].
  cbn [numbers forallb] in N. apply andb_prop in N as [N _]. apply andb_prop in N as [N _]. apply andb_prop in N as [N _].
  apply andb_prop in N as [_ N]. apply andb_prop in N as [N _].
  apply bind_scope; [apply (eval_scope a N); assumption|]. intro. apply bind_scope; [apply elements_scope|].
  intro. apply each_place. exact B.
Qed.

Lemma range_body : forall t xs e a, executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a A InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope.
  apply incl_app_inv in InScope as [_ InScope]. apply incl_app_inv in InScope as [_ InScope].
  cbn [instructions] in Test. apply andb_prop in Test as [E Test].
  pose proof (inner_scope a A InScope Test kind current) as Inner.
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
  apply reversed_scope; [exact E|exact Env| |apply bind_scope; [apply (eval_scope e E); assumption|intro; apply range_scope; [exact Scope|]]].
  all: intro; destruct xs as [|x [|y ys]]; [apply binding_scope|apply declare_scope|apply binding_scope];
    intros ls L; apply Inner; exact (L Env).
Qed.

Lemma groups_scope : forall e gs, Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs H InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [_ Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [E N].
  cbn [Text.exec_stmt]. apply bind_scope; [apply (eval_scope _ E); assumption|]. intro r.
  apply bind_scope; [apply read_scope|]. intro v. apply then_scope; [|apply Ret; exact Env]. apply switch_scope.
  induction H as [|[ls a] gs A _ IH]; [constructor|].
  cbn [forallb] in N. apply andb_prop in N as [T N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. constructor; [exact (inner_scope a A I T kind current env Env)|].
  apply IH; assumption.
Qed.

Lemma try_scope : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs A H InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [Ia Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [T Pass]. apply andb_prop in T as [T N].
  assert (Safe : exits = true -> forallb (fun h => NativeCxxAllocationProgram.propagates (fst h)) hs = true).
  { intro E. now rewrite E in Pass. } clear Pass.
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
  apply handlers_scope; [exact (inner_scope a A Ia T kind current env Env)|].
  intro ex. induction H as [|[t s] hs S _ IH]; [discriminate|].
  cbn [forallb] in N. apply andb_prop in N as [Ts N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. cbn [Text.handler]. destruct (catches t ex) eqn:Caught.
  - intros q Eq. injection Eq as <-. unfold inspecting_exit. destruct exits eqn:E; [split|].
    + exact (NativeCxxAllocationProgram.caught_exception t ex (proj1 (andb_prop _ _ (Safe eq_refl))) Caught).
    + exact (inner_scope s S I Ts kind (Some ex) env Env).
    + exact (inner_scope s S I Ts kind (Some ex) env Env).
  - apply IH; [exact J|exact N|]. intro E. exact (proj2 (andb_prop _ _ (Safe E))).
Qed.

Definition with_tail s := executes s /\
  match s with SSeq _ tail => executes tail | _ => True end.

Lemma statements_and_tails : forall s, with_tail s.
Proof.
  apply (stmt_cases (fun _ => True) with_tail (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - split; [|exact I]. intros _ _ kind current env k Env Ret. apply Ret. exact Env.
  - intros a b [A _] [B Tail]. split; [|exact B]. intros C T kind current env k Env Ret. unfold contained in C.
    cbn [stmt_binders] in C. apply incl_app_inv in C as [I J].
    cbn [instructions] in T.
    destruct (paired && inspect_code && pair_site a b) eqn:Pair.
    { apply andb_prop in Pair as [_ Pair]. destruct (pair_shape _ _ Pair) as [-> [tail ->]].
      assert (Mark : named_class (mk_classes marks)
          (TyName "FrameBuffer" [TyName "Proposition" []]) = Some "FrameBuffer") by (vm_compute; reflexivity).
      pose proof (LocalType "facts" _ _ [] (I _ (or_introl eq_refl)) Mark) as Local.
      unfold executes in Tail. destruct review as [r| | | | | |]; [|contradiction|discriminate|discriminate|discriminate|discriminate|discriminate]. destruct Local as [Eq _]. rewrite Eq.
      apply (facts_scope r); [exact Env|]. intros ls L.
      rewrite <- Eq. exact (Tail J T kind current ls k L Ret). }
    apply andb_prop in T as [M N].
    cbn [Text.exec_stmt]. apply A; [exact I|exact M|exact Env|]. intros ls L. apply B; assumption.
  - intros a [A _]. split; [|exact I]. intros C T kind current env k Env Ret. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
    exact (inner_scope a A C T kind current env Env).
  - intros e _. split; [|exact I]. intros _ T kind current env k Env Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T); assumption|intro; apply Ret; exact Env].
  - intros t x i _. split; [apply local_object|exact I].
  - intros t xs e _. split; [|exact I]. intros _ T kind current env k Env Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T); assumption|intro; apply binding_scope; intros ls L; apply Ret; exact (L Env)].
  - intros x t. split; [|exact I]. intros _ T kind current env k Env Ret. cbn [Text.exec_stmt].
    cbn [instructions] in T. destruct (declared_like t).
    + scope_steps ltac:(fun _ => apply Ret; apply linked_cons; [exact Env|exact I]).
    + destruct (resolved _ _ _); [|apply fault_scope]. apply Ret, linked_cons; [exact Env|].
      destruct tracking_updates; [discriminate|reflexivity].
  - split; [|exact I]. intros _ _ kind current env k Env Ret. apply Ret. exact Env.
  - intros o _. split; [|exact I]. intros _ T kind current env k Env Ret. apply return_scope; assumption.
  - intros es _. split; [|exact I]. intros _ T kind current env k Env Ret. destruct kind; [|apply fault_scope].
    cbn [Text.exec_stmt]. apply bind_scope; [apply arguments_scope; apply at_env; [exact Scope|exact Env|exact (list_scope_checked es T)]|].
    intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
  - intros flag first c a b [First _] _ [A _] [B _]. split; [|exact I]. intros C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [Ia Ib].
    cbn [instructions] in T. apply andb_prop in T as [T Tb]. apply andb_prop in T as [T Ta].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt].
    apply then_scope; [|apply Ret; exact Env]. apply First; [exact Ifirst|exact Tf|exact Env|]. intros ls L.
    apply test_scope; [exact Scope|exact Tc|exact L|]. intros ls' [|] L'.
    + exact (inner_scope a A Ia Ta kind current ls' L').
    + exact (inner_scope b B Ib Tb kind current ls' L').
  - intros c a _ [A _]. split; [|exact I]. intros C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [Tc Ta].
    destruct c as [e|t x e]; cbn [Text.exec_stmt]; apply then_scope; [|apply Ret; exact Env| |apply Ret; exact Env].
    + apply loop_scope; [|exact (inner_scope a A Ia Ta kind current env Env)|apply done_scope].
      apply bind_scope; [apply (eval_scope e Tc); assumption|apply truth_scope].
    + apply loop_scope; [apply done_scope| |apply done_scope].
      apply test_scope; [exact Scope|exact Tc|exact Env|]. intros ls [|] L; [exact (inner_scope a A Ia Ta kind current ls L)|apply done_scope].
  - intros first c e a [First _] _ _ [A _]. split; [|exact I]. intros C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [T Ta]. apply andb_prop in T as [T Te].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
    apply First; [exact Ifirst|exact Tf|exact Env|]. intros ls L.
    apply loop_scope; [|exact (inner_scope a A Ia Ta kind current ls L)|].
    + apply bind_scope; [apply (eval_scope c Tc); assumption|apply truth_scope].
    + apply bind_scope; [apply (eval_scope e Te); assumption|intro; apply done_scope].
  - intros t xs e a _ [A _]. split; [|exact I]. apply range_body. exact A.
  - intros e gs _ H. split; [|exact I]. apply groups_scope. eapply Forall_impl; [|exact H]. intros x [A _]. exact A.
  - split; [|exact I]. intros _ _ kind current env k Env Ret. apply done_scope.
  - split; [|exact I]. intros _ _ kind current env k Env Ret. apply done_scope.
  - intros o _. split; [|exact I]. intros _ _ kind current env k Env Ret. cbn [Text.exec_stmt]. leaf_scopes.
  - intros a hs [A _] H. split; [|exact I]. apply try_scope; [exact A|]. eapply Forall_impl; [|exact H]. intros x [B _]. exact B.
Qed.

Lemma statements_scope : forall s, executes s.
Proof. intro s. exact (proj1 (statements_and_tails s)). Qed.

End Function.

Lemma object_names : forallb (fun pair =>
  member_of (fn_class (snd pair)) (mk_classes marks) ||
  forallb (fun b => match named_class (mk_classes marks) (snd b) with
    | None => true
    | Some _ => match declared_class marks (scope_of (snd pair)) (fst b) with
        | Some _ => true | None => false end
    end) (function_binders (snd pair))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Lemma body_with_test : forall j f s, kernel_function j = Some f -> valid_scope (scope_of f) ->
  body_ok f && (all_entries || no_local_buffers f) = true ->
  fn_body f = Some s -> block_scope (scope_of f) s.
Proof.
  intros j f s Found Scope Test Body. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  pose proof (lookup_in _ _ _ _ Look) as Listed.
  apply andb_prop in Test as [Test Plain]. unfold body_ok in Test. rewrite Client, Body in Test.
  cbn [orb] in Test. apply andb_prop in Test as [C T]. apply negb_true_iff in C.
  intros kind env Env.
  assert (Typed : forall x t n ls, In (x,t) (stmt_binders s) ->
    named_class (mk_classes marks) t = Some n ->
    match review with
    | Inspect _ | SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ => scope_of f = check_scope /\ n = "FrameBuffer" /\ exists c, local_type kernel_names (scope_of f) ls t = Some (RVec (RClass c))
    | WithoutCheck | ClientRegion => False
    end).
  { intros x t n ls Binder Mark.
    assert (Local : scope_of f = check_scope /\ n = "FrameBuffer" /\
        exists c, local_type kernel_names (scope_of f) ls t = Some (RVec (RClass c))).
    { assert (B : In (x,t) (function_binders f)).
      { unfold function_binders. rewrite Body. apply in_or_app. right.
        apply in_or_app. right. apply in_or_app. right. exact Binder. }
      split; [|exact (marked_local _ _ _ _ _ _ Listed C B Mark)].
      pose proof (proj1 (forallb_forall _ _) object_names (j,f) Listed) as Names.
      cbn [snd] in Names. rewrite C in Names. cbn [orb] in Names.
      pose proof (proj1 (forallb_forall _ _) Names (x,t) B) as Name.
      cbn [fst snd] in Name. rewrite Mark in Name.
      destruct (declared_class _ _ _) as [c|] eqn:Found; [exact (proj1 (local_objects _ _ _ Found))|discriminate]. }
    destruct review; [exact Local| |exact Local|exact Local|exact Local|exact Local|].
    all: unfold no_local_buffers in Plain; rewrite Client, Body in Plain;
      cbn [all_entries orb] in Plain;
      pose proof (proj1 (forallb_forall _ _) Plain (x,t) Binder) as No;
      cbn [snd] in No; rewrite Mark in No; discriminate. }
  apply (statements_scope (scope_of f) Scope (stmt_binders s) Typed s (incl_refl _) T); [exact Env|].
  intros. apply done_scope.
Qed.

Lemma body_in_scope : forall j f s, kernel_function j = Some f ->
  body_selected j = true -> fn_body f = Some s -> block_scope (scope_of f) s.
Proof.
  intros j f s Found Allowed Body. refine (body_with_test _ _ _ Found _ _ Body).
  { intro Client. destruct review; try discriminate Client. change (client_number j = true) in Allowed.
    unfold client_number in Allowed. rewrite Found in Allowed.
    destruct (mark_at _ _); [discriminate|]. destruct (table_at _ _); [discriminate|].
    exact (proj2 (andb_prop _ _ Allowed)). }
  unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) checked_entries (j,f) (lookup_in _ _ _ _ Look)) as Test.
  cbn [fst snd] in Test. rewrite Allowed in Test. exact Test.
Qed.

End Inspection.

Section Inspection.
Context {review : inspection} {watch : monitor}.

Theorem checked_bodies : forallb (fun x => body_ok (snd x)) kernel_functions = true.
Proof.
  apply forallb_forall. intros x H.
  pose proof (proj1 (forallb_forall _ _) (@checked_entries review watch) x H) as E.
  cbn [body_selected all_entries] in E. rewrite orb_true_r in E. exact (proj1 (andb_prop _ _ E)).
Qed.

Theorem all_bodies : bodies_checked.
Proof.
  intros j f s Found. exact (@body_in_scope review watch j f s Found (orb_true_r _)).
Qed.

Theorem captured_functions : functions_checked.
Proof. exact (from_bodies eq_refl all_bodies). Qed.

End Inspection.

Theorem captured_disciplines : use_sites -> disciplines.
Proof.
  intros Sites i G d Ow Fit Le. destruct (Sites i G d Ow Fit Le) as [L P].
  exact (conj (body_checked _ (libraries_checked _ (source_checked eq_refl captured_functions _ L))) P).
Qed.

Theorem stays_at_sites : use_sites -> reserve_origin -> stays.
Proof. intro Sites. exact (stays_from_inputs (captured_disciplines Sites)). Qed.

Theorem after_statements : use_sites -> reserve_origin -> m7 host.
Proof. exact (after_expressions all_bodies). Qed.
