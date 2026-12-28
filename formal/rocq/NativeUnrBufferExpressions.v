(* Check explicit call numbers in the syntax. Implicit calls have already
   been checked for every choice of arguments in Dispatch. An Apply
   suspends the continuation. Its body is checked at entry. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput
  NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferPushText NativeUnrBufferPremiseText
  NativeUnrBufferSwapOperands.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation run_expr :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition evaluates e := forall sc env, linked env -> respects (run_expr sc env e).
Definition expression e := numbers e = true -> evaluates e /\
  match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a
  | EBraced _ es => Forall evaluates es | _ => True end.

Lemma all_eval : forall es, Forall expression es -> forallb numbers es = true -> Forall evaluates es.
Proof.
  intros es H Test. apply Forall_forall. intros x X.
  exact (proj1 (proj1 (Forall_forall _ _) H x X (proj1 (forallb_forall _ _) Test x X))).
Qed.

Lemma at_env : forall sc env es, linked env -> Forall evaluates es ->
  Forall (fun e => respects (run_expr sc env e)) es.
Proof. intros sc env es Env H. induction H; constructor; [apply H; exact Env|exact IHForall]. Qed.

Lemma actual_scope : forall A sc env skip still b es (k : list rv -> L.prog A),
  linked env -> Forall evaluates es -> (forall rs, respects (k rs)) ->
  respects (L.operands b (Text.roles_in skip still (run_expr sc env) es) k).
Proof.
  intros. apply operands_scope; [apply roles_scope; apply at_env|]; assumption.
Qed.

Lemma unit_scope : forall A sc env skip still code modes es (k : list rv -> L.prog A),
  linked env -> Forall evaluates es -> (forall rs, respects (k rs)) ->
  respects (Text.parameter_units kernel_layout marks code modes (Text.roles_in skip still (run_expr sc env) es) k).
Proof.
  intros. apply units_scope; [apply roles_scope; apply at_env|]; assumption.
Qed.

Lemma named_scope : forall f ts es,
  (if inspect_code then push_site (EId f ts) es else true) = true ->
  Forall evaluates es -> Forall instance_ok es -> evaluates (ECall (EId f ts) es).
Proof.
  intros f ts es Site Args Instances sc env Env. cbn [Text.eval].
  destruct (assoc f env) as [[| | | |]|] eqn:Binding; try apply fault_scope.
  - apply actual_scope; [exact Env|exact Args|]. intros rs ? ? Ret. apply applying_checked; [exact (proj1 Env _ _ Binding)|exact Ret].
  - destruct (String.eqb f "std::visit").
    + destruct es; [apply fault_scope|]. apply bind_scope; [apply (Forall_inv Args); exact Env|intro; apply visit_scope; [exact Env|exact (Forall_inv_tail Instances)]].
    + destruct (String.eqb f "std::ranges::merge").
      * destruct es as [|a [|b [|o [|fn [|z zs]]]]]; try apply fault_scope.
        pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail Instances)))) as Good.
        all: destruct fn; try apply fault_scope.
        apply bind_scope; [apply (Forall_inv Args); exact Env|]. intro.
        apply bind_scope; [apply (Forall_inv (Forall_inv_tail Args)); exact Env|]. intro.
        apply bind_scope; [apply (Forall_inv (Forall_inv_tail (Forall_inv_tail Args))); exact Env|]. intro.
        apply merge_scope. intros. apply bind_scope; [|apply truth_scope].
        intros ? ? Ret. apply applying_checked; [intro; constructor; assumption|exact Ret].
      * destruct (_ && _).
        -- apply type_args_scope. intro.
           destruct (String.eqb_spec f "std::swap") as [->|Other].
           ++ destruct inspect_code eqn:Mode.
              ** apply exchange_scope. exact Site.
              ** apply actual_scope; [exact Env|exact Args|]. intro. apply free_scope.
                 intro. apply Forall_forall. intros [|p|] _; try exact I.
                 unfold exchange_operand,swap_target. now rewrite Mode.
           ++ apply actual_scope; [exact Env|exact Args|]. intro. apply free_scope. contradiction.
        -- destruct (resolved _ _ _); [|apply fault_scope].
           apply actual_scope; [exact Env|exact Args|]. intro.
           apply bind_scope; [apply constructed_scope|intro; apply done_scope].
Qed.

Lemma marked_uses : forall a m es sc env c r,
  Text.object_class marks sc env a = Some c ->
  (if inspect_code then push_site (EMember a m) es else true) = true ->
  (if tracing then size_check (EMember a m) es else true) = true ->
  linked env -> Forall expression es -> forallb numbers es = true ->
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (run_expr sc env) es) (Text.marked_method kernel_layout kernel_tables marks c m r)).
Proof.
  intros a m es sc env c r Class Site Count Env Args Ns.
  destruct (String.eqb_spec m "reserve") as [->|NotReserve].
  { destruct tracing eqn:Track.
    - destruct a; try discriminate Class. cbn [Text.object_class] in Class.
      assert (Found : declared_class marks sc s = Some c)
        by (destruct (assoc s env) as [[| | | |]|]; first [exact Class|discriminate Class]).
      destruct (local_objects _ _ _ Found) as [-> Names].
      unfold size_check in Count. apply andb_prop in Count as [Count Bare].
      pose proof (reserve_syntax _ _ _ Names Count) as ->.
      assert (C : c = "FrameBuffer").
      { destruct Names as [<-|[<-|[<-|[]]]]; change (Some "FrameBuffer" = Some c) in Found; now injection Found. }
      subst c. apply measure_operand. destruct watch as [o|a'|a'| |base| ]; [exact I| | |exact I|exact I|exact I].
      all: destruct Names as [<-|[<-|[<-|[]]]]; discriminate Bare.
    - apply actual_scope; [exact Env|exact (all_eval es Args Ns)|].
      intro. apply selected_use; [rewrite Track; discriminate|discriminate 2]. }
  destruct inspect_code eqn:On.
  2: { apply actual_scope; [exact Env|exact (all_eval es Args Ns)|].
       intro. apply selected_use; [intros _; exact NotReserve|]. rewrite On. discriminate. }
  destruct (String.eqb_spec m "push_back") as [->|Other].
  2: { apply actual_scope; [exact Env|exact (all_eval es Args Ns)|].
       intro. apply selected_use; [intros _; exact NotReserve|]. intros _ Eq. contradiction. }
  destruct a; try discriminate Class. cbn [Text.object_class] in Class.
  match type of Class with context [assoc ?x _] =>
    assert (Found : declared_class marks sc x = Some c)
      by (destruct (assoc x env) as [[| | | |]|]; first [exact Class|discriminate Class])
  end.
  destruct (local_objects _ _ _ Found) as [-> Names].
  cbn [push_site] in Site.
  assert (Listed : existsb (String.eqb s) ["locals"; "facts"; "assumptions"] = true).
  { apply existsb_exists. exists s. split; [exact Names|apply String.eqb_refl]. }
  rewrite Listed in Site. cbn [andb] in Site.
  destruct es as [|e [|u us]]; try discriminate Site.
  cbn [forallb] in Ns. apply andb_prop in Ns as [N _].
  pose proof (proj2 (Forall_inv Args N)) as Sub.
  apply push_operand_scope; [exact Site| |].
  - destruct e; try exact I.
    + apply Sub. exact Env.
    + apply at_env; assumption.
  - intros v Safe. apply selected_use; [intros _; exact NotReserve|]. intros. exact Safe.
Qed.

Lemma call_scope : forall f es, expression f -> Forall expression es -> expression (ECall f es).
Proof.
  intros f es F Args Test. cbn [numbers] in Test. apply andb_prop in Test as [Test Count]. apply andb_prop in Test as [Test Site]. apply andb_prop in Test as [N Ns].
  pose proof (all_eval es Args Ns) as All.
  destruct (proof_call_site f) eqn:Direct.
  { unfold proof_call_site, reviewing_arguments in Direct. apply andb_prop in Direct as [Mode Called].
    destruct f; try discriminate Called. apply Pos.eqb_eq in Called. subst. split; [|exact I].
    intros sc env Linked. pose proof (at_env sc env _ Linked All) as Eval.
    destruct watch, review as [r| | |seen public [|]| |]; try discriminate Mode.
    exact (recursive_call_scope seen public sc env es N Eval). }
  destruct (F N) as [_ Obj]. split; [|exact I].
  intros sc env Env. destruct f; cbn [Text.eval]; try apply fault_scope.
  - apply named_scope; [exact Site|exact All| |exact Env].
    apply Forall_forall. intros x H. pose proof (proj1 (forallb_forall _ _) Ns x H) as Check.
    destruct x; try exact I. exact Check.
  - apply bind_scope; [apply Obj; exact Env|]. intro. cbn [Text.eval]. destruct (Text.object_class _ _ _ _) eqn:C.
    + eapply marked_uses; [exact C|exact Site|exact Count|exact Env|exact Args|exact Ns].
    + apply actual_scope; [exact Env|exact All|]. intro. unfold Text.table_method.
      apply table_call_scope. apply library_scope.
  - apply bind_scope; [apply Obj; exact Env|]. intro. apply bind_scope; [apply arrow_scope|]. intro.
    apply actual_scope; [exact Env|exact All|apply library_scope].
  - apply unit_scope; [exact Env|exact All|]. intro. apply ordinary_call. apply variant_number. exact N.
  - cbn [numbers] in N. apply andb_prop in N as [_ Ord].
    apply bind_scope; [apply Obj; exact Env|]. intro. destruct through.
    + apply bind_scope; [apply arrow_scope|]. intro. apply unit_scope; [exact Env|exact All|].
      intro. apply explicit_scope. exact Ord.
    + apply unit_scope; [exact Env|exact All|]. intro. apply explicit_scope. exact Ord.
Qed.

Local Ltac expr_leaf d :=
  lazymatch goal with
  | |- respects (Text.eval _ _ _ _ _ _ _ ?e) =>
    lazymatch goal with H : evaluates e |- _ => apply H; assumption end
  | |- respects (Text.truth _ _) => apply truth_scope
  | |- respects (Text.dereference _ _) => apply dereference_scope
  | |- respects (L.compound _ _ _ _) => apply compound_scope
  | |- respects (L.prefix_unary _ _) => apply prefix_scope
  | |- respects (L.binary _ _ _) => apply binary_scope
  | |- respects (L.assign_from _ _ _) => apply assign_scope; assumption
  | |- respects (L.cast _ _) => apply cast_scope
  | |- respects (Text.take_arm _ _ _) => apply arm_scope; expr_leaf d
  | |- respects (L.operands _ _ _) =>
    apply operands_scope;
    [cbn [map]; constructor; [|constructor; [|constructor]];
       apply operator_slot_scope; cbn [Text.operand_of L.act]; expr_leaf d
    |intro; scope_steps expr_leaf]
  end.

Lemma operator_scope : forall op a b, evaluates a -> evaluates b -> evaluates (EBin op a b).
Proof.
  intros op a b A B sc env Env. destruct op; cbn [Text.eval]; scope_steps expr_leaf.
Qed.

Lemma identifier_scope : forall x ts, evaluates (EId x ts).
Proof.
  intros x ts sc env Env. cbn [Text.eval].
  destruct (String.eqb x "std::is_same_v"); [|apply variable_scope]. leaf_scopes.
Qed.

Lemma numbers_sound : forall e, expression e.
Proof.
  apply (expr_cases expression (fun _ => True) (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  all: try solve [unfold expression at 1; intros; split; [intros sc env Env; cbn [Text.eval]; leaf_scopes|exact I]].
  - intros s _. split; [intros sc env Env K k Ret; apply Ret|exact I].
  - intros x ts _. split; [apply identifier_scope|exact I].
  - intros a f H N. pose proof (proj1 (H N)) as A. split; [|exact A].
    intros sc env Env. cbn [Text.eval]. apply bind_scope; [apply A; exact Env|intro].
    destruct (intern _ _); [apply field_scope|apply fault_scope].
  - intros a f H N. pose proof (proj1 (H N)) as A. split; [|exact A].
    intros sc env Env. cbn [Text.eval]. apply bind_scope; [apply A; exact Env|intro].
    apply bind_scope; [apply table_call_scope; apply arrow_scope|intro].
    destruct (intern _ _); [apply field_scope|apply fault_scope].
  - intros a b H J N. cbn [numbers] in N. apply andb_prop in N as [M N]. split; [|exact I].
    intros sc env Env. cbn [Text.eval]. apply bind_scope; [apply (proj1 (H M)); exact Env|intro].
    apply bind_scope; [apply (proj1 (J N)); exact Env|intro].
    destruct (Text.object_class _ _ _ _); [apply selected_index_scope|apply table_call_scope; apply index_scope].
  - apply call_scope.
  - intros t es H N. split; [|exact (all_eval es H N)]. intros sc env Env. cbn [Text.eval].
    destruct (resolved _ _ _); [|apply fault_scope]. apply actual_scope; [exact Env|exact (all_eval es H N)|].
    intro. apply bind_scope; [apply constructed_scope|intro; apply done_scope].
  - intros es H N. split; [|exact I]. intros sc env Env. cbn [Text.eval].
    apply bind_scope; [apply arguments_scope; apply at_env; [exact Env|exact (all_eval es H N)]|intro; apply done_scope].
  - intros op a H N. pose proof (proj1 (H N)) as A. split; [|exact I].
    intros sc env Env. destruct op; cbn [Text.eval]; scope_steps expr_leaf.
  - intros op a b H J N. cbn [numbers] in N. apply andb_prop in N as [M N].
    exact (conj (operator_scope op a b (proj1 (H M)) (proj1 (J N))) I).
  - intros a b H J N. cbn [numbers] in N.
    destruct tracking_updates eqn:Mode; [discriminate|]. apply andb_prop in N as [M N].
    pose proof (proj1 (H M)) as A. pose proof (proj1 (J N)) as B.
    split; [|exact I]. intros sc env Env. cbn [Text.eval]. scope_steps expr_leaf.
  - intros op a b H J N. cbn [numbers] in N. apply andb_prop in N as [M N].
    pose proof (proj1 (H M)) as A. pose proof (proj1 (J N)) as B.
    split; [|exact I]. intros sc env Env. cbn [Text.eval]. scope_steps expr_leaf.
  - intros c a b C H J N. cbn [numbers] in N. apply andb_prop in N as [M N]. apply andb_prop in M as [K M].
    pose proof (proj1 (C K)) as D. pose proof (proj1 (H M)) as A. pose proof (proj1 (J N)) as B.
    split; [|exact I]. intros sc env Env. cbn [Text.eval]. scope_steps expr_leaf.
  - intros t a H N. pose proof (proj1 (H N)) as A.
    split; [|exact I]. intros sc env Env. cbn [Text.eval]. scope_steps expr_leaf.
  - intros a b c i H N. cbn [numbers] in N. apply andb_prop in N as [M _].
    split; [intros sc env Env; apply fault_scope|exact (proj1 (H M))].
Qed.

Theorem eval_scope : forall e, numbers e = true -> evaluates e.
Proof. intros e Test. exact (proj1 (numbers_sound e Test)). Qed.

Theorem list_scope_checked : forall es, forallb numbers es = true -> Forall evaluates es.
Proof. intro es. apply all_eval. apply Forall_forall. intros. apply numbers_sound. Qed.

Lemma init_scope : forall i, init_ok i = true -> forall sc env t, linked env ->
  respects (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks sc env t i).
Proof.
  intros [|e|es|es] Test sc env t Env; cbn [Text.init_value].
  - destruct (aggregate _ _ _); [apply given_scope|apply fault_scope].
  - apply bind_scope; [apply (eval_scope e Test); exact Env|apply into_scope].
  - apply actual_scope; [exact Env|exact (list_scope_checked es Test)|apply constructed_scope].
  - apply actual_scope; [exact Env|exact (list_scope_checked es Test)|apply constructed_scope].
Qed.

Definition field_ok inits f :=
  (match intern kernel_names (fld_name f) with
    | Some k => explicit_member k | None => true end) &&
  init_ok (match assoc (fld_name f) inits with Some i => i | None => fld_init f end).

Lemma fields_scope : forall sc env this inits fs, constructor_place this ->
  linked env -> forallb (field_ok inits) fs = true ->
  respects (Text.init_members kernel_names kernel_global kernel_layout kernel_tables marks sc env this inits fs).
Proof.
  intros sc env this inits fs Born Env. induction fs as [|f fs IH]; [intro; apply done_scope|].
  cbn [forallb Text.init_members]. intros Test. apply andb_prop in Test as [F Fs].
  unfold field_ok in F. apply andb_prop in F as [Key F].
  destruct (intern _ _); [|apply fault_scope]. destruct (resolved _ _ _); [|apply fault_scope].
  apply bind_scope.
  - destruct (assoc (fld_name f) inits) as [i|]; [|apply init_scope; [exact F|apply linked_empty]].
    destruct (is_reference _); [|apply init_scope; [exact F|exact Env]].
    destruct i as [| |[|e [|u us]]|]; try apply fault_scope.
    cbn [init_ok forallb] in F. apply andb_prop in F as [E _].
    apply bind_scope; [apply (eval_scope _ E); exact Env|intros []; first [apply done_scope|apply fault_scope]].
  - intro. apply bind_scope; [|intro; apply IH; exact Fs].
    intros ? ? Ret. left. split; [apply MemberInit; [exact Born|exact Key]|exact (Ret tt)].
Qed.

Definition default_ok (o : option expr) := match o with Some e => numbers e | _ => true end.
Definition around (f : func) :=
  forallb default_ok (fn_defaults f) &&
  (if String.eqb (fn_name f) (fn_class f ++ "::constructor")%string then
    forallb (field_ok (fn_inits f)) (fields_of_class kernel_names (fn_class f))
   else true).

Theorem checked_around : forallb (fun p => around (snd p)) kernel_functions = true.
Proof. unfold around, default_ok, field_ok. destruct review as [[[]]| | |? ? [|]| |], watch as [[[] []]|addr|addr| |base| ]; vm_compute; reflexivity. Qed.

Definition bodies_checked := forall j f s, kernel_function j = Some f ->
  fn_body f = Some s -> block_scope (scope_of f) s.

Lemma pieces_from_body : forall j f, kernel_function j = Some f ->
  (forall s, fn_body f = Some s -> block_scope (scope_of f) s) -> pieces f.
Proof.
  intros j f Found Bodies. unfold pieces. destruct (fn_body f) as [s|] eqn:Body; [|exact I].
  pose proof (Bodies s eq_refl) as Block.
  unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g); [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) checked_around (j,f) (lookup_in _ _ _ _ Look)) as Test.
  cbn [snd] in Test. unfold around in Test. apply andb_prop in Test as [D F].
  split.
  - intros e H. apply (eval_scope e (proj1 (forallb_forall _ _) D (Some e) H)). apply linked_empty.
  - split; [exact Block|]. intros C env this Born Env. rewrite C in F. apply fields_scope; assumption.
Qed.

Theorem from_bodies : bodies_checked -> functions_checked.
Proof. intros Bodies j f Found. exact (pieces_from_body j f Found (fun s => Bodies j f s Found)). Qed.

End Inspection.

Section PlainCalls.
Context {review : traversal}.
Lemma marked_actuals : forall a m es sc env c r,
  Text.object_class marks sc env a = Some c ->
  (if inspect_code then push_site (EMember a m) es else true) = true ->
  linked env -> Forall expression es -> forallb numbers es = true ->
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (run_expr sc env) es) (Text.marked_method kernel_layout kernel_tables marks c m r)).
Proof.
  intros a m es sc env c r Cl Site. eapply marked_uses; [exact Cl|exact Site|].
  unfold tracing. cbn [records record_sizes unobserved]. rewrite andb_false_r. reflexivity.
Qed.
End PlainCalls.

Theorem after_expressions : bodies_checked -> use_sites -> reserve_origin -> m7 host.
Proof. intro Bodies. exact (after_bindings (from_bodies Bodies)). Qed.
