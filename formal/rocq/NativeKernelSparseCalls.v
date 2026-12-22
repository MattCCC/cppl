(* The remaining argument can be an arbitrary computation. The other
   arguments are names or literals. An unresolved name prevents every
   order from returning, even if a different argument can throw. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition bare e :=
  match e with EId _ _ | EBool _ | EChr _ | EInt _ _ | ENull => simple_argument e | _ => false end.
Definition no_move e := match moved_names e with [] => true | _ => false end.

Section Scopes.
Variable platform : NativeCxxPlatform.platform.
Variable call : positive -> list rv -> exec rv.
Variables (sc : scope) (env : environment).
Local Abbreviation role_of_expr :=
  (argument_role kernel_names kernel_global kernel_layout platform kernel_tables call sc env).
Local Abbreviation roles :=
  (call_roles kernel_names kernel_global kernel_layout platform kernel_tables call sc env).

Lemma bare_argument : forall e, bare e = true ->
  fields_of_class kernel_names (sc_class sc) = [] -> constant_operand (role_of_expr e).
Proof.
  intros e H NoFields. destruct e; try discriminate H; unfold constant_operand;
    try solve [split; [reflexivity|]; split; [discriminate|]; left; eexists; intros; reflexivity].
  all: split; [reflexivity|]; split; [discriminate|]; unfold fixed_result, invalid_operand, argument_role; cbn [operand_of act].
  - cbn [eval]. destruct (literal_value z l); [left; eexists; intros; reflexivity|right; intros; reflexivity].
  - cbn [bare simple_argument] in H. apply Bool.negb_true_iff in H.
    rewrite eval_name, H. unfold variable_named. rewrite NoFields.
    destruct (assoc s env) as [[| | | |]|]; try (left; eexists; intros; reflexivity); try (right; intros; reflexivity).
    cbn [existsb]. destruct (enumerator kernel_names sc s); [left; eexists; intros; reflexivity|].
    destruct (scoped_lookup kernel_global sc s); [left; eexists; intros; reflexivity|right; intros; reflexivity].
Qed.

Definition active es := length (filter (fun e => negb (bare e)) es).

Lemma bare_list : forall es, fields_of_class kernel_names (sc_class sc) = [] ->
  active es = 0 -> Forall constant_operand (roles es).
Proof.
  intros es Empty. unfold active, call_roles. induction es as [|e es IH]; [constructor|].
  cbn [filter roles_in]. destruct (bare e) eqn:B; cbn [negb length]; [|discriminate].
  intros H. destruct (drops_self env e); [now apply IH|].
  constructor; [now apply bare_argument|now apply IH].
Qed.

Lemma sparse_list : forall es, fields_of_class kernel_names (sc_class sc) = [] ->
  active es <= 1 -> forallb no_move es = true -> sparse (roles es).
Proof.
  intros es Empty. unfold active, call_roles. induction es as [|e es IH]; [intros; exact I|].
  cbn [filter roles_in]. intros Len Free. apply Bool.andb_true_iff in Free as [Here Tail].
  destruct (bare e) eqn:B; cbn [negb length] in Len.
  - destruct (drops_self env e); [now apply IH|]. left. split; [now apply bare_argument|now apply IH].
  - assert (All : Forall constant_operand (roles es)).
    { apply bare_list; [exact Empty|unfold active; lia]. }
    destruct (drops_self env e); [now apply constant_sparse|]. right. split; [|exact All].
    unfold no_move in Here. cbn [argument_role operand_of spent].
    destruct (moved_names e); [reflexivity|discriminate].
Qed.
End Scopes.

Definition single_site (p : site) :=
  negb (simple_site p) && Nat.leb (active (snd p)) 1 && forallb no_move (snd p).
Definition single_calls (f : func) :=
  match fields_of_class kernel_names (fn_class f) with
  | [] => filter single_site (body_sites f)
  | _ => []
  end.

Theorem single_call_returns : forall f i es, In (i, es) (single_calls f) ->
  forall platform call env order, Permutation order (entry_roles platform call f env es) ->
    (exists run, arranged rv (entry_roles platform call f env es) order run) /\
    forall run, arranged rv (entry_roles platform call f env es) order run -> forall d s t v,
    run (call i) d (NativeCxxOrderBridge.begun (entry_roles platform call f env es) s) = Some (Returned t v) <->
    eval kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env
      (ECall (EFunction i) es) d s = Some (Returned t v).
Proof.
  intros f i es H platform call env order Perm. split; [now apply every_order|].
  unfold single_calls in H. destruct (fields_of_class _ _) eqn:NoFields; [|contradiction].
  apply filter_In in H as [_ Test]. unfold single_site in Test.
  apply Bool.andb_true_iff in Test as [C Free]. apply Bool.andb_true_iff in C as [_ L].
  apply Nat.leb_le in L. intros run Plan d s t v. rewrite eval_function.
  exact (sparse_returns _ _ _ _ Plan (sparse_list platform call (scope_of f) env es NoFields L Free) platform _ d s t v).
Qed.

(* The counts describe syntactic occurrences. They measure neither the
   number of reachable calls nor the probability of taking a path. *)
Definition uncovered_calls (f : func) :=
  let rest := filter (fun p => negb (simple_site p)) (body_sites f) in
  match fields_of_class kernel_names (fn_class f) with
  | [] => filter (fun p => negb (single_site p)) rest
  | _ => rest
  end.

Lemma split_body : forall f, Permutation (body_sites f)
  (filter simple_site (body_sites f) ++ single_calls f ++ uncovered_calls f).
Proof.
  intros f. unfold single_calls, uncovered_calls.
  destruct (fields_of_class _ _) as [|a fields]; generalize (body_sites f); intros sites;
    induction sites as [|p sites IH]; try constructor.
  - cbn [filter]. destruct (simple_site p) eqn:S.
    + assert (single_site p = false) as No by (unfold single_site; rewrite S; reflexivity).
      rewrite No. now apply perm_skip.
    + cbn [negb filter]. destruct (single_site p); cbn [negb filter app].
      * eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
      * eapply Permutation_trans; [apply perm_skip; exact IH|].
        rewrite !app_assoc. apply Permutation_middle.
  - cbn [filter]. destruct (simple_site p); [now apply perm_skip|].
    eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Example order_inventory :
  (length direct_calls, length read_calls,
    length (flat_map (fun fn => single_calls (snd fn)) kernel_functions),
    length (flat_map (fun fn => uncovered_calls (snd fn)) kernel_functions)) =
  (950, 227, 303, 420).
Proof. vm_compute. reflexivity. Qed.
