(* A direct field of an object denotes a fixed place. A reference field
   can require a load, so its value is not independent of other writes.
   The same restriction applies to implicit member access through this. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint direct_field e :=
  match e with
  | EMember a f => negb (member_of f (reference_fields kernel_tables)) &&
                    direct_field a && simple_argument e
  | EId x _ => negb (member_of x (reference_fields kernel_tables)) && simple_argument e
  | _ => simple_argument e
  end.

Lemma direct_simple : forall e, direct_field e = true -> simple_argument e = true.
Proof.
  destruct e; try exact (fun H => H);
    intros H; apply Bool.andb_true_iff in H; exact (proj2 H).
Qed.

Definition stable_access (m : exec rv) :=
  (exists r, forall d s, m d s = Some (Returned s r)) \/ (forall d s, m d s = Some Undefined).

Lemma direct_access : forall f r, stable_access (field_access false f r).
Proof.
  intros f [v|p|p]; unfold stable_access, field_access; try (left; eexists; intros; reflexivity).
  destruct v; try (right; intros; reflexivity).
  match goal with |- context [field_get f ?fs] => destruct (field_get f fs) as [[]|] end;
    first [left; eexists; intros; reflexivity|right; intros; reflexivity].
Qed.

Section Fields.
Variable platform : NativeCxxPlatform.platform.
Variable call : positive -> list rv -> exec rv.
Variables (sc : scope) (env : environment).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout platform kernel_tables call sc env).
Local Abbreviation role := (argument_role kernel_names kernel_global kernel_layout platform kernel_tables call sc env).
Local Abbreviation roles := (call_roles kernel_names kernel_global kernel_layout platform kernel_tables call sc env).

Lemma direct_value : forall e, direct_field e = true -> stable_access (evaluate e).
Proof.
  fix IH 1. intros e H. destruct e; try discriminate H; try (left; eexists; intros; reflexivity).
  - cbn [eval]. destruct (literal_value z l); [left; eexists; intros; reflexivity|right; intros; reflexivity].
  - cbn [eval]. destruct (this_place env); [left; eexists; intros; reflexivity|right; intros; reflexivity].
  - apply Bool.andb_true_iff in H as [Plain Name].
    apply Bool.negb_true_iff in Plain. apply Bool.negb_true_iff in Name.
    rewrite eval_name, Name. unfold variable_named.
    destruct (assoc s env) as [[| | | |]|]; try (left; eexists; intros; reflexivity); try (right; intros; reflexivity).
    destruct (existsb _ _).
    + rewrite Plain. destruct (this_place env), (intern kernel_names s);
        first [apply direct_access|right; intros; reflexivity].
    + destruct (enumerator kernel_names sc s); [left; eexists; intros; reflexivity|].
      destruct (scoped_lookup kernel_global sc s); [left; eexists; intros; reflexivity|right; intros; reflexivity].
  - apply Bool.andb_true_iff in H as [Path _]. apply Bool.andb_true_iff in Path as [Plain Head].
    apply Bool.negb_true_iff in Plain. rewrite eval_member, Plain. unfold stable_access, chain.
    destruct (IH e Head) as [[r Good]|Bad].
    + destruct (intern kernel_names s) as [f|].
      * destruct (direct_access f r) as [[v Step]|Fail].
        -- left. exists v. intros d st. rewrite Good. apply Step.
        -- right. intros d st. rewrite Good. apply Fail.
      * right. intros d st. rewrite Good. reflexivity.
    + right. intros d st. now rewrite Bad.
Qed.

Lemma direct_operand : forall e, direct_field e = true -> constant_operand (role e).
Proof.
  intros e H. destruct (simple_role _ (direct_simple _ H)) as [Kind Names].
  split; [cbn [argument_role operand_of spent]; now rewrite Names|].
  split; [exact Kind|exact (direct_value _ H)].
Qed.

Definition field_site (p : site) :=
  Nat.leb (length (filter (fun e => negb (direct_field e)) (snd p))) 1 && forallb no_move (snd p).

Lemma field_list : forall es, length (filter (fun e => negb (direct_field e)) es) <= 1 ->
  forallb no_move es = true -> sparse (roles es).
Proof.
  assert (All : forall es, length (filter (fun e => negb (direct_field e)) es) = 0 ->
    Forall constant_operand (roles es)).
  { unfold call_roles. induction es as [|e es IH]; [constructor|].
    cbn [filter roles_in]. destruct (direct_field e) eqn:B; cbn [negb length]; [|discriminate].
    intros H. destruct (drops_self env e); [now apply IH|].
    constructor; [now apply direct_operand|now apply IH]. }
  unfold call_roles in *. induction es as [|e es IH]; [intros; exact I|].
  cbn [filter roles_in]. intros Len Free. apply Bool.andb_true_iff in Free as [Here Tail].
  destruct (direct_field e) eqn:B; cbn [negb length] in Len.
  - destruct (drops_self env e); [now apply IH|]. left. split; [now apply direct_operand|now apply IH].
  - specialize (All es ltac:(lia)). destruct (drops_self env e); [now apply constant_sparse|].
    right. split; [|exact All]. unfold no_move in Here. cbn [argument_role operand_of spent].
    destruct (moved_names e); [reflexivity|discriminate].
Qed.
End Fields.

Definition field_calls f := filter field_site (other_sites f).
Definition complex_calls f := filter (fun p => negb (field_site p)) (other_sites f).

Lemma split_field_calls : forall f, Permutation (other_sites f) (field_calls f ++ complex_calls f).
Proof.
  intros f. unfold field_calls, complex_calls. generalize (other_sites f).
  intros sites. induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (field_site p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Definition isolated_calls f := single_calls f ++ field_calls f.

Lemma isolated_operands : forall f i es, In (i, es) (isolated_calls f) ->
  forall platform call env, sparse (entry_roles platform call f env es).
Proof.
  intros f i es H platform call env. apply in_app_iff in H as [Single|Field].
  - unfold single_calls in Single. destruct (fields_of_class _ _) eqn:NoFields; [|contradiction].
    apply filter_In in Single as [_ Test]. unfold single_site in Test.
    apply Bool.andb_true_iff in Test as [C Free]. apply Bool.andb_true_iff in C as [_ L].
    apply Nat.leb_le in L. exact (sparse_list platform call (scope_of f) env es NoFields L Free).
  - apply filter_In in Field as [_ Test]. unfold field_site in Test.
    apply Bool.andb_true_iff in Test as [L Free]. apply Nat.leb_le in L.
    exact (field_list platform call (scope_of f) env es L Free).
Qed.

Theorem isolated_call_order : forall f i es, In (i, es) (isolated_calls f) ->
  forall platform call env,
  let us := entry_roles platform call f env es in
  let m := eval kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env
             (ECall (EFunction i) es) in
  sparse_outcomes us (call i) m /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall d s t v,
      run (call i) d (NativeCxxOrderBridge.begun us s) = Some (Returned t v) <-> m d s = Some (Returned t v).
Proof.
  intros f i es H platform call env us m.
  pose proof (isolated_operands _ _ _ H platform call env) as S.
  unfold m. rewrite eval_function. split.
  - apply sparse_failures. exact S.
  - intros order Perm. split; [now apply every_order|].
    intros run Plan. exact (sparse_returns _ _ _ _ Plan S platform (call i)).
Qed.

Example field_inventory :
  (length (flat_map (fun fn => field_calls (snd fn)) kernel_functions),
   length (flat_map (fun fn => isolated_calls (snd fn)) kernel_functions),
   length (flat_map (fun fn => complex_calls (snd fn)) kernel_functions)) = (30, 333, 294).
Proof. vm_compute. reflexivity. Qed.

Example field_reference_excluded :
  direct_field (EId "context_" []) = false /\
  direct_field (EMember (EId "obj" []) "context_") = false.
Proof. vm_compute. split; reflexivity. Qed.
