(* A suspended turn and every handler use the same stack contract.
   No bound on loop iterations or on exception propagation is needed. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxPlatform NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput
  NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions.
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

Lemma then_scope : forall p q, respects p -> respects q -> respects (L.then_ p q).
Proof. intros p q P Q. unfold L.then_. leaf_scopes. Qed.

Lemma loop_scope : forall test body last, respects test -> respects body -> respects last ->
  respects (L.repeat test body last).
Proof.
  intros test body last Test Body Last K k Ret. split; [|exact Ret].
  apply Test. intros [|]; [|exact I]. apply Body. intros []; try exact I;
    apply Last; intros; exact I.
Qed.

Lemma handlers_scope : forall A (p : L.prog A) hs, respects p ->
  (forall e q, hs e = Some q -> inspecting_exit (storage_failure e = false) (respects q)) ->
  respects (L.catching p hs).
Proof.
  intros A p hs P H K k Ret. split; [exact I|]. split.
  - intro e. destruct (hs e) as [q|] eqn:Q; [|exact I].
    specialize (H e q Q). unfold inspecting_exit in *. destruct exits;
      [exact (conj (proj1 H) (proj2 H K k Ret))|exact (H K k Ret)].
  - apply P. exact Ret.
Qed.

Lemma group_run : forall gs, Forall (@respects review watch control) gs -> respects (L.run_groups gs).
Proof. intros gs All. induction All; cbn [L.run_groups]; leaf_scopes. Qed.

Lemma switch_scope : forall v gs, Forall (@respects review watch control) (map snd gs) -> respects (L.switch v gs).
Proof.
  intros v gs All. unfold L.switch.
  assert (Selected : forall qs, L.select v gs = Some qs -> Forall (@respects review watch control) qs).
  { induction gs as [|[ls p] gs IH]; [discriminate|].
    cbn [L.select]. destruct (existsb _ _).
    - intros qs Eq. injection Eq as <-. exact All.
    - exact (IH (Forall_inv_tail All)). }
  destruct (L.select v gs) eqn:S; apply group_run; [exact (Selected _ eq_refl)|].
  clear Selected S. induction gs as [|[ls p] gs IH]; [constructor|].
  cbn [L.select_default]. destruct (existsb _ _); [exact All|apply IH; exact (Forall_inv_tail All)].
Qed.

Lemma decomposed_names : forall A xs ps env (k : links -> L.prog A),
  (forall env', binds_names xs env env' -> respects (k env')) -> respects (Text.bind_names xs ps env k).
Proof.
  intros A xs. induction xs; intros [|p ps] env k Ret; cbn [Text.bind_names];
    first [apply Ret; constructor|apply fault_scope|apply IHxs; intros ls L; apply Ret; econstructor; [|exact L]; exact I].
Qed.

Lemma names_scope : forall A xs ps env (k : links -> L.prog A),
  (forall env', (linked env -> linked env') -> respects (k env')) -> respects (Text.bind_names xs ps env k).
Proof. intros. apply decomposed_names. intros ls L. apply H. exact (names_linked _ _ _ L). Qed.

Lemma binding_names : forall A sc t xs r env (k : links -> L.prog A),
  (forall env', binds_names xs env env' -> respects (k env')) -> respects (Text.declare_names kernel_layout sc t xs r env k).
Proof.
  intros A sc t xs r env k Ret. unfold Text.declare_names. destruct (is_reference _).
  - apply reference_scope. intro. apply bind_scope; [unfold L.members_of; leaf_scopes|].
    intro. apply decomposed_names. exact Ret.
  - apply bind_scope; [apply obtain_scope|]. intro. apply cell_scope. intro.
    apply bind_scope; [unfold L.members_of; leaf_scopes|]. intro. apply decomposed_names. exact Ret.
Qed.

Lemma binding_scope : forall A sc t xs r env (k : links -> L.prog A),
  (forall env', (linked env -> linked env') -> respects (k env')) -> respects (Text.declare_names kernel_layout sc t xs r env k).
Proof. intros. apply binding_names. intros ls L. apply H. exact (names_linked _ _ _ L). Qed.

Lemma elements_scope : forall r, respects (L.elements r).
Proof. intros. unfold L.elements. scope_steps ltac:(fun _ => unfold L.span_places; leaf_scopes). Qed.

Lemma each_place : forall ps body, (forall p, respects (body p)) -> respects (L.for_each ps body).
Proof.
  intro ps. induction ps as [|p ps IH]; intros body B; [apply done_scope|].
  cbn [L.for_each]. apply bind_scope; [apply B|]. intros []; first [apply done_scope|apply IH; exact B].
Qed.

Lemma over_scope : forall r body, (forall p, respects (body p)) -> respects (Text.range_over r body).
Proof.
  intros r body B. unfold Text.range_over.
  scope_steps ltac:(fun _ => lazymatch goal with
    | |- respects (L.elements _) => apply elements_scope
    | |- respects (L.for_each _ _) => apply each_place; exact B
    end).
Qed.

Lemma turns_scope : forall star step n it last body, call_number star = true -> call_number step = true ->
  (forall p, respects (body p)) -> respects (Text.turns_over star step n it last body).
Proof.
  intros star step n. induction n as [|n IH]; intros it last body Star Step B;
    cbn [Text.turns_over]; destruct (Text.same_spot _ _); try apply done_scope; try apply fault_scope.
  apply bind_scope; [apply ordinary_call; exact Star|]. intro r.
  apply bind_scope; [destruct r; first [apply fault_scope|apply B]|].
  intros []; try apply done_scope.
  all: apply bind_scope; [apply ordinary_call; exact Step|intro; apply IH; assumption].
Qed.

Lemma range_scope : forall sc e r body, valid_scope sc -> (forall p, respects (body p)) ->
  respects (Text.range_from marks sc e r body).
Proof.
  intros sc e r body Scope B. unfold Text.range_from.
  destruct (table_here _ _ _) eqn:Takes; [|apply over_scope; exact B].
  assert (Out : client_only = false).
  { destruct client_only eqn:Here; [|reflexivity].
    rewrite (proj1 (proj2 (no_dispatch _ (Scope Here)))) in Takes. discriminate. }
  destruct (table_entry marks (Calls "begin") []) eqn:F; [|apply over_scope; exact B].
  destruct (table_entry marks (Calls "end") []) eqn:P; [|apply over_scope; exact B].
  destruct (table_entry marks Reads []) eqn:S; [|apply over_scope; exact B].
  destruct (table_entry marks Advances []) eqn:T; [|apply over_scope; exact B].
  destruct r; try solve [apply over_scope; exact B].
  apply bind_scope; [first [apply load_scope|intros ? ? Ret; exact Ret]|]. intro v. destruct v; try solve [apply over_scope; exact B].
  apply bind_scope; [apply ordinary_call; exact (table_number _ _ _ Out F (fun _ => eq_refl))|]. intro.
  apply bind_scope; [apply ordinary_call; exact (table_number _ _ _ Out P (fun _ => eq_refl))|]. intro.
  apply turns_scope; [exact (table_number _ _ _ Out S (fun _ => eq_refl))|exact (table_number _ _ _ Out T (fun _ => eq_refl))|exact B].
Qed.

End Inspection.
