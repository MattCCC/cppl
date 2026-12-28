(* The marked receivers have just one source scope. A push there
   either constructs a temporary or selects a non-reference field.
   In particular the latter is a proper subobject even when the path
   of its parent is empty. *)
From Stdlib Require Import String List Bool ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeCxxOperands NativeKernelProgram NativeKernelEncoding NativeUnrMachine
  NativeUnrMarks NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms
  NativeUnrBufferTableScope NativeUnrBufferOperands NativeUnrBufferDispatch.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks check_scope).

Lemma local_objects : forall sc x c, declared_class marks sc x = Some c ->
  sc = check_scope /\ In x ["locals"; "facts"; "assumptions"].
Proof.
  intros sc x c H.
  assert (Names : mk_objects marks =
    [(check_scope,"locals","FrameBuffer"); (check_scope,"locals","FrameBuffer");
     (check_scope,"assumptions","FrameBuffer"); (check_scope,"facts","FrameBuffer");
     (check_scope,"locals","FrameBuffer"); (check_scope,"assumptions","FrameBuffer")])
     by (vm_compute; reflexivity).
  unfold declared_class in H. rewrite Names in H. clear Names. cbn [declared_in] in H.
  destruct (scope_eqb sc check_scope) eqn:S.
  - split.
    + destruct sc as [ns cls file ts]. unfold scope_eqb, check_scope in S.
      cbn [sc_enclosing sc_class sc_file sc_templates] in S.
      apply andb_prop in S as [S T]. apply andb_prop in S as [S F].
      apply andb_prop in S as [S C]. apply String.eqb_eq in C,F.
      destruct ts; [|discriminate T]. destruct ns as [|n [|m ns]]; [discriminate S| |].
      2: { cbn [strings_eqb] in S. rewrite andb_false_r in S. discriminate S. }
      cbn [strings_eqb] in S. apply andb_prop in S as [E _]. apply String.eqb_eq in E.
      subst. reflexivity.
    + repeat rewrite andb_true_r in H.
      destruct (String.eqb_spec x "locals"); [left; auto|].
      destruct (String.eqb_spec x "assumptions"); [right; right; left; auto|].
      destruct (String.eqb_spec x "facts"); [right; left; auto|discriminate H].
  - repeat rewrite andb_false_r in H. discriminate H.
Qed.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma push_field : forall p f (k : rv -> L.prog rv), (forall r, safe_operand r -> respects (k r)) ->
  respects (L.sequel (Text.field_access false f (RLoc p)) k).
Proof.
  intros p f k Next. unfold L.sequel, Text.field_access, L.done. apply Next.
  cbn [safe_operand NativeCxxValue.member path]. intro Eq.
  apply app_eq_nil in Eq as [_ E]. discriminate.
Qed.

Lemma located_arrow : forall K r (k : rv -> command),
  (forall p, scoped K closed (k (RLoc p))) ->
  scoped K closed (Text.arrow (arrows kernel_tables) r k).
Proof.
  intros K r k Next. unfold Text.arrow, L.sequel. apply read_scope.
  intro v. destruct v; cbn [L.sequel L.done].
  all: lazymatch goal with
    | |- context [for_class _ _] => idtac
    | _ => apply (pointee_scope r); exact Next
    end.
  destruct (for_class _ _) eqn:Look; [|exact I].
  apply ordinary_call; [eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity|].
  intro. apply pointee_scope. exact Next.
Qed.

Lemma push_arrow : forall r f (k : rv -> L.prog rv), (forall r, safe_operand r -> respects (k r)) ->
  respects (L.sequel (Text.arrow (arrows kernel_tables) r)
    (fun obj => L.sequel (Text.field_access false f obj) k)).
Proof.
  intros r f k Next K ret Ret. unfold L.sequel. apply located_arrow. intro q.
  exact (push_field q f k Next K ret Ret).
Qed.

Lemma fact_field : forall env ts f (k : rv -> L.prog rv), (forall r, safe_operand r -> respects (k r)) ->
  respects (L.sequel (evaluate env (EId "fact" ts))
    (fun obj => L.sequel (Text.field_access false f obj) k)).
Proof.
  intros env ts f k Next. cbn [Text.eval]. unfold Text.variable_named.
  destruct (assoc "fact" env) as [[| | | |]|].
  all: try solve [apply push_field; exact Next].
  all: intros K ret _; exact I.
Qed.

Definition component env e :=
  match e with
  | EArrow a _ => respects (evaluate env a)
  | EBraced _ es => Forall (fun a => respects (evaluate env a)) es
  | _ => True
  end.

Lemma push_result : forall env e (k : rv -> L.prog rv), push_form e = true ->
  component env e -> (forall r, safe_operand r -> respects (k r)) ->
  respects (L.sequel (evaluate env e) k).
Proof.
  intros env e k Shape Part Next. destruct e; try discriminate Shape.
  - destruct e; try discriminate Shape.
    cbn [push_form] in Shape. apply andb_prop in Shape as [Name Ref].
    apply String.eqb_eq in Name. subst. apply negb_true_iff in Ref.
    intros K ret Ret. cbn [Text.eval]. rewrite Ref.
    destruct (intern _ _) as [field|]; [exact (fact_field env l field k Next K ret Ret)|].
    change (scoped K closed (Text.variable_named kernel_names kernel_global kernel_tables check_scope env "fact"
      (fun _ => Stuck NativeUnrTarget.Access))).
    apply variable_scope. intros. exact I.
  - cbn [push_form] in Shape. apply andb_prop in Shape as [Iter Ref].
    apply negb_true_iff in Iter,Ref. cbn [Text.eval].
    rewrite Iter,Ref. intros K ret Ret. apply Part. intro a.
    destruct (intern _ _) as [field|]; [exact (push_arrow a field k Next K ret Ret)|].
    apply (arrow_scope a). intros. exact I.
  - cbn [Text.eval]. destruct (resolved _ _ _); [|intros K ret Ret; exact I].
    intros K ret Ret.
    unfold L.sequel at 1. unfold L.operands. rewrite andb_false_r.
    cbn [L.in_turn]. apply in_turn_at; [apply roles_scope; exact Part|].
    intro rs. apply constructed_scope. intro v. exact (Next (RVal v) I K ret Ret).
Qed.

Lemma push_operand_scope : forall env e (k : list rv -> L.prog rv),
  push_form e = true -> component env e ->
  (forall r, safe_operand r -> respects (k [r])) ->
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
    (evaluate env) [e]) k).
Proof.
  intros env e k Shape Part Next.
  assert (Kept : Text.drops_self env e = false) by (destruct e; try discriminate Shape; reflexivity).
  cbn [Text.roles_in]. rewrite Kept.
  assert (Single : forall u, L.interfere [u] = false).
  { intros [role spends rests act]. destruct role; reflexivity. }
  unfold L.operands. rewrite Single. cbn [andb L.in_turn L.act Text.operand_of].
  exact (push_result env e (fun r => k [r]) Shape Part Next).
Qed.

Definition count_argument :=
  ECall (EMember (EArrow (EId "arithmetic" []) "facts") "size") [].

Lemma reserve_syntax : forall x ts es, In x ["locals"; "facts"; "assumptions"] ->
  size_site (EMember (EId x ts) "reserve") es = true -> es = [count_argument].
Proof.
  intros x ts es InX Site.
  assert (Listed : existsb (String.eqb x) ["locals"; "facts"; "assumptions"] = true).
  { apply existsb_exists. exists x. split; [exact InX|apply String.eqb_refl]. }
  cbn [size_site] in Site. rewrite Listed in Site.
  repeat lazymatch type of Site with
  | (match ?e with _ => _ end) = true => destruct e; try discriminate Site
  end.
  apply andb_prop in Site as [Site M]. apply andb_prop in Site as [A F].
  apply String.eqb_eq in A, F, M. subst. reflexivity.
Qed.

Lemma measure_load : client_only = false -> forall K r q k, separate r -> (forall v, scoped K closed (k v)) ->
  scoped K closed (Load (NativeCxxValue.member q F_facts)
    (fun v => L.observe MSize v (fun n => Invoke 95 [r;RVal n] k))).
Proof.
  intros Client K r q k Sep Ret v. apply ordinary_operand, ordinary_read.
  change (scoped K (loaded (NativeCxxValue.member q F_facts) v)
    (L.given NativeUnrTarget.Library (size_of v) (fun n => Invoke 95 [r;RVal (VSize n)] k))).
  destruct (size_of v) as [n|] eqn:Size; [|exact I].
  split; [intros B; discriminate B|]. split; [discriminate|].
  apply calling_valid; [unfold included; rewrite Client; reflexivity|intros; reflexivity|intros _; discriminate|].
  split; [|exact Ret]. intros _ _. split.
  - exists q,r,n. exact (conj eq_refl (conj Size eq_refl)).
  - intros recv arg E. injection E as <- _. exact Sep.
Qed.

Lemma measure_operand : client_only = false -> forall env r, separate r ->
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
    (evaluate env) [count_argument])
    (Text.marked_method kernel_layout kernel_tables marks "FrameBuffer" "reserve" r)).
Proof.
  intros Client env r Sep K k Ret.
  change (scoped K closed
    (Text.variable_named kernel_names kernel_global kernel_tables check_scope env "arithmetic"
      (fun a => Text.arrow (arrows kernel_tables) a
        (fun obj => Text.field_access false F_facts obj (fun b =>
          L.read b (fun v => L.observe MSize v (fun n => Invoke 95 [r;RVal n] k))))))).
  apply variable_scope. intro a. apply located_arrow. intro q.
  exact (measure_load Client K r q k Sep Ret).
Qed.

End Inspection.

Section Ordinary.
Context {review : traversal} {watch : observation}.
Lemma reserve_load : client_only = false -> forall K r q k, (forall v, scoped K closed (k v)) ->
  scoped K closed (Load (NativeCxxValue.member q F_facts)
    (fun v => L.observe MSize v (fun n => Invoke 95 [r;RVal n] k))).
Proof. intros. apply measure_load; [assumption|exact I|assumption]. Qed.

Lemma reserve_operand : client_only = false -> forall env r,
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
    (evaluate env) [count_argument])
    (Text.marked_method kernel_layout kernel_tables marks "FrameBuffer" "reserve" r)).
Proof. intros. apply measure_operand; [assumption|exact I]. Qed.
End Ordinary.
