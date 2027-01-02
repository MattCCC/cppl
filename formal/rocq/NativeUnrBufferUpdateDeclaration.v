(* A by-value declaration is distinct from a rule selector if it
   constructs a non-pointer, or if its continuation cannot start with
   the selector load. Both alternatives concern the actual Begin. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeKernelLinearState NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations
  NativeUnrBufferUpdateExpr NativeUnrBufferUpdateLocals.
From CppL Require NativeCxxUnitRules.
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

Definition data_init i :=
  match i with IEq (ELambda _ _ _ _) => false | _ => true end.
Definition typed_init sc clean t i :=
  (clean || fixed_type t) &&
  match resolved kernel_names sc t, i with
  | Some u, IEq _ => ordinary_type u && local_kind u
  | Some (ROpt t), INone => assignable_optional t
  | Some RStr, INone => true
  | _,_ => false end.
Fixpoint other_entry s :=
  match s with SSeq a _ | SBlock a => other_entry a | SWhile _ _ => true | _ => false end.
Definition string_object t i := match t,i with
  | TyName n [], INone => String.eqb n "std::string" | _,_ => false end.
Definition pointer_loop sc t i s :=
  other_entry s && match resolved kernel_names sc t, i with
  | Some RPtr, IEq _ => true | _,_ => false end.
Definition is_term_key u i :=
  match u,i with
  | Some (RClass c),IBrace [_;_] => Pos.eqb c C_TypedTerm
  | _,_ => false end.
Abbreviation term_key sc t := (is_term_key (resolved kernel_names sc t)) (only parsing).
Definition tracks sc clean t i s :=
  negb (is_reference t) && (typed_init sc clean t i || string_object t i || (clean && pointer_loop sc t i s)).

Section Declarations.
Variables (writable : updates) (check : stmt -> bool) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable check.
Local Instance record : monitor := update_watch base.

Local Abbreviation known := (locals writable check base).
Definition decl_ok xs t x i :=
  negb (existsb (String.eqb x) xs) && data_init i && init_ok i &&
  match Text.constructed_class marks t i with None => true | Some _ => false end.

Lemma typed_initial : forall clean xs env sc t i u K k,
  known clean xs env -> typed_init sc clean t i = true -> init_ok i = true ->
  local_type kernel_names sc (Text.declared env) t = Some u ->
  (forall v, (forall q, v <> VPtr q) -> assignment_birth v -> scoped K closed (k v)) ->
  scoped K closed (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
    marks sc env u i k).
Proof.
  intros * Env Typed Checked Look Ret. apply andb_prop in Typed as [Fixed Ty].
  rewrite (resolved_local _ _ _ _ _ _ _ _ Env Fixed) in Look. rewrite Look in Ty.
  destruct i as [|e|es|es]; try solve [destruct u; discriminate Ty].
  - destruct u; try discriminate Ty; apply Ret; intros; first [exact I|discriminate|exact Ty].
  - cbn [Text.init_value]. unfold L.sequel.
    apply (@eval_scope focus record e Checked sc env ltac:(discriminate 1) (local_linked _ _ _ _ _ _ Env)).
    intro r. assert (TypeOf : ordinary_type u && local_kind u = true) by (destruct u;exact Ty).
    apply andb_prop in TypeOf as [Ordinary Apart].
    exact (@into_object writable check base u r K k Ordinary Apart Ret).
Qed.

Lemma key_converted : forall layout n v w,
  coerce layout n (RClass C_TypedTerm) v = Some w -> non_index w = true.
Proof.
  intros layout [|n] v w Conv;[discriminate|].
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Conv 0) as Fixed.
  destruct w;try reflexivity;discriminate Fixed.
Qed.

Lemma key_found : forall t u i, is_term_key t i = true -> t = Some u ->
  exists e f, i = IBrace [e;f] /\ u = RClass C_TypedTerm.
Proof.
  intros * Typed ->. destruct u;try discriminate Typed.
  destruct i as [|e|es|es];try discriminate Typed.
  destruct es as [|e [|f [|g es]]];try discriminate Typed.
  apply Pos.eqb_eq in Typed. exists e,f. split;[reflexivity|now f_equal].
Qed.

Lemma key_initial : forall xs env sc t i u K k,
  known true xs env -> term_key sc t i = true -> init_ok i = true ->
  local_type kernel_names sc (Text.declared env) t = Some u ->
  (forall v, (forall q, v <> VPtr q) -> assignment_birth v -> non_index v = true -> scoped K closed (k v)) ->
  scoped K closed (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
    marks sc env u i k).
Proof.
  intros * Env Typed Checked Look Ret.
  pose proof (resolved_local _ _ _ _ _ _ sc t Env eq_refl) as TypeAt.
  destruct (key_found _ _ _ Typed (eq_trans (eq_sym TypeAt) Look)) as (e & f & -> & ->).
  change (numbers e && (numbers f && true) = true) in Checked.
  apply andb_prop in Checked as [Left Both].
  apply andb_prop in Both as [Right _].
  pose proof (local_linked _ _ _ _ _ _ Env) as Links.
  cbn [Text.init_value]. unfold L.operands. rewrite andb_false_r.
  cbn [Text.roles_in L.in_turn Text.operand_of L.act]. unfold L.sequel.
  apply (@eval_scope focus record e Left sc env ltac:(discriminate 1) Links). intro r.
  apply (@eval_scope focus record f Right sc env ltac:(discriminate 1) Links). intro s.
  unfold Text.constructed. destruct (aggregate _ _ _);[|exact I].
  cbn [Text.construct L.done]. unfold L.sequel.
  apply obtain_scope. intro a. apply obtain_scope. intro b.
  change (scoped K closed (L.given Construct
    (coerce kernel_layout conversion_depth (RClass C_TypedTerm) (VInit [a;b])) k)).
  generalize conversion_depth. intros [|n];[exact I|].
  destruct (coerce _ _ _ _) as [w|] eqn:Converted;[|exact I].
  apply Ret.
  - exact (converted_object _ _ (RClass C_TypedTerm) _ _ eq_refl Converted).
  - exact (separate_object _ _ (RClass C_TypedTerm) _ _ eq_refl eq_refl Converted).
  - exact (key_converted _ _ _ _ Converted).
Qed.

Lemma declared_at : forall x env,
  assoc x (Text.declared env) = option_map Text.typed (assoc x env).
Proof.
  intros x env. induction env as [|[y l] ys IH]; [reflexivity|].
  cbn [Text.declared map assoc fst snd]. destruct (String.eqb x y); [reflexivity|exact IH].
Qed.

Lemma string_type : forall env sc u, linked env ->
  local_type kernel_names sc (Text.declared env) (TyName "std::string" []) = Some u ->
  u = RStr \/ u = RAny.
Proof.
  intros * Links. unfold local_type. rewrite declared_at.
  assert (Ty : resolved kernel_names sc (TyName "std::string" []) = Some RStr \/
               resolved kernel_names sc (TyName "std::string" []) = Some RAny).
  { change (let t := if member_of "std::string" (sc_templates sc) then Some RAny else Some RStr in
      t = Some RStr \/ t = Some RAny).
    destruct (member_of _ _); [now right|now left]. }
  destruct (assoc "std::string" env) as [[| | |t|]|] eqn:Here.
  all: try solve [intro E; destruct Ty as [T|T]; rewrite T in E;
                  injection E as <-; [left|right]; reflexivity].
  - discriminate (proj2 Links _ t Here).
  - intro E. injection E as <-. now right.
Qed.

Lemma fresh_string : forall env sc u K k,
  linked env -> local_type kernel_names sc (Text.declared env) (TyName "std::string" []) = Some u ->
  (forall v, (forall q, v <> VPtr q) -> assignment_birth v -> scoped K closed (k v)) ->
  scoped K closed (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
    marks sc env u INone k).
Proof.
  intros * Env Look Ret. destruct (string_type _ _ _ Env Look) as [->| ->].
  - apply Ret;intros;first [exact I|discriminate].
  - exact I.
Qed.

Lemma pointer_initial : forall xs env sc t i s u K k,
  known true xs env -> pointer_loop sc t i s = true -> init_ok i = true ->
  local_type kernel_names sc (Text.declared env) t = Some u ->
  (forall v, assignment_birth v -> scoped K closed (k v)) ->
  scoped K closed (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
    marks sc env u i k).
Proof.
  intros * Env Loop Checked Look Ret. apply andb_prop in Loop as [_ Ty].
  rewrite (resolved_local _ _ _ _ _ _ _ _ Env eq_refl) in Look. rewrite Look in Ty.
  destruct u;try discriminate Ty. destruct i as [|e|es|es];try discriminate Ty.
  cbn [Text.init_value]. unfold L.sequel.
  apply (@eval_scope focus record e Checked sc env ltac:(discriminate 1) (local_linked _ _ _ _ _ _ Env)).
  intro r. cbn [L.into]. unfold L.sequel. apply obtain_scope. intro v.
  change (scoped K closed (L.given Construct (coerce kernel_layout conversion_depth RPtr v) k)).
  generalize conversion_depth. intros [|n];[exact I|].
  destruct v;try exact I.
  - apply Ret. exact I.
  - match goal with |- context [VInit ?l] => destruct l as [|w [|item tail]];try exact I end.
    destruct w;try exact I. apply Ret. exact I.
Qed.

Lemma different_head : forall sc kind current env s k ret v, other_entry s = true ->
  ordinary_birth v (execute sc kind current env s k ret).
Proof.
  intros sc kind current env s. induction s; intros k ret v Tag; try discriminate Tag.
  - cbn [Text.exec_stmt]. apply IHs1. exact Tag.
  - cbn [Text.exec_stmt]. unfold L.then_. apply IHs. exact Tag.
  - match goal with c : condition |- _ => destruct c end; intros q _; exact I.
Qed.

Lemma begin_object : forall u v (body : place -> L.prog control),
  (forall a ret, tracked_birth v (body (at_cell a) ret)) ->
  (forall a, writable a -> (non_index v = true -> key_at writable a) -> respects (body (at_cell a))) ->
  respects (Text.with_object kernel_tables marks None u v body).
Proof.
  intros * Intro Body. unfold Text.with_object.
  cbn [Text.constructor_of Text.destructor_of].
  destruct (destructor kernel_tables u) as [j|] eqn:D; [|exact (own_cell _ _ _ _ _ Intro Body)].
  apply own_cell.
  - intros a ret. split;[intros q _;exact I|exact (proj2 (Intro a ret))].
  - intros a Home Key. apply destroy_scope; [|exact (Body _ Home Key)].
    assert (Quiet : @exits record = false) by (unfold record;destruct base;reflexivity).
    unfold inspecting_exit. match goal with |- (if ?b then _ else _) =>
      replace b with false by (symmetry;exact Quiet) end. change (respects (L.sequel (Text.call j [RLoc (at_cell a)]) (fun _ => L.done tt))).
    apply bind_scope; [|intro; apply done_scope]. apply ordinary_call. destruct u; try discriminate D.
    eapply ordinary_user; [|exact D]. vm_compute. reflexivity.
Qed.

Definition decl_program sc env t x i (k : links -> L.prog control) :=
  if is_reference t then
    match i with
    | IEq e => L.sequel (evaluate sc env e)
        (fun r => Text.declare kernel_names kernel_layout marks sc t x r env k)
    | _ => L.fault Construct end
  else match local_type kernel_names sc (Text.declared env) t with
    | None => L.fault Construct
    | Some u => L.sequel (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
        marks sc env u i)
        (fun v => Text.with_object kernel_tables marks (Text.constructed_class marks t i) u v
          (fun p => k ((x,LObj (declared_type kernel_names kernel_global kernel_tables sc
            (Text.declared env) u i) p)::env))) end.
Lemma declaration_form : forall sc kind current env t x i k, data_init i = true ->
  execute sc kind current env (SDecl t x i) k = decl_program sc env t x i k.
Proof.
  intros * Test. destruct i as [|e| |]; try destruct e; try discriminate Test; reflexivity.
Qed.

Lemma untracked_decl : forall clean xs sc kind current env t x i k,
  known clean xs env -> decl_ok xs t x i = true ->
  (forall ls, known clean xs ls -> respects (k ls)) ->
  respects (execute sc kind current env (SDecl t x i) k).
Proof.
  intros * Env Good Ret. apply andb_prop in Good as [G Class].
  apply andb_prop in G as [G Init]. apply andb_prop in G as [Fresh Data].
  rewrite declaration_form by exact Data. unfold decl_program.
  destruct (is_reference t).
  - destruct i; try apply fault_scope. apply bind_scope.
    + apply eval_scope; [exact Init|discriminate 1|exact (local_linked _ _ _ _ _ _ Env)].
    + intro. apply declared_links. intros ls Add. apply Ret.
      eapply keep_names; [|exact Add|exact Env]. cbn [separate_names forallb]. now rewrite Fresh.
  - destruct (local_type _ _ _ _) as [u|]; [|apply fault_scope].
    destruct (Text.constructed_class _ _ _) eqn:C; [discriminate|].
    apply bind_scope; [apply init_scope; [exact Init|discriminate 1|exact (local_linked _ _ _ _ _ _ Env)]|].
    intro. apply plain_object. intro. apply Ret. eapply keep_local; [exact Env|exact Fresh|exact I].
Qed.

Lemma local_then : forall clean xs sc kind current env t x i s k,
  known clean xs env -> decl_ok xs t x i = true -> negb (is_reference t) = true ->
  (if String.eqb x "key" then clean && term_key sc t i else tracks sc clean t i s) = true ->
  (forall ls, known clean (x::xs) ls -> respects (execute sc kind current ls s k)) ->
  respects (execute sc kind current env (SSeq (SDecl t x i) s) k).
Proof.
  intros * Env Good Ref Add Rest. apply andb_prop in Good as [G Class].
  apply andb_prop in G as [G Init]. apply andb_prop in G as [Fresh Data].
  apply negb_true_iff in Ref.
  change (respects (execute sc kind current env (SDecl t x i) (fun ls => execute sc kind current ls s k))).
  rewrite declaration_form by exact Data. unfold decl_program. rewrite Ref.
  destruct (local_type _ _ _ _) as [u|] eqn:Look; [|apply fault_scope].
  destruct (Text.constructed_class _ _ _) eqn:C; [discriminate|].
  pose (ty := declared_type kernel_names kernel_global kernel_tables sc (Text.declared env) u i).
  assert (Body : forall a, writable a -> (x = "key" -> key_at writable a) ->
    respects (execute sc kind current ((x,LObj ty (at_cell a))::env) s k)).
  { intros a Home Key. apply Rest. exact (local_add _ _ _ _ _ _ _ _ _ Env Home Key). }
  destruct (String.eqb_spec x "key") as [->|Other].
  { apply andb_prop in Add as [-> Typed]. intros K ret Return. unfold L.sequel.
    apply (key_initial _ _ _ _ _ _ _ _ Env Typed Init Look).
    intros v Value Apart Kind. apply begin_object;[| |exact Return].
    - intros a last. split;[intros q E;exact (False_rect _ (Value q E))|exact Apart].
    - intros a Home Key. exact (Body a Home (fun _ => Key Kind)). }
  apply andb_prop in Add as [_ Test].
  assert (Ordinary : forall v a, writable a -> (non_index v = true -> key_at writable a) ->
    respects (execute sc kind current ((x,LObj ty (at_cell a))::env) s k)).
  { intros * Home _. exact (Body _ Home (fun Eq => False_rect _ (Other Eq))). }
  apply orb_prop in Test as [Typed|Head].
  - intros K ret Return. unfold L.sequel.
    assert (Finish : forall v, (forall q, v <> VPtr q) -> assignment_birth v -> scoped K closed
      (Text.with_object kernel_tables marks None u v
        (fun p => execute sc kind current ((x,LObj ty p)::env) s k) ret)).
    { intros v Value Apart. apply begin_object; [intros a last;split;[intros q E;exact (False_rect _ (Value q E))|exact Apart]|exact (Ordinary v)|exact Return]. }
    apply orb_prop in Typed as [Typed|String].
    + exact (typed_initial _ _ _ _ _ _ _ _ _ Env Typed Init Look Finish).
    + unfold string_object in String.
      repeat lazymatch type of String with
      | (match ?t with _ => _ end) = _ => destruct t; try discriminate String end.
      apply String.eqb_eq in String. subst. exact (fresh_string _ _ _ _ _ (local_linked _ _ _ _ _ _ Env) Look Finish).
  - apply andb_prop in Head as [-> Ptr]. intros K ret Return. unfold L.sequel.
    apply (pointer_initial _ _ _ _ _ _ _ _ _ Env Ptr Init Look).
    intros v Apart. apply begin_object; [|exact (Ordinary v)|exact Return].
    intros a last. split;[apply different_head;exact (proj1 (andb_prop _ _ Ptr))|exact Apart].
Qed.
End Declarations.
