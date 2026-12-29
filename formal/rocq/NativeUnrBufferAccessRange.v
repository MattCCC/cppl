(* A loop body can bind a local. Keep its lexical continuation
   through each remaining element and through each iterator call. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Section Range.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).

Lemma range_calls : forall p first past star advance, reads p ->
  table_entry marks (Calls "begin") [] = Some first ->
  table_entry marks (Calls "end") [] = Some past ->
  table_entry marks Reads [] = Some star ->
  table_entry marks Advances [] = Some advance ->
  runs (Text.call first [RLoc p]) gives /\ runs (Text.call past [RLoc p]) gives /\
  (forall it, gives it -> runs (Text.call star [it]) gives) /\
  (forall it, gives it -> runs (Text.call advance [it]) gives).
Proof.
  intros * Read First Past Star Step. split; [|split; [|split]].
  - eapply table_entry_result; [exact (table_entry_found _ _ _ _ First)|].
    cbn [Text.table_program Text.forms map]. rewrite First, Pos.eqb_refl.
    exact (observing_result i a n MBegin (RLoc p) [] eq_refl Read).
  - eapply table_entry_result; [exact (table_entry_found _ _ _ _ Past)|].
    cbn [Text.table_program Text.forms map]. rewrite Past, Pos.eqb_refl.
    exact (observing_result i a n MEnd (RLoc p) [] eq_refl Read).
  - intros it Good. eapply table_entry_result; [exact (table_entry_found _ _ _ _ Star)|].
    destruct it as [v|q|q]; try apply fault_result. destruct v; try apply fault_result.
    apply done_result. eapply projected_read; [exact (Good _ (O.nodes_self _))|].
    split; [reflexivity|now exists [PRow i0]].
  - intros it Good. eapply table_entry_result; [exact (table_entry_found _ _ _ _ Step)|].
    destruct it as [v|q|q]; try apply fault_result. destruct v; try apply fault_result.
    apply done_result, O.every_leaf; [reflexivity|exact (Good _ (O.nodes_self _))].
Qed.

Section Body.
Variable P : rv -> Prop.
Variable body : place -> L.prog control.
Local Abbreviation flows := (fun p => bound_result i a n p (accepts P)).

(* If a body needs no lexical continuation then the ordinary range
   theorem applies without any outstanding calls. *)
Lemma range_unbound : forall sc e r, gives r ->
  (forall p, reads p -> runs (body p) (accepts P)) ->
  runs (Text.range_from marks sc e r body) (accepts P).
Proof.
  intros * Value Body. apply range_from_result; [exact I|exact Body|exact Value|].
  intros p first past star advance -> _ F E S A.
  exact (range_calls _ _ _ _ _ Value F E S A).
Qed.

Hypothesis Scope : forall p, regular (body p).
Hypothesis Body : forall p, reads p -> flows (body p).

Lemma each_at : forall (right : place -> Prop),
  (forall p, right p -> flows (body p)) ->
  forall ps, Forall right ps -> flows (L.for_each ps body).
Proof.
  intros right Accept ps All. induction All as [|p ps Place All IH]; [apply control_done; exact I|].
  cbn [L.for_each]. eapply scoped_bind; [apply Accept; exact Place| |].
  - intros []; first [apply done_scope|apply each_place; exact Scope].
  - intros [] Good; first [exact IH|apply control_done; exact Good].
Qed.

Lemma each_bound : forall ps, Forall reads ps -> flows (L.for_each ps body).
Proof. exact (each_at reads Body). Qed.

Lemma range_values : forall r, gives r -> flows (Text.range_over r body).
Proof.
  assert (Over : forall r, gives r ->
      flows (L.sequel (L.elements r) (fun ps => L.for_each ps body))).
  { intros r Good. eapply open_bind; [now apply elements_result|exact each_bound]. }
  assert (Temp : forall v, results v ->
      flows (L.with_cell v (fun p =>
        L.sequel (L.elements (RLoc p)) (fun ps => L.for_each ps body)))).
  { intros v V. apply ordinary_cell; [exact V| |].
    - intro p. apply bind_scope; [apply elements_scope|intro; apply each_place; exact Scope].
    - intros b Place. exact (Over (RLoc (at_cell b)) (writable_read i a _ Place)). }
  intros [v|p|p] Good; [|exact (Over (RLoc p) Good)|exact (Over (RMove p) Good)].
  destruct v; try solve [apply Temp; exact Good].
  - apply Over. exact Good.
  - apply Temp. intros z [<-|Inside]; [exact I|exact (Good _ (or_intror Inside))].
Qed.

Lemma turns_bound : forall star advance,
  @call_number stack_only unobserved star = true ->
  @call_number stack_only unobserved advance = true ->
  (forall it, gives it -> runs (Text.call star [it]) gives) ->
  (forall it, gives it -> runs (Text.call advance [it]) gives) ->
  forall rows it last, gives it -> flows (Text.turns_over star advance rows it last body).
Proof.
  intros star advance S A Star Step rows. induction rows as [|rows IH]; intros it last Good;
    cbn [Text.turns_over]; destruct (Text.same_spot it last);
    try solve [apply control_done; exact I|apply unbound_result, fault_result].
  eapply open_bind; [apply Star; exact Good|]. intros x X.
  eapply scoped_bind with (P := accepts P).
  - destruct x; first [apply unbound_result, fault_result|apply Body; exact X].
  - intros []; try apply done_scope.
    all: apply bind_scope; [apply ordinary_call; exact A|intro; apply turns_scope; assumption].
  - intros [] C; try solve [apply control_done; exact C].
    all: eapply open_bind; [apply Step; exact Good|intros; now apply IH].
Qed.

Theorem range_from_bound : forall sc e r, gives r -> flows (Text.range_from marks sc e r body).
Proof.
  intros sc e r Good. unfold Text.range_from.
  destruct (table_here _ _ _); [|exact (range_values r Good)].
  destruct (table_entry marks (Calls "begin") []) as [first|] eqn:F; [|exact (range_values r Good)].
  destruct (table_entry marks (Calls "end") []) as [past|] eqn:E; [|exact (range_values r Good)].
  destruct (table_entry marks Reads []) as [star|] eqn:S; [|exact (range_values r Good)].
  destruct (table_entry marks Advances []) as [advance|] eqn:A; [|exact (range_values r Good)].
  destruct r as [v|p|p]; try solve [apply range_values; exact Good].
  eapply open_bind; [apply load_result; exact Good|]. intros v _.
  destruct v; try solve [apply range_values; exact Good].
  destruct (range_calls _ _ _ _ _ Good F E S A) as (First & Past & Star & Step).
  eapply open_bind; [exact First|]. intros it It.
  eapply open_bind; [exact Past|]. intros last _.
  exact (turns_bound _ _ (table_number _ _ _ eq_refl S (fun _ => eq_refl)) (table_number _ _ _ eq_refl A (fun _ => eq_refl)) Star Step _ it last It).
Qed.

(* The reverse adaptor chooses the argument before evaluation. No
   elements are materialized or copied by the reversal itself. *)
Definition range_source e :=
  on_reversed e (fun arg => arg) e.
Lemma range_order : forall sc env e,
  runs (evaluate sc env (range_source e)) gives ->
  flows (on_reversed e (fun arg => L.sequel (evaluate sc env arg) (fun r =>
    L.sequel (L.elements r) (fun ps => L.for_each (rev ps) body)))
    (L.sequel (evaluate sc env e) (fun r => Text.range_from marks sc e r body))).
Proof.
  assert (Forward : forall sc env e, runs (evaluate sc env e) gives ->
      flows (L.sequel (evaluate sc env e) (fun r => Text.range_from marks sc e r body))).
  { intros * Eval. eapply open_bind; [exact Eval|now apply range_from_bound]. }
  intros sc env e. destruct e; try apply Forward.
  destruct e; try apply Forward. destruct l as [|arg [|b es]]; try apply Forward.
  unfold range_source. cbn [on_reversed]. destruct (String.eqb _ _); [|apply Forward].
  intro Eval. eapply open_bind; [exact Eval|]. intros r Good.
  eapply open_bind; [now apply elements_result|]. intros ps All. now apply each_bound, Forall_rev.
Qed.
End Body.

Lemma range_operand : forall sc e, NativeUnrBufferWholeUses.expression sc e = true ->
  NativeUnrBufferWholeUses.expression sc (range_source e) = true /\
  incl (expressions (range_source e)) (expressions e).
Proof.
  intros sc e Good. destruct e; try solve [split; [exact Good|apply incl_refl]].
  destruct e; try solve [split; [exact Good|apply incl_refl]].
  destruct l as [|arg [|b es]]; try solve [split; [exact Good|apply incl_refl]].
  unfold range_source. cbn [on_reversed]. destruct (String.eqb _ _); [|split; [exact Good|apply incl_refl]].
  split.
  - cbn [NativeUnrBufferWholeUses.expression forallb] in Good.
    apply andb_prop in Good as [_ Arg]. exact (proj1 (andb_prop _ _ Arg)).
  - intros x Here. cbn [expressions]. right. now apply in_or_app; left.
Qed.

(* Structured bindings introduce references to the members, even
   when a by-value binding first creates a private copy. *)
Inductive read_names : list string -> links -> links -> Prop :=
| ReadNil : forall env, read_names [] env env
| ReadCons : forall x xs env p ls, reads p ->
    read_names xs ((x,LRef RAny p)::env) ls -> read_names (x::xs) env ls.

Local Abbreviation checked := (bound_result i a n).

Lemma bind_read_names : forall B xs ps env (k : links -> L.prog B) Q, Forall reads ps ->
  (forall ls, read_names xs env ls -> checked (k ls) Q) ->
  checked (Text.bind_names xs ps env k) Q.
Proof.
  intros B xs. induction xs as [|x xs IH]; intros [|p ps] env k Q Places Body;
    cbn [Text.bind_names]; try apply unbound_result, fault_result.
  - apply Body. constructor.
  - apply IH; [exact (Forall_inv_tail Places)|]. intros ls Names.
    apply Body. exact (ReadCons _ _ _ _ _ (Forall_inv Places) Names).
Qed.

Theorem names_result : forall B sc t xs r env (k : links -> L.prog B) Q,
  gives r -> (forall ls, binds_names xs env ls -> regular (k ls)) ->
  (forall ls, read_names xs env ls -> checked (k ls) Q) ->
  checked (Text.declare_names kernel_layout sc t xs r env k) Q.
Proof.
  intros * Value Scoped Body.
  pose (parts := fun p => L.sequel (L.members_of p) (fun ps => Text.bind_names xs ps env k)).
  assert (Safe : forall p, reads p -> checked (parts p) Q).
  { intros * Read. unfold parts. eapply open_bind; [now apply members_result|].
    intros ps Members. now apply bind_read_names. }
  assert (Scope : forall p, regular (parts p)).
  { intros p. unfold parts. apply bind_scope.
    - unfold L.members_of. apply bind_scope; [apply load_scope|].
      intros []; first [apply done_scope|apply fault_scope].
    - intro ps. now apply decomposed_names. }
  unfold Text.declare_names. destruct (is_reference t).
  - apply reference_result; [exact Value|exact Scope|intros p Ref; exact (Safe p (proj1 Ref))].
  - eapply open_bind; [now apply obtain_result|]. intros v V.
    apply ordinary_cell; [exact V|exact Scope|].
    intros b Right. exact (Safe _ (writable_read i a _ Right)).
Qed.

Theorem bind_statement : forall sc kind current env t xs e k Q,
  runs (evaluate sc env e) gives -> (forall ls, binds_names xs env ls -> regular (k ls)) ->
  (forall ls, read_names xs env ls -> checked (k ls) Q) ->
  checked (execute sc kind current env (SBind t xs e) k) Q.
Proof.
  intros * Value Scoped Body. cbn [Text.exec_stmt].
  eapply open_bind; [exact Value|]. intros r Good. now apply names_result.
Qed.

Definition range_binding t xs p env ls :=
  match xs with
  | [x] => exists l, ls = (x,l)::env /\ binding_right i a t (RLoc p) l
  | _ => read_names xs env ls
  end.

Theorem range_statement : forall sc kind current env t xs e s k P,
  NativeUnrBufferWholeUses.plain t = true ->
  runs (evaluate sc env (range_source e)) gives ->
  (forall ls, binds_names xs env ls -> regular (inner sc kind current ls s)) ->
  (forall p ls, reads p -> range_binding t xs p env ls ->
    checked (inner sc kind current ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  checked (execute sc kind current env (SForRange t xs e s) k) (accepts P).
Proof.
  intros * Plain Eval Scope Body TailScope Tail.
  cbn [Text.exec_stmt]. apply then_flow; [|exact TailScope|exact Tail].
  apply range_order; [| |exact Eval].
  - intro p. destruct xs as [|x [|y ys]]; [apply binding_names|apply declared_links|apply binding_names];
      exact Scope.
  - intros p Read. destruct xs as [|x [|y ys]].
    + apply names_result; [exact Read|exact Scope|intros ls Names; exact (Body p ls Read Names)].
    + apply ordinary_parameter; [exact Plain|exact Read| |].
      * intros l Obj. apply Scope. econstructor; [exact Obj|constructor].
      * intros l Right. apply (Body p _ Read). now exists l.
    + apply names_result; [exact Read|exact Scope|intros ls Names; exact (Body p ls Read Names)].
Qed.
End Range.
