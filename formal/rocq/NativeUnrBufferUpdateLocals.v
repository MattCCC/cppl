(* A by-value declaration owns the newly issued address. Carry this
   fact through later bindings, without assigning it to references. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelLinearState NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations
  NativeUnrBufferUpdateExpr.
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

Definition separate_names xs ys := forallb (fun y => negb (existsb (String.eqb y) xs)) ys.
Definition value_names (env : links) := forall x,
  match assoc x (Text.declared env) with Some (BType _) | Some (BTypeOf _) => False | _ => True end.

Definition ordinary_type t :=
  match t with RInt _ | RClass _ | REnum _ => true | _ => false end.

Lemma typed_value : forall t w, ordinary_type t = true -> has_type t w = true ->
  forall q, w <> VPtr q.
Proof. intros t w Ty Kind q ->. destruct t; discriminate. Qed.

Lemma converted_object : forall layout n t v w, ordinary_type t = true ->
  coerce layout n t v = Some w -> forall q, w <> VPtr q.
Proof.
  intros layout [|n] t v w Ty Conv q Eq; [discriminate|]. subst w.
  destruct t; try discriminate Ty; destruct v; cbn [coerce] in Conv; try discriminate Conv.
  all: repeat lazymatch type of Conv with
    | (if has_type ?t ?v then _ else _) = _ => destruct (has_type t v) eqn:Right;
        [injection Conv as E; rewrite E in Right; discriminate|try discriminate Conv]
    | (if ?b then _ else _) = _ => destruct b; try discriminate Conv
    | (match ?s with _ => _ end) = _ => destruct s; try discriminate Conv
    | option_map _ ?o = _ => destruct o; discriminate
    end.
Qed.

Definition local_kind t :=
  match t with RClass c => negb (Pos.eqb c C_Builder) | _ => true end.

Lemma distinct_local : forall t w, ordinary_type t = true -> local_kind t = true ->
  has_type t w = true -> outside_builder w.
Proof.
  intros t w Ty Apart Kind fs ->. destruct t;try discriminate Ty;try discriminate Kind.
  cbn [local_kind] in Apart. cbn [has_type] in Kind. apply negb_true_iff in Apart.
  apply Pos.eqb_eq in Kind. subst. discriminate Apart.
Qed.

Lemma separate_object : forall layout n t v w, ordinary_type t = true -> local_kind t = true ->
  coerce layout n t v = Some w -> outside_builder w.
Proof.
  intros layout [|n] t v w Ty Apart Conv fs Eq; [discriminate|]. subst w.
  destruct t; try discriminate Ty; destruct v; cbn [coerce] in Conv; try discriminate Conv.
  all: repeat lazymatch type of Conv with
    | (if has_type ?t ?v then _ else _) = _ => destruct (has_type t v) eqn:Right;
        [apply (distinct_local _ _ Ty Apart Right fs); congruence|try discriminate Conv]
    | (if ?b then _ else _) = _ => destruct b; try discriminate Conv
    | (match ?s with _ => _ end) = _ => destruct s; try discriminate Conv
    | option_map _ ?o = _ => destruct o;cbn [option_map] in Conv; try discriminate Conv
    end.
  all: injection Conv as Same _;subst;discriminate Apart.
Qed.

Section Bindings.
Variables (writable : updates) (test : stmt -> bool) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable test.
Local Instance record : monitor := update_watch base.

Definition locals clean xs env :=
  local_names writable test base xs env /\ (clean = true -> value_names env).

Lemma local_linked : forall clean xs env, locals clean xs env -> linked env.
Proof. intros * [[H _] _]. exact H. Qed.

Lemma empty_local : forall clean xs, locals clean xs [].
Proof.
  intros. split; [split; [apply linked_empty|]|intros _ y; exact I].
  intros x _ p (t & [E|E]); discriminate.
Qed.

Lemma fresh_name : forall x xs, negb (existsb (String.eqb x) xs) = true ->
  forall y, In y xs -> String.eqb y x = false.
Proof.
  intros * Fresh y Here. apply String.eqb_neq. intro Eq. subst.
  apply negb_true_iff in Fresh. rewrite (proj2 (existsb_exists _ _)
    (ex_intro _ x (conj Here (String.eqb_refl x)))) in Fresh. discriminate.
Qed.

Lemma keep_local : forall clean xs env x l, locals clean xs env ->
  negb (existsb (String.eqb x) xs) = true -> object_link l ->
  locals clean xs ((x,l)::env).
Proof.
  intros * [[Links Known] Types] Fresh Obj. split; [split|].
  - apply linked_cons; [exact Links|destruct l; first [exact I|contradiction]].
  - intros y InList p Bind. unfold binding_at in Bind. cbn [assoc] in Bind.
    rewrite (fresh_name _ _ Fresh y InList) in Bind. exact (Known _ InList _ Bind).
  - intros On y. cbn [Text.declared map assoc fst snd].
    destruct (String.eqb y x); [destruct l; first [exact I|contradiction]|exact (Types On y)].
Qed.

Lemma keep_names : forall clean xs env ys ls,
  separate_names xs ys = true -> binds_names ys env ls ->
  locals clean xs env -> locals clean xs ls.
Proof.
  intros * Fresh Names. induction Names as [|x ys env l ls L More IH]; intro Env; [exact Env|].
  apply andb_prop in Fresh as [F G]. apply IH; [exact G|now apply keep_local].
Qed.

Lemma local_add : forall clean xs env x ty a, locals clean xs env ->
  writable a -> (x = "key" -> key_at writable a) -> locals clean (x :: xs) ((x,LObj ty (at_cell a))::env).
Proof.
  intros * [[Links Known] Types] Home Key. split; [split|].
  - apply linked_cons; [exact Links|exact I].
  - intros y Here p (t & Loc). cbn [assoc] in Loc.
    destruct (String.eqb y x) eqn:E.
    + destruct Loc as [At|At]; [injection At as _ <-|discriminate].
       apply String.eqb_eq in E. subst y. split;[split;[intro;exact Home|discriminate]|].
       intro Named. split;[reflexivity|exact (Key Named)].
    + destruct Here as [->|Here]; [rewrite String.eqb_refl in E; discriminate|].
      exact (Known _ Here _ (ex_intro _ t Loc)).
  - intros On y. cbn [Text.declared map assoc fst snd].
    destruct (String.eqb y x); [exact I|exact (Types On y)].
Qed.

Lemma resolved_local : forall clean xs env sc t,
  locals clean xs env -> clean || fixed_type t = true ->
  local_type kernel_names sc (Text.declared env) t = resolved kernel_names sc t.
Proof.
  intros * [_ Names] Ok. apply orb_prop in Ok as [Clean|Fixed]; [|now apply local_fixed].
  destruct t; try reflexivity. match goal with args : list cty |- _ => destruct args; [|reflexivity] end.
  unfold local_type. match goal with x : string |- _ => specialize (Names Clean x) end.
  destruct (assoc _ _) as [[| | | |]|]; first [reflexivity|contradiction].
Qed.

Lemma into_object : forall t r K k, ordinary_type t = true -> local_kind t = true ->
  (forall v, (forall q, v <> VPtr q) -> outside_builder v -> scoped K closed (k v)) ->
  scoped K closed (L.into kernel_layout t r k).
Proof.
  intros * Ty Apart Ret.
  assert (Into : L.into kernel_layout t r =
      L.sequel (L.obtain r) (L.initialize kernel_layout t)).
  { destruct t; try discriminate Ty; destruct r; reflexivity. }
  rewrite Into. unfold L.sequel. apply obtain_scope. intro v.
  assert (Init : L.initialize kernel_layout t v =
      L.given Construct (coerce kernel_layout conversion_depth t v)).
  { destruct t; try discriminate Ty; destruct v; reflexivity. }
  rewrite Init. clear Init. generalize conversion_depth. intro n.
  destruct (coerce kernel_layout n t v) as [w|] eqn:Ok; [|exact I].
  exact (Ret w (converted_object _ _ _ _ _ Ty Ok) (separate_object _ _ _ _ _ Ty Apart Ok)).
Qed.

Lemma own_cell : forall v (k : place -> L.prog control),
  (forall a ret, tracked_birth v (k (at_cell a) ret)) ->
  (forall a, writable a -> (non_index v = true -> key_at writable a) -> respects (k (at_cell a))) ->
  respects (L.with_cell v k).
Proof.
  intros * Intro Body K ret Done a Install.
  apply fresh_scope.
  unfold record in Install. destruct base; destruct Install as [_ [Birth Key]].
  - apply (Body a (Birth (proj1 (Intro a (fun x => Leave (ret x))))) Key). intro;apply Done.
  - apply (Body a (Birth (Intro a (fun x => Leave (ret x)))) Key). intro;apply Done.
Qed.
End Bindings.
