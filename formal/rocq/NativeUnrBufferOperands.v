(* Scope checks commute with the order of evaluation. Each operand has
   the same continuation contract for every stack, even when an action
   checks the store before handing on its result. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition actions (us : list L.operand) := Forall (fun u => respects (L.act u)) us.

Lemma in_turn_at : forall A us (k : list rv -> L.prog A) K ret,
  actions us -> (forall rs, scoped K closed (k rs ret)) ->
  scoped K closed (L.in_turn us k ret).
Proof.
  intros A us k K ret H. revert k. induction H as [|u us U _ IH]; intros k Next.
  - apply Next.
  - cbn [L.in_turn]. apply U. intro. apply IH. intro. apply Next.
Qed.

Lemma sequence_scope : forall A us (k : list rv -> L.prog A),
  actions us -> (forall rs, respects (k rs)) -> respects (L.in_turn us k).
Proof.
  intros A us k H Next K ret Ret. apply in_turn_at; [exact H|intro; apply Next; exact Ret].
Qed.

Lemma each_scope : forall A us got (k : list (nat * rv) -> L.prog A),
  Forall (fun pair : nat * L.operand => respects (L.act (snd pair))) us ->
  (forall rs, respects (k rs)) -> respects (L.each us got k).
Proof.
  intros A us got k H. revert got. induction H as [|[i u] us U _ IH]; intros got Ret; cbn [L.each].
  - apply Ret.
  - apply bind_scope; [exact U|]. intro. apply IH. exact Ret.
Qed.

Lemma any_scope : forall A n us (k : list rv -> L.prog A),
  actions us -> (forall rs, respects (k rs)) -> respects (L.in_any_order n us k).
Proof.
  intros A n us k All Ret. unfold L.in_any_order. apply each_scope.
  - apply Forall_forall. intros [i u] H.
    apply (Permutation_in _ (ordered_perm _ _ _ _ (indexed_length _ _ _))) in H.
    apply indexed_in in H as [_ H]. exact (proj1 (Forall_forall _ _) All u (nth_error_In _ _ H)).
  - intro. destruct (gathered _ _ _); [apply Ret|apply fault_scope].
Qed.

Theorem operands_scope : forall A braced us (k : list rv -> L.prog A),
  actions us -> (forall rs, respects (k rs)) -> respects (L.operands braced us k).
Proof.
  intros A b us k Acts Ret. unfold L.operands.
  destruct (_ && _); [|exact (sequence_scope _ _ _ Acts Ret)].
  destruct (existsb _ _).
  - destruct (Nat.leb _ _); [|exact (sequence_scope _ _ _ Acts Ret)].
    intros K next R n. exact (any_scope _ n _ _ Acts Ret K next R).
  - apply bind_scope; [intros K next R; exact R|]. intro. apply any_scope; assumption.
Qed.

Lemma watched_scope : forall u, respects (L.act u) -> respects (L.act (L.unsequenced u)).
Proof.
  intros u U. unfold L.unsequenced. destruct (L.kind u); try exact U.
  intros K k Ret M. apply U. exact Ret.
Qed.

Lemma operator_slot_scope : forall calls u, respects (L.act u) -> respects (L.act (L.operator_operand calls u)).
Proof.
  intros [|] u U; [|apply watched_scope, U]. cbn [L.operator_operand L.act].
  apply bind_scope; [exact U|]. intro r. apply bind_scope; [apply read_scope | intro; apply done_scope].
Qed.

Lemma roles_scope : forall skip still one es,
  Forall (fun e => respects (one e)) es -> actions (Text.roles_in skip still one es).
Proof.
  intros skip still one es H. induction H as [|e es E H IH]; [constructor|].
  cbn [Text.roles_in]. destruct (skip e); [exact IH|]. constructor; assumption.
Qed.

Definition valid_units code := match code with Some n => valid_code n | None => True end.

Lemma passing_scope : forall code modes j r, valid_units code ->
  respects (fun h => NativeUnrArgumentPositions.passing kernel_layout marks code modes j r h).
Proof.
  intros code [ms|] j r Valid; [|exact (done_scope _ r)].
  unfold NativeUnrArgumentPositions.passing.
  destruct (nth_error ms j) as [[|t]|]; try exact (done_scope _ r).
  destruct t; try (apply bind_scope; [apply into_scope|intro; apply done_scope]).
  cbn [Text.on_hand]. destruct (temporary_view r); [apply done_scope|].
  destruct code as [code|]; [destruct (spanning marks code j) as [id|] eqn:Span|];
    try (apply bind_scope; [apply into_scope|intro; apply done_scope]).
  destruct r; try (apply bind_scope; [apply into_scope|intro; apply done_scope]).
  apply ordinary_call. exact (conversion_number _ _ _ Valid Span).
Qed.

Lemma units_scope : forall A code modes us (k : list rv -> L.prog A),
  valid_units code -> actions us -> (forall rs, respects (k rs)) ->
  respects (Text.parameter_units kernel_layout marks code modes us k).
Proof.
  intros * Valid Acts Enter K ret Next.
  apply (NativeUnrArgumentPositions.unit_positions (fun _ _ => True) (scoped K closed)
      _ _ _ _ _ _ _ _ I (fun _ H => H) (fun _ H => H)).
  - intros j u At h Then. apply nth_error_In in At.
    apply (proj1 (Forall_forall _ _) Acts u At K). intro r.
    apply (passing_scope _ _ _ _ Valid K). intro v. exact (Then v I).
  - intros rs _ _. exact (Enter rs K ret Next).
Qed.

Lemma arguments_scope : forall one es, Forall (fun e => respects (one e)) es ->
  respects (Text.argument_list one es).
Proof.
  intros one es H. induction H as [|e es E H IH]; [apply done_scope|].
  cbn [Text.argument_list]. apply bind_scope; [exact E|]. intro.
  apply bind_scope; [apply obtain_scope|]. intro. apply bind_scope; [exact IH|intro; apply done_scope].
Qed.

End Inspection.

(* Reduce only the outer constructor. Unfolding the captured layout or
   the type lookup tables in these proofs is both unnecessary and costly. *)
Ltac scope_steps extra :=
  lazymatch goal with
  | |- respects (L.sequel _ _) => apply bind_scope; [scope_steps extra|intro; scope_steps extra]
  | |- respects (L.done _) => apply done_scope
  | |- respects (L.fault _) => apply fault_scope
  | |- respects (L.given _ _) => apply given_scope
  | |- respects (L.throw _) => intros ? ? ?; exact I
  | |- respects (L.read _) => apply read_scope
  | |- respects (L.obtain _) => apply obtain_scope
  | |- respects (L.copy _) => apply copy_scope
  | |- respects (L.into _ _ _) => apply into_scope
  | |- respects (L.initialize _ _ _) => apply initialize_scope
  | |- respects (L.subscript _ _) => apply subscript_scope
  | |- respects (L.located _ _) => apply located_scope; intro; scope_steps extra
  | |- respects (L.with_cell _ _) => apply cell_scope; intro; scope_steps extra
  | |- respects (L.append _ _) => apply append_scope; intro; scope_steps extra
  | |- respects (L.iterator _ _) => apply iterator_scope
  | |- respects (L.pointee _) => apply pointee_scope
  | |- respects (L.acquire _) => intros ? ? H; exact (H tt)
  | |- respects (L.store true _ _) => apply write_container; [assumption|exact I|source_container]
  | |- respects (L.load _) => apply load_scope
  | |- respects (L.peek _) => apply peek_scope
  | |- respects (L.part _ _) => intros ? ? H g; apply H
  | |- respects (L.anchor _) => intros ? ? H; exact H
  | |- respects L.issue => intros ? ? H; exact H
  | |- respects Remember => intros ? ? H; exact H
  | |- respects (match ?x with _ => _ end) => destruct x; scope_steps extra
  | _ => extra tt
  end.

Ltac leaf_scopes := scope_steps ltac:(fun _ => assumption).

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma truthy_scope : forall v, respects (L.truthy v).
Proof. intro v. unfold L.truthy. leaf_scopes. Qed.

Lemma truth_scope : forall r, respects (Text.truth (casts kernel_tables) r).
Proof.
  intro. unfold Text.truth. apply bind_scope; [apply read_scope|]. intro v.
  destruct v; try apply truthy_scope. destruct (for_class _ _) eqn:Look; [|apply fault_scope].
  apply bind_scope; [apply ordinary_call; eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity|].
  intro. apply bind_scope; [apply read_scope|apply truthy_scope].
Qed.

Lemma dereference_scope : forall r, respects (Text.dereference (stars kernel_tables) r).
Proof.
  intro r. unfold Text.dereference. apply bind_scope; [apply read_scope|]. intro v.
  destruct v; try solve [apply bind_scope; [apply pointee_scope|intro; apply done_scope]].
  destruct (for_class _ _) eqn:Look; [|apply fault_scope].
  apply ordinary_call. eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity.
Qed.

Lemma equality_scope : forall a b, respects (L.equality a b).
Proof. intros. unfold L.equality, L.same_pointer. leaf_scopes. Qed.

Lemma integer_scope : forall o, respects (L.integer o).
Proof. intros [[ty v]|]; [apply (done_scope _ (VInt ty v))|apply (fault_scope _ Integer)]. Qed.

(* Use the same result cases for ordinary execution, arithmetic
   assignments and the inspection of a prospective pointer update. *)
Definition arithmetic_value v := match v with VInt _ _ | VStr _ | VOrder _ => True | _ => False end.
Lemma binary_at : forall (P : command -> Prop) x y,
  (forall op, P (Stuck op)) -> (forall req c, P c -> P (Acquire req c)) ->
  (forall k, (forall b, P (k b)) -> P (L.equality x y k)) ->
  forall op k, (forall v, arithmetic_value v -> P (k v)) -> P (L.binary op x y k).
Proof.
  intros P x y Fault AcquireAt Equal op k Next. destruct op; cbn [L.binary].
  all: repeat lazymatch goal with
    | |- ?Pred (L.fault _ _) => apply Fault
    | |- ?Pred (L.done _ _) => apply Next; exact I
    | |- ?Pred (L.integer ?o _) => destruct o as [[ty val]|]; [apply Next; exact I|apply Fault]
    | |- ?Pred (L.order_int _ _ _ _ _) => unfold L.order_int
    | |- ?Pred (L.sequel (L.acquire _) _ _) => apply AcquireAt; apply Next; exact I
    | |- ?Pred (L.sequel (L.equality _ _) _ _) =>
        unfold L.sequel; apply Equal; intro; apply Next; exact I
    | |- ?Pred (match ?v with _ => _ end _) => destruct v
    | |- ?Pred (match ?v with _ => _ end) => destruct v
    | |- ?Pred (Stuck _) => apply Fault
    end.
Qed.

Lemma binary_cases : forall (P : command -> Prop),
  (forall op, P (Stuck op)) -> (forall req c, P c -> P (Acquire req c)) ->
  (forall x y k, (forall b, P (k b)) -> P (L.equality x y k)) ->
  forall op x y k, (forall v, arithmetic_value v -> P (k v)) -> P (L.binary op x y k).
Proof.
  intros P Fault AcquireAt Equal op x y. apply binary_at; [exact Fault|exact AcquireAt|apply Equal].
Qed.

Lemma binary_scoped : forall K op x y k,
  (forall v, arithmetic_value v -> scoped K closed (k v)) -> scoped K closed (L.binary op x y k).
Proof.
  intro K. apply (binary_cases (scoped K closed)).
  - intro. exact I.
  - intros. assumption.
  - intros x y. apply equality_scope.
Qed.

Lemma binary_scope : forall op x y, respects (L.binary op x y).
Proof. intros op x y K k Ret. apply binary_scoped. intros. apply Ret. Qed.

Definition needs_site v :=
  match v with VPtr None | VInt _ _ | VStr _ | VOrder _ => False | _ => True end.

Lemma converted_structure : forall layout n t v w, coerce layout n t v = Some w ->
  structure w -> needs_site v.
Proof.
  intros layout n. induction n as [|n IH];intros t v w Conv Form;[discriminate|].
  destruct v;try exact I.
  all: try match goal with p : option place |- _ => destruct p;[exact I|] end.
  all: destruct t;cbn [coerce] in Conv;try discriminate Conv;
    repeat lazymatch type of Conv with
    | (if ?b then _ else _) = _ => destruct b;try discriminate
    | option_map _ ?o = _ => destruct o eqn:Sub;try discriminate
    end.
  all: injection Conv as <-;cbn [structure] in Form;try contradiction; exact (IH _ _ _ Sub Form).
Qed.

Lemma adapted_structure : forall la old v w,
  adapt la old v = Some w -> structure w -> needs_site v.
Proof.
  intros * Ok Large. destruct v;try exact I.
  all: try match goal with p : option place |- _ => destruct p;[exact I|] end.
  all: destruct old;cbn [adapt] in Ok;try discriminate Ok;
       first [injection Ok as <-;contradiction|exact (converted_structure _ _ _ _ _ Ok Large)].
Qed.

Definition allowed_value p v := needs_site v -> assignment_site p.

Lemma converted_allowed : forall p old v w la,
  allowed_value p v -> adapt la old v = Some w ->
  permitted_update p old w /\ structural_site (negb (is_scalar w)) p w.
Proof.
  intros * Allow Cast. split.
  - intros q r -> ->. destruct v; try discriminate Cast. injection Cast as ->.
    exact (proj1 (Allow I)).
  - intros _ Large. exact (Allow (adapted_structure _ _ _ _ Cast Large)).
Qed.
Lemma inspected_conversion : forall la p old v K k, allowed_value p v -> scoped K closed (k tt) ->
  at_peek p (scoped K (peeked p old) (L.given Construct (adapt la old v)
    (fun w => L.store (negb (is_scalar w)) p w k))).
Proof.
  intros * Allow Rest. apply receiver_peek. intro Seen. destruct (adapt la old v) as [w|] eqn:Ok; [|exact I].
  left. split; [|exact Rest].
  apply Replacing with old; [now split|apply checked_store; [intro; exact Seen|exact (Converted _ _ _ _ Ok)]|].
  exact (converted_allowed _ _ _ _ _ Allow Ok).
Qed.

Lemma converted_scope : forall la p v, allowed_value p v -> respects (L.store_converted la p v).
Proof. intros la p v Allow K k Ret old. apply inspected_conversion; [exact Allow|apply Ret]. Qed.

Lemma compound_scope : forall la op p r, respects (L.compound la op p r).
Proof.
  intros. unfold L.compound. apply bind_scope; [apply read_scope|]. intro y.
  apply bind_scope; [apply load_scope|]. intros x K k Ret. unfold L.sequel.
  apply binary_scoped. intros v Kind.
  apply converted_scope; [intro Large;destruct v;contradiction|intro; apply Ret].
Qed.

Lemma prefix_scope : forall op v, respects (L.prefix_unary op v).
Proof.
  intros. unfold L.prefix_unary.
  scope_steps ltac:(fun _ => first [apply integer_scope|apply truthy_scope]).
Qed.

Definition allowed_source p r := match r with
  | RVal v => allowed_value p v
  | _ => assignment_site p end.

Lemma assign_at : forall la p r, allowed_source p r -> respects (L.assign_from la p r).
Proof.
  intros la p r Allow. unfold L.assign_from. destruct (owner_temporary r) eqn:Temp.
  - destruct r as [v| |]; try discriminate. destruct v; try discriminate Temp.
    cbn [L.sequel L.obtain L.done]. intros K k Ret old.
    destruct (has_type (RUniq RAny) old) eqn:Own.
    + apply receiver_peek. intro Seen. left. split; [|apply Ret].
      apply Replacing with old; [now split|apply checked_store; [intro; exact Seen|exact (Owner _ _ Own)]|].
      split;[intros q r _ E;discriminate E|intros _ Bad;contradiction].
    + apply inspected_conversion; [exact Allow|apply Ret].
  - assert (Use : forall v, allowed_value p v ->
        respects (L.sequel (L.store_converted la p v) (fun _ => L.done (RLoc p)))).
    { intros v OK. apply bind_scope; [apply converted_scope; exact OK|intro; apply done_scope]. }
    destruct r as [v|q|q].
    + exact (Use v Allow).
    + apply bind_scope; [apply obtain_scope|]. intro v. apply Use. intro. exact Allow.
    + apply bind_scope; [apply obtain_scope|]. intro v. apply Use. intro. exact Allow.
Qed.

Lemma assign_scope : forall la p r, tracking_updates = false -> respects (L.assign_from la p r).
Proof.
  intros la p r Plain. apply assign_at. destruct r; cbn [allowed_source]; unfold allowed_value;
    intros; split; intros; destruct review; first [exact I|discriminate Plain|discriminate].
Qed.

Lemma cast_scope : forall t v, respects (L.cast t v).
Proof. intros. unfold L.cast. leaf_scopes. Qed.

End Inspection.

Lemma adapted_scope {review : traversal} {watch : monitor} : forall la p old v K k,
  @allowed_value review p v -> @scoped review (without_receivers watch) K closed (k tt) ->
  @scoped review (without_receivers watch) K (peeked p old)
    (L.given Construct (adapt la old v) (fun w => L.store (negb (is_scalar w)) p w k)).
Proof.
  intros * Allow Rest.
  pose proof (@inspected_conversion review (without_receivers watch) la p old v K k Allow Rest) as Ok.
  destruct watch; exact Ok.
Qed.
