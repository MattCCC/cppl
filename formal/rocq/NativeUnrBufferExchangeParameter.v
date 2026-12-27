(* The exchange is evaluated in a scope with an allocated vector
   parameter. A span subscript can borrow another object's root, so
   the second load inside subscript must also see a container. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxPlatform NativeUnrTarget NativeCxxSemantics NativeCxxOperands NativeKernelProgram NativeUnrMachine
  NativeUnrMarks NativeCxxOrder NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms
  NativeUnrBufferTableScope NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferBindings
  NativeUnrBufferPushText NativeUnrBufferSwapOperands NativeUnrBufferStoreSites NativeUnrBufferExpressions.
From CppL Require NativeUnrBufferSwap NativeUnrBufferExchangeBody NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Sw := NativeUnrBufferSwap.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section ByValue.
Variables (home : nat -> Prop) (base : nat).
Local Instance focus : traversal := TraceExchange home.
Local Instance record : monitor := AfterPlacement base.

Lemma local_subscript : forall a v, home a -> yields_index (L.subscript (RLoc (at_cell a)) v).
Proof.
  intros a v Home K k Ret. unfold L.subscript,L.sequel,L.given.
  destruct (index_value v) as [n|]; [|exact I].
  intros w Read. specialize (Read a eq_refl Home).
  destruct w; try contradiction; try exact I.
  all: repeat match goal with
    | |- context [Nat.ltb ?n ?limit] => destruct (Nat.ltb n limit)
    | |- context [String.get ?n ?s] => destruct (String.get n s)
    end; first [exact I|apply fresh_scope, Ret; exact I|apply index_result; [exact Home|exact Ret]].
Qed.

Lemma local_index : forall a n, home a -> yields_index (Sw.index a n).
Proof.
  intros a n Home K k Ret. unfold Sw.index, Text.index_any,L.sequel. apply read_scope.
  intros v. destruct v; try solve [apply local_subscript; [exact Home|exact Ret]].
  destruct order; [exact I|].
  apply obtain_scope. intro. unfold Text.with_order,L.sequel. apply as_map_scope.
  intro. apply map_result; [exact Home|exact Ret].
Qed.

Theorem local_exchange : forall sc env a, linked env -> home a ->
  assoc "operands" env = Some (LObj Sw.term_vector (at_cell a)) ->
  respects (evaluated sc env Sw.exchange).
Proof.
  intros sc env a Links Home Bound.
  destruct (assoc "std::swap" env) as [[| | | |]|] eqn:Std.
  all: try solve [unfold evaluated,Sw.exchange; cbn [Text.eval]; rewrite Std; apply fault_scope].
  - unfold evaluated,Sw.exchange. cbn [Text.eval]. rewrite Std.
    apply actual_scope; [exact Links| |].
    + constructor; [exact (eval_scope (Sw.item 0) eq_refl)|].
      constructor; [exact (eval_scope (Sw.item 1) eq_refl)|constructor].
    + intros rs K k Ret. apply applying_checked; [exact (Links _ _ Std)|exact Ret].
  - intros K k Ret. destruct (ordinary_operands sc env) as [_ Untabled].
    assert (Ordinary : declared_class marks sc "operands" = None).
    { destruct (declared_class _ _ _) as [c|] eqn:D; [|reflexivity].
      destruct (proj2 (local_objects _ _ _ D)) as [E|[E|[E|[]]]]; discriminate. }
    rewrite (Sw.eval_exchange _ _ _ _ Ordinary Untabled Bound Std). intro choice.
    destruct (Sw.both_orders a choice k) as [Order|Order]; rewrite Order.
    + apply local_index; [exact Home|]. intros x X. apply local_index; [exact Home|].
      intros y Y. exact (swap_scope _ _ X Y _ _ Ret).
    + apply local_index; [exact Home|]. intros y Y. apply local_index; [exact Home|].
      intros x X. exact (swap_scope _ _ X Y _ _ Ret).
Qed.

(* Both the list-initializer path and the iterator-pair constructor
   may allocate or throw. Only a successful result reaches Begin. *)
Lemma copied_container : forall K v k, container_value v ->
  (forall w, container_value w -> scoped K closed (k w)) ->
  scoped K closed (L.copy v k).
Proof.
  intros * Tag Ret. unfold L.copy.
  destruct (copying v); [destruct (owns_storage v); exact (Ret _ Tag)|exact I|exact I].
Qed.

Lemma initialized_vector : forall layout t v K k,
  (forall w, container_value w -> scoped K closed (k w)) ->
  scoped K closed (L.initialize layout (RVec t) v k).
Proof.
  intros layout t v K k Ret.
  assert (Coerce : forall arg,
    scoped K closed (L.given Construct (coerce layout conversion_depth (RVec t) arg) k) /\
    scoped K closed (L.sequel
      (L.given Construct (coerce layout conversion_depth (RVec t) arg)) L.copy k)).
  { intros arg. generalize conversion_depth. intro n. unfold L.sequel,L.given.
    destruct (coerce _ _ _ _) as [w|] eqn:Ok; [|exact (conj I I)].
    pose proof (proj2 (converted_vector _ _ _ _ _ Ok)) as Tag.
    split; [exact (Ret _ Tag)|exact (copied_container K w k Tag Ret)]. }
  unfold L.initialize.
  repeat lazymatch goal with
    | |- scoped _ _ (L.given _ _ _) => apply (proj1 (Coerce _))
    | |- scoped _ _ (L.sequel (L.given _ _) _ _) => apply (proj2 (Coerce _))
    | |- scoped _ _ (L.sequel (L.load _) _ _) =>
        unfold L.sequel; apply load_scope; intros u; destruct u;
        first [exact I|apply copied_container; [exact I|exact Ret]]
    | |- scoped _ _ (match ?x with _ => _ end _) => destruct x
  end.
Qed.

Lemma vector_binding : forall A layout sc code env r (body : links -> L.prog A),
  linked env -> resolved kernel_names sc Sw.operand_type = Some Sw.term_vector ->
  (forall a, home a -> linked (("operands", LObj Sw.term_vector (at_cell a)) :: env) ->
    respects (body (("operands",LObj Sw.term_vector (at_cell a))::env))) ->
  respects (Text.declare_handed kernel_names layout marks sc code Sw.operand_type "operands" r env body).
Proof.
  intros * Links Ty Body.
  assert (Hand : Text.declare_handed kernel_names layout marks sc code Sw.operand_type "operands" r env body =
    L.sequel (L.into layout Sw.term_vector r) (fun v =>
      L.with_cell v (fun p => body (("operands", LObj Sw.term_vector p)::env)))).
  { unfold Text.declare_handed. rewrite Ty. destruct code,r; unfold Text.declare; rewrite Ty; reflexivity. }
  rewrite Hand. intros K k Ret. unfold L.sequel.
  assert (Into : forall r, L.into layout Sw.term_vector r =
    L.sequel (L.obtain r) (L.initialize layout Sw.term_vector)) by (destruct r; reflexivity).
  rewrite Into. unfold L.sequel. apply obtain_scope. intro v.
  apply initialized_vector. intros w Tag a InitAt. apply fresh_scope, Body.
  - exact (proj2 InitAt Tag).
  - apply linked_cons; [exact Links|exact I].
  - intro. apply Ret.
Qed.

Definition performs_swap j :=
  match kernel_function j with
  | Some f => match fn_body f with
    | Some body =>
      (String.eqb (fn_class f) "" || fn_static f) = true /\
      forallb default_ok (fn_defaults f) = true /\
      map (fun p => (par_name p, par_type p)) (skipn 2 (fn_params f)) = [("operands",Sw.operand_type)] /\
      resolved kernel_names (scope_of f) Sw.operand_type = Some Sw.term_vector /\
      NativeUnrBufferExchangeBody.checked body = true
    | None => False end
  | None => False end.

Lemma both_parameters : performs_swap 305 /\ performs_swap 367.
Proof. vm_compute. repeat split. Qed.

Theorem exchange_entry : forall j f code args,
  (j = 305%positive \/ j = 367%positive) -> kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Site Found.
  assert (Data : performs_swap j).
  { destruct Site as [->| ->]; [exact (proj1 both_parameters)|exact (proj2 both_parameters)]. }
  unfold performs_swap in Data. rewrite Found in Data.
  unfold Text.run_function. destruct (fn_body f) as [body|] eqn:Body; [|contradiction].
  destruct Data as (Free & Defaults & Params & TypeOf & Pass).
  destruct (kind_of _ _ _) as [kind|]; [|apply fault_scope]. apply guarded_scope.
  rewrite Free. apply complete_scope.
  - intros e H. apply (eval_scope e (proj1 (forallb_forall _ _) Defaults (Some e) H)), linked_empty.
  - intros rs. destruct (fn_params f) as [|p [|q [|u [|last tail]]]]; try discriminate Params.
    injection Params as Name T.
    destruct rs as [|r rs]; [apply fault_scope|].
    cbn [Text.bind_entry]. apply handed_scope. intros ls First.
    destruct rs as [|r' rs]; [apply fault_scope|].
    apply handed_scope. intros ys Second.
    destruct rs as [|z rs]; [apply fault_scope|]. rewrite Name,T.
    apply vector_binding; [exact (Second (First linked_empty))|exact TypeOf|].
    intros a Home Env. destruct rs; [|apply fault_scope].
    refine (NativeUnrBufferExchangeBody.exchange_body_scope j f body kind _ a
      Site Found Body Pass Env eq_refl _).
    intros next Next Bound _. exact (local_exchange _ _ a Next Home Bound).
Qed.

End ByValue.
