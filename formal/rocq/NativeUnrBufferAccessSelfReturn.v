(* A by-value owner return retains its outer shape, including when
   the source takes a local by its implicit move. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferBindings
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding NativeUnrBufferAccessBuiltins
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessIndirect.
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

Definition owner_kind kind :=
  match kind with ByValue t => owner_type t | ByReference => false end.
Definition declared_kind f := kind_of kernel_names (scope_of f) (fn_return f).
(* Term is returned by value at a call initializing a mutable rvalue
   reference. Keep that category through return conversion and unwind. *)
Definition term_value k :=
  match k with ByValue (RClass c) => Pos.eqb c C_Term | _ => false end.
Definition materialized e :=
  match e with
  | EBraced _ _ => true
  | ECall (EFunction j | EMethod _ _ _ j) _ =>
      match kernel_function j with
      | Some f => match declared_kind f with Some k => term_value k | _ => false end
      | _ => false end
  | _ => false end.
Definition owner_entry j :=
  match kernel_function j with
  | Some f => match declared_kind f with Some k => owner_kind k | _ => false end
  | _ => false end.

Lemma planned_owner : forall j code slots f kind,
  NativeUnrBufferWholeUses.plan j = Some (code,slots) -> kernel_function j = Some f ->
  kind_of kernel_names (scope_of f) (fn_return f) = Some kind -> owner_kind kind = true.
Proof.
  intros * Plan Found Kind.
  assert (Typed : owner_entry j = true).
  { unfold NativeUnrBufferWholeUses.plan in Plan.
    repeat match type of Plan with
    | context [if Pos.eqb j ?k then _ else _] =>
        destruct (Pos.eqb_spec j k) as [->|]; [vm_compute; reflexivity|]
    end. discriminate. }
  unfold owner_entry, declared_kind in Typed. now rewrite Found,Kind in Typed.
Qed.

(* An empty return produces VUnit even in a malformed non-void
   function. Check it in the source and keep separate lambda scopes. *)
Definition with_values s := forallb
  (fun t => match t with SReturn None => false | _ => true end) (simple_statements s).
Definition proper_returns f :=
  (match declared_kind f with
  | Some k => if owner_kind k then
      negb (String.eqb (fn_name f) (fn_class f ++ "::constructor")%string) &&
      match fn_body f with Some s => with_values s | None => negb (defaulted_constructor f) end
    else true
  | None => true end) &&
  forallb (fun e => match e with ELambda _ _ _ s => with_values s | _ => true end)
    (function_expressions f).

Lemma proper_returns_checked : forallb (fun jf => proper_returns (snd jf)) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition returns_of kind s := In (SReturn None) (simple_statements s) -> owner_kind kind = false.
Lemma with_values_returns : forall s kind, with_values s = true -> returns_of kind s.
Proof.
  intros s kind All Here.
  pose proof (proj1 (forallb_forall _ _) All _ Here) as Invalid. discriminate.
Qed.

Theorem function_returns : forall j f kind, kernel_function j = Some f ->
  kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
  (owner_kind kind = true ->
    String.eqb (fn_name f) (fn_class f ++ "::constructor")%string = false) /\
  match fn_body f with
  | Some s => returns_of kind s
  | None => owner_kind kind = true -> defaulted_constructor f = false
  end.
Proof.
  intros * Found Kind.
  pose proof (proj1 (forallb_forall _ _) proper_returns_checked _
    (proj1 (NativeUnrBufferWholeUses.function_uses _ _ Found))) as All.
  apply andb_prop in All as [Ready _].
  unfold declared_kind in Ready. cbn [snd] in Ready. rewrite Kind in Ready.
  destruct (owner_kind kind) eqn:Owner.
  - apply andb_prop in Ready as [Plain Body]. split; [intros _; now apply negb_true_iff|].
    destruct (fn_body f); [now apply with_values_returns|intros _; now apply negb_true_iff].
  - split; [discriminate|]. destruct (fn_body f); [intros _; exact Owner|discriminate].
Qed.

Lemma lambda_returns : forall j f cap ps r s kind, kernel_function j = Some f ->
  In (ELambda cap ps r s) (function_expressions f) -> returns_of kind s.
Proof.
  intros * Found Here.
  pose proof (proj1 (forallb_forall _ _) proper_returns_checked _
    (proj1 (NativeUnrBufferWholeUses.function_uses _ _ Found))) as All.
  apply andb_prop in All as [_ Lambdas].
  apply with_values_returns. exact (proj1 (forallb_forall _ _) Lambdas _ Here).
Qed.

(* A declaration with no body could otherwise use the defaulted
   constructor's unconverted result. That route is disjoint. *)
Lemma absent_owner_body : forall j f kind code args, kernel_function j = Some f ->
  kind_of kernel_names (scope_of f) (fn_return f) = Some kind -> owner_kind kind = true ->
  fn_body f = None ->
  Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args =
    (if fn_noexcept f then L.quiet (L.fault Control) else L.fault Control).
Proof.
  intros * Found Kind Owner Missing.
  pose proof (proj2 (function_returns _ _ _ Found Kind)) as Plain. rewrite Missing in Plain.
  unfold Text.run_function. rewrite Missing, (Plain Owner). reflexivity.
Qed.

Section Returns.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).

Definition kind_result kind :=
  if owner_kind kind then self_result i a else if term_value kind then prvalue i a else gives.
Definition kind_control kind := accepts (kind_result kind).
Definition call_result e :=
  if self_call e then self_result i a else if materialized e then prvalue i a else gives.

Lemma self_permitted : forall r, self_result i a r -> gives r.
Proof. intros [v|p|p] H; first [exact (proj1 H)|contradiction]. Qed.

Lemma kind_permitted : forall kind r, kind_result kind r -> gives r.
Proof.
  intros kind r. unfold kind_result. destruct (owner_kind kind); [apply self_permitted|].
  destruct (term_value kind); [destruct r; [trivial|contradiction|contradiction]|trivial].
Qed.

Lemma call_permitted : forall e r, call_result e r -> gives r.
Proof.
  intros e r. unfold call_result. destruct (self_call e); [apply self_permitted|].
  destruct (materialized e); [destruct r; [trivial|contradiction|contradiction]|trivial].
Qed.

Lemma call_kind : forall j f kind es, kernel_function j = Some f ->
  kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
  call_result (ECall (EFunction j) es) = kind_result kind /\
  forall obj through cl, call_result (ECall (EMethod obj through cl j) es) = kind_result kind.
Proof.
  intros * Found Kind. unfold call_result, kind_result. cbn [self_call materialized]. rewrite Found. unfold declared_kind. rewrite Kind.
  destruct kind; split; intros; reflexivity.
Qed.

Lemma leaving_result : forall sc x p, reads p -> runs (Text.leaving marks sc x p) results.
Proof.
  intros * Right. unfold Text.leaving.
  destruct (given_here _ _ _); [|now apply load_result].
  destruct (table_entry _ _ _) as [j|] eqn:Entry; [|now apply load_result].
  eapply bind_result with (P:=gives); [|exact (read_result i a n)].
  eapply table_entry_result; [exact (table_entry_found _ _ _ _ Entry)|].
  cbn [Text.table_program]. eapply bind_result; [now apply load_result|].
  intros v Value. now apply done_result.
Qed.

Local Abbreviation flows := (fun kind p => checked p (kind_control kind)).

Lemma finish_kind : forall kind r, gives r -> flows kind (Text.finish kernel_layout kind r).
Proof.
  intros * Value. unfold kind_control, kind_result.
  destruct (owner_kind kind) eqn:Owner.
  2: { destruct (term_value kind) eqn:Term; [|now apply finish_flow].
    destruct kind as [t|]; [|discriminate]. cbn [Text.finish].
    eapply open_bind; [apply into_result; exact Value|intros]. now apply control_done. }
  destruct kind as [t|]; [|discriminate]. cbn [Text.finish].
  eapply open_bind; [exact (into_self i a n t r Owner Value)|].
  intros v Good. apply control_done. exact Good.
Qed.

Lemma returning_value : forall t v, results v ->
  flows (ByValue t) (L.sequel (L.initialize kernel_layout t v)
    (fun w => L.done (CReturn (RVal w)))).
Proof.
  intros * Value. unfold kind_control, kind_result. cbn [owner_kind].
  destruct (owner_type t) eqn:Owner.
  - eapply open_bind; [exact (initialize_self i a n t v Owner Value)|].
    intros w Good. apply control_done. exact Good.
  - eapply open_bind; [now apply initialize_result|].
    intros w Good. apply control_done. destruct (term_value _); exact Good.
Qed.

(* For a named automatic object, C++ may bypass expression evaluation
   and use the object's move constructor. Only this branch needs the
   place bound in the environment. *)
Definition implicit_read env e :=
  match e with
  | EId x _ => forall t p, assoc x env = Some (LObj t p) -> reads p
  | _ => True end.

Theorem return_expression : forall sc kind current env e k,
  runs (evaluate sc env e) gives -> implicit_read env e ->
  flows kind (execute sc kind current env (SReturn (Some e)) k).
Proof.
  intros * Get Right.
  assert (Regular : flows kind (L.sequel (evaluate sc env e) (Text.finish kernel_layout kind))).
  { eapply open_bind; [exact Get|now apply finish_kind]. }
  destruct e; try exact Regular. destruct kind as [t|]; [|exact Regular].
  cbn [Text.exec_stmt].
  destruct (assoc _ _) as [[ty p| | | |]|] eqn:Here; try exact Regular.
  eapply open_bind; [apply leaving_result; exact (Right _ _ Here)|exact (returning_value t)].
Qed.

Theorem return_list : forall sc kind current env es k,
  (forall e, In e es -> runs (evaluate sc env e) gives) ->
  flows kind (execute sc kind current env (SReturnList es) k).
Proof.
  intros sc [t|] current env es k Get; [|apply unbound_result, fault_result].
  cbn [Text.exec_stmt]. eapply open_bind; [now apply arguments_result|].
  intros vs Values. now apply returning_value, initial_values.
Qed.

Lemma bare_return : forall sc kind current env k, returns_of kind (SReturn None) ->
  flows kind (execute sc kind current env (SReturn None) k).
Proof.
  intros * Values. unfold kind_control, kind_result. rewrite (Values (or_introl eq_refl)).
  apply control_done. destruct (term_value _); apply O.every_leaf; [reflexivity|exact I|reflexivity|exact I].
Qed.

Lemma returned_kind : forall kind c, kind_control kind c ->
  runs (Text.returned kind c) (kind_result kind).
Proof.
  intros * Value. unfold kind_control, kind_result in *.
  destruct (owner_kind kind) eqn:Owner.
  2: { destruct (term_value kind) eqn:Term; [|exact (returned_result i a n kind c Value)].
    destruct c; cbn [Text.returned]; first [apply done_result; exact Value|apply fault_result|idtac].
    destruct kind as [t|]; [destruct t|]; try discriminate Term; apply fault_result. }
  destruct c; cbn [Text.returned]; first [apply done_result; exact Value|apply fault_result|idtac].
  destruct kind as [t|]; [destruct t|]; try discriminate Owner; apply fault_result.
Qed.

Theorem body_kind : forall sc kind stmt env,
  flows kind (execute sc kind None env stmt (fun _ => L.done CNext)) ->
  checked (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind stmt env) (kind_result kind).
Proof.
  intros * Body. unfold Text.body_in. eapply scoped_bind; [exact Body|apply result_scope|].
  intros c Good. apply unbound_result. now apply returned_kind.
Qed.
End Returns.
