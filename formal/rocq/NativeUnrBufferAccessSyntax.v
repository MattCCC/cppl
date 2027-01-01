(* Permissions demanded at actual source sites for an ordinary client
   of a marked buffer. This analysis consumes the resolved kernel table. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrMarks NativeUnrBufferDirect
  NativeUnrBufferAccessBuiltins NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessIndirect NativeUnrBufferAccessEntry.
From CppL Require NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module W := NativeUnrBufferWholeUses.

(* These names record what a later use needs from a binding. Only
   OwnCell demands provenance of the allocation as well as separation. *)
Inductive usage := ReadsOnly | WritesHere | OwnCell | FunctionName.
Definition names_at := list (string * usage).
Definition writable_id x :=
  member_of x ["fuel";"other";"definition";"system";"steps";"context";"limits";"into";"out";"quotient";"rest"].
(* These are demands only. Permission is derived from the receiver
   expression, including the implicit this at calls within the class. *)
Definition changes_self j :=
  negb (existsb (Pos.eqb j) [17;18;266;267;268;269;270;332;373]%positive).
Definition write_param j f x :=
  match W.plan j with
  | Some _ => member_of x ["context";"limits"]
  | None => writable_id x || existsb (fun p =>
      String.eqb x (par_name p) &&
      match par_type p with TyRRef _ => true | t => negb (is_reference t) end) (fn_params f)
  end.
Definition has_authority env x :=
  match assoc x env with Some WritesHere | Some OwnCell => true | _ => false end.
Definition self_name env x :=
  match assoc x env with Some OwnCell => true | _ => false end.
Definition name_ok env x :=
  match assoc x env with None => has_authority env "this" | _ => has_authority env x end.
Definition reference_write x t :=
  match t with TyRef (TyName _ _) => member_of x ["lhs";"into";"value";"entry"]
             | _ => false end.
Definition range_write t x :=
  match t with TyRef (TyName _ _) | TyRef TyAuto => member_of x ["premise";"monomial"]
             | _ => false end.
Definition local_type_role sc x t rhs :=
  if W.plain t then
    match rhs with
    | IEq (ELambda _ _ _ _) => FunctionName
    | _ => if is_reference t then
             if reference_write x t then WritesHere else ReadsOnly
           else if self_initializer sc t rhs then OwnCell else WritesHere
    end
  else ReadsOnly.
Definition add_names (xs : list string) env := rev (map (fun x => (x, ReadsOnly)) xs) ++ env.
Definition binding_keys t xs env :=
  match xs with
  | [x] => (x, if is_reference t && negb (range_write t x) then ReadsOnly else WritesHere)::env
  | _ => add_names xs env end.
Fixpoint extend_names sc (s : stmt) (env : names_at) : names_at :=
  match s with
  | SSeq a b => extend_names sc b (extend_names sc a env)
  | SDecl t x i => (x,local_type_role sc x t i)::env
  | SBind _ xs _ => add_names xs env
  | SUsing x _ => (x,ReadsOnly)::env
  | _ => env end.
Definition tested_names c env :=
  match c with CDecl t x _ => (x,if is_reference t then ReadsOnly else WritesHere)::env
             | _ => env end.
(* All three vector entries take operands by value. These particular
   objects are subscripted before moving or swapping the selected elements. *)
Definition role_at k f p :=
  if existsb (Pos.eqb k) [305;313;367]%positive && String.eqb (par_name p) "operands" then OwnCell
  else if write_param k f (par_name p) then WritesHere else ReadsOnly.
(* The reversed loop also borrows elements from a by-value vector.
   Its element type differs from that of the indexed operands. *)
Definition entry_role k f p :=
  if Pos.eqb k 352 && String.eqb (par_name p) "premises"
  then OwnCell else role_at k f p.
Definition role_names (mode : param -> usage) ps (outer : names_at) :=
  rev (map (fun p => (par_name p,mode p)) ps) ++ outer.
Definition fn_names k f :=
  role_names (entry_role k f) (fn_params f)
    (if no_receiver f then [] else [("this", if changes_self k then WritesHere else ReadsOnly)]).
Lemma ordinary_roles : forall k f, k <> 352%positive ->
  fn_names k f = role_names (role_at k f) (fn_params f)
    (if no_receiver f then [] else [("this", if changes_self k then WritesHere else ReadsOnly)]).
Proof.
  intros * Away. apply Pos.eqb_neq in Away. unfold fn_names, entry_role.
  now rewrite Away.
Qed.
Definition block_names ps env :=
  add_names (map par_name ps) env.
Definition direct_target env e :=
  match e with
  | EId x [] | EMember (EId x []) _ => name_ok env x && negb (String.eqb x "std::is_same_v")
  | EUn UDeref EThis => has_authority env "this"
  | EUn UDeref (EId x []) => self_name env x && negb (String.eqb x "std::is_same_v")
  | EIndex (EId x []) _ =>
      (String.eqb x "operands" || String.eqb x "coefficients") && self_name env x
  | EBraced _ _ | ECall (EFunction _) _ => materialized e
  | ECall (EId x _) [_] =>
      String.eqb x "std::move" && match assoc x env with None => true | _ => false end
  | _ => false end.
Definition no_drop env e :=
  match e with
  | EId x _ => negb (String.eqb x "self") &&
      match assoc x env with Some FunctionName => false | _ => true end
  | _ => true end.
Fixpoint suitable k f env ps es :=
  match ps,es with
  | p::ps,e::es =>
    (if write_param k f (par_name p) && is_reference (par_type p) then direct_target env e else true)
      && suitable k f env ps es
  | _,_ => true end.
Definition passing_at sc env k es :=
  if W.transfers sc k es then has_authority env "context" && has_authority env "limits" else
  match kernel_function k with None => false | Some g =>
   forallb (no_drop env) es && suitable k g env (fn_params g) es end.
(* A push to a marked object is handled at its statement with the
   actual heap, before the receiver's request. No nested expression
   may use this special rule. *)
Definition marked_push_statement sc e :=
  match e with
  | ECall (EMember obj m) [_] => W.direct sc obj && String.eqb m "push_back"
  | _ => false end.
Definition site_use sc env e :=
  match e with
  | ECall (EId x _) es =>
    if moves x || String.eqb x "std::swap" then forallb (direct_target env) es
    else if overflow x then match es with [_;_;EUn UAddr a] => direct_target env a | _ => false end
    else if String.eqb x "std::ranges::merge" then
      has_authority env "factors" &&
        match assoc "std::back_inserter" env with None => true | Some _ => false end
    else true
  | ECall (EMember a m) _ =>
      negb (W.direct sc a && String.eqb m "push_back") &&
      (if mutable_method m then W.direct sc a || direct_target env a else true)
  | ECall (EFunction k) es => passing_at sc env k es
  | ECall (EMethod a b c k) es => negb (W.transfers sc k es) &&
    (if changes_self k then
        if b then match a with EThis => has_authority env "this" | _ => false end
        else direct_target env a else true) && passing_at sc env k es
  | _ => match destination e with None => true | Some (EArrow _ _) => true
         | Some x => direct_target env x end end.
(* The table is a subobject of the copied expression. Its location
   needs the history of the field as well as a writable receiver. *)
Definition term_receiver := EMember (EId "result" []) "terms".
Definition term_index e :=
  match e with
  | EIndex (EMember (EId x []) fld) _ => String.eqb x "result" && String.eqb fld "terms"
  | _ => false end.
Definition write_initializer env t x rhs :=
  if reference_write x t then
    match rhs with
    | IEq e => direct_target env e || (term_index e && has_authority env "result")
    | _ => false end
  else true.
Definition range_test t xs env e :=
  match xs with
  | [x] => if range_write t x then match e with
      | EMember (EId base []) fld =>
          String.eqb base "result" && String.eqb fld "monomials" && has_authority env "result"
      | ECall (EId name []) [EId base []] =>
          String.eqb name "std::views::reverse" && String.eqb base "premises" && self_name env "premises"
      | _ => false end else true
  | _ => true end.

(* Inspect the declaration and its continuation in the same scope as
   exec_stmt. Nested blocks, branch locals and loop variables do not
   change the environment of the following statement. *)
Fixpoint examine sc env (e : expr) {struct e} : bool :=
  let all := fix all (es : list expr) :=
    match es with [] => true | u::us => examine sc env u && all us end in
  site_use sc env e &&
  match e with
  | ECall (EMethod a _ _ _ | EMember a _ | EArrow a _) es => examine sc env a && all es
  | ECall _ es | EBraced _ es | EList es => all es
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a => examine sc env a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => examine sc env a && examine sc env b
  | ECond c a b => examine sc env c && examine sc env a && examine sc env b
  | ELambda _ ps _ s => walk sc (block_names ps env) s
  | _ => true end
with walk sc env (s : stmt) {struct s} : bool :=
  let all := fix all (es : list expr) :=
    match es with [] => true | u::us => examine sc env u && all us end in
  match s with
  | SSeq a b => walk sc env a && walk sc (extend_names sc a env) b
  | SBlock a => walk sc env a
  | SDecl t x i => write_initializer env t x i &&
      match i with IEq e => examine sc env e | IParen es | IBrace es => all es | _ => true end
  | SExpr e => marked_push_statement sc e || examine sc env e
  | SBind _ _ e | SReturn (Some e) | SThrow (Some e) => examine sc env e
  | SReturnList es => all es
  | SIf _ first c a b =>
      let ls := extend_names sc first env in
      let ks := tested_names c ls in
      walk sc env first && match c with CExpr e | CDecl _ _ e => examine sc ls e end &&
      walk sc ks a && walk sc ks b
  | SWhile c a => match c with CExpr e | CDecl _ _ e => examine sc env e end &&
      walk sc (tested_names c env) a
  | SFor first c e a => let ls := extend_names sc first env in
      walk sc env first && examine sc ls c && examine sc ls e && walk sc ls a
  | SForRange t xs e a => range_test t xs env e &&
      examine sc env e && walk sc (binding_keys t xs env) a
  | SSwitch e gs => examine sc env e &&
      (fix groups gs := match gs with [] => true | (_,s)::gs => walk sc env s && groups gs end) gs
  | STry a hs => walk sc env a &&
      (fix handlers hs := match hs with [] => true | (_,s)::hs => walk sc env s && handlers hs end) hs
  | _ => true end.

Definition body_demands jf :=
  let f := snd jf in at_heap_level f ||
    match fn_body f with Some s => walk (scope_of f) (fn_names (fst jf) f) s | _ => true end.
Lemma checked_demands : forallb body_demands kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem function_demands : forall j f s, kernel_function j = Some f -> fn_body f = Some s ->
  walk (scope_of f) (fn_names j f) s = true.
Proof.
  intros * Found Source. destruct (W.function_uses _ _ Found) as [Member _].
  pose proof (proj1 (forallb_forall _ _) checked_demands _ Member) as Check.
  unfold body_demands in Check. cbn [snd fst] in Check. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  now rewrite Client,Source in Check.
Qed.
