(* What the evaluator does at each syntax form, as equations between named
   functions: a proof about a form rewrites with its equation and never unfolds
   the mutual recursion. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope string_scope.

Section Equations.

Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Local Abbreviation eval := (eval N global layout refuse T call).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T call).
Local Abbreviation init_value := (init_value N global layout refuse T call).
Local Abbreviation test := (test N global layout refuse T call).
Implicit Types (sc : scope) (env : environment) (kind : result_kind) (current : option exception_kind).

(* Argument lists. *)
Definition argument_list (ev : expr -> exec rv) : list expr -> exec (list value) :=
  fix values (es : list expr) : exec (list value) := match es with
    | [] => ret []
    | e :: es => r <- ev e ; v <- obtain refuse r ; vs <- values es ; ret (v :: vs)%list end.
(* The operands of a list, without the arguments that stay behind. *)
Definition roles_in (skip : expr -> bool) (one : expr -> operand) : list expr -> list operand :=
  fix roles (es : list expr) : list operand := match es with
    | [] => []
    | e :: es => if skip e then roles es else one e :: roles es end%list.
Definition initial_roles (one : expr -> operand) : list expr -> list operand :=
  fix roles (es : list expr) : list operand := match es with [] => [] | e :: es => one e :: roles es end%list.
Local Abbreviation one_of sc env := (fun e => operand_of N global T sc env e (eval sc env e)).
Local Abbreviation evals sc env := (fun es k => operands refuse false (roles_in (drops_self env) (one_of sc env) es) k).
(* A lambda's body on its arguments. *)
Definition closure sc kind (ps : list param) (body : stmt) env (args : list rv) : exec rv :=
  bind_params N layout refuse sc ps args env (fun env => c <- exec_stmt sc kind None env body (fun _ => ret CNext) ; returned kind c).
Definition result_of sc (r : option cty) : option result_kind :=
  match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end.

Section Forms.
Variables (sc : scope) (env : environment).

Lemma eval_name : forall x ts, eval sc env (EId x ts) = if String.eqb x "std::is_same_v" then
    match ts with
    | [TyName a []; b] => match assoc a env, resolved N sc b with
        | Some (BTypeOf p), Some t => v <- peek p ; ret (RVal (VBool (has_type t v))) | _, _ => undefined end
    | _ => undefined end
  else variable_named N global T sc env x.
Proof. reflexivity. Qed.
Lemma eval_member : forall a f, eval sc env (EMember a f) = (r <- eval sc env a ;
  match intern N f with Some s => field_access (member_of f (reference_fields T)) s r | None => undefined end).
Proof. reflexivity. Qed.
Lemma eval_arrow : forall a f, eval sc env (EArrow a f) = (r <- eval sc env a ; q <- arrow call (arrows T) r ;
  match intern N f with Some s => field_access (member_of f (reference_fields T)) s q | None => undefined end).
Proof. reflexivity. Qed.
Lemma eval_index : forall a i, eval sc env (EIndex a i) =
  (r <- eval sc env a ; j <- eval sc env i ; index_any layout refuse call (functors T) r j).
Proof. reflexivity. Qed.
Lemma eval_list : forall es, eval sc env (EList es) = (vs <- argument_list (eval sc env) es ; ret (RVal (VInit vs))).
Proof. reflexivity. Qed.
Lemma eval_braced : forall t es, eval sc env (EBraced t es) = match resolved N sc t with
  | Some u => operands refuse true (roles_in (drops_self env) (one_of sc env) es)
      (fun rs => v <- constructed layout refuse T u true rs ; ret (RVal v))
  | None => undefined end.
Proof. reflexivity. Qed.
Lemma eval_unary : forall o a, eval sc env (EUn o a) = (r <- eval sc env a ; match o with
  | UDeref => dereference call (stars T) r
  | UAddr => match r with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
  | UPreInc => match r with RLoc p => compound refuse layout BAdd p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | UPreDec => match r with RLoc p => compound refuse layout BSub p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | UNot => b <- truth call (casts T) r ; ret (RVal (VBool (negb b)))
  | _ => v <- read r ; w <- prefix_unary o v ; ret (RVal w) end).
Proof. intros []; reflexivity. Qed.
Lemma eval_binary : forall o a b, eval sc env (EBin o a b) = match o with
  | BLogAnd => r <- eval sc env a ; x <- truth call (casts T) r ;
      if x then r <- eval sc env b ; y <- truth call (casts T) r ; ret (RVal (VBool y)) else ret (RVal (VBool false))
  | BLogOr => r <- eval sc env a ; x <- truth call (casts T) r ;
      if x then ret (RVal (VBool true)) else r <- eval sc env b ; y <- truth call (casts T) r ; ret (RVal (VBool y))
  | _ => let us := [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env b (eval sc env b)]%list in
      if match o with BShl | BShr => false | _ => interfere us end
      then operands refuse false (map (operator_operand (calls_only T env a b)) us) (fun rs => match rs with
             | [r; q] => x <- read r ; y <- read q ; v <- binary refuse o x y ; ret (RVal v)
             | _ => undefined end%list)
      else r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary refuse o x y ; ret (RVal v) end.
Proof. intros []; reflexivity. Qed.
Lemma eval_assign : forall a b, eval sc env (EAssign a b) = (r <- eval sc env b ; q <- eval sc env a ;
  match q with RLoc p => assign_from refuse layout p r | _ => undefined end).
Proof. reflexivity. Qed.
Lemma eval_compound : forall o a b, eval sc env (EOpAssign o a b) = (r <- eval sc env b ; q <- eval sc env a ;
  match q with RLoc p => compound refuse layout o p r | _ => undefined end).
Proof. reflexivity. Qed.
Lemma eval_conditional : forall c a b, eval sc env (ECond c a b) = (r <- eval sc env c ; x <- truth call (casts T) r ;
  let ta := arm_type N global T sc env a b in let tb := arm_type N global T sc env b a in
  let ca := static_category N global T sc env a in let cb := static_category N global T sc env b in
  if x then take_arm refuse (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (eval sc env a)
  else take_arm refuse (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (eval sc env b)).
Proof. reflexivity. Qed.
(* [expr.cond]/4: beside an arm of type std::optional<t>, std::nullopt is
   converted to it. The conditional has that type, and the arm std::nullopt
   is the empty std::optional<t>, whichever side it stands on. *)
Section Nullopt.
  Variables (c a : expr) (targs : list cty) (t : rty).
  Hypothesis optional : static_type N global T sc env a = Some (ROpt t).
  Hypothesis other : is_nullopt a = false.
  Let nullopt := EId "std::nullopt" targs.
  Lemma arm_type_nullopt : arm_type N global T sc env nullopt a = Some (ROpt t).
  Proof. unfold arm_type, converted_arm, nullopt. cbn [is_nullopt String.eqb Ascii.eqb Bool.eqb]. rewrite optional. reflexivity. Qed.
  Lemma arm_type_optional : arm_type N global T sc env a nullopt = Some (ROpt t).
  Proof. unfold arm_type, converted_arm. rewrite other. exact optional. Qed.
  Lemma static_type_nullopt : rty_eqb t t = true -> static_type N global T sc env (ECond c a nullopt) = Some (ROpt t)
    /\ static_type N global T sc env (ECond c nullopt a) = Some (ROpt t).
  Proof.
    intros K. pose proof arm_type_nullopt as L. pose proof arm_type_optional as R. unfold arm_type in L, R.
    assert (conditional_type (Some (ROpt t)) (Some (ROpt t)) = Some (ROpt t)) as C by (cbn; rewrite K; reflexivity).
    split; cbn [static_type]; rewrite L, R; exact C.
  Qed.
  (* The other arm keeps its value; as a glvalue it is copied or moved from,
     because std::nullopt makes the conditional a prvalue. *)
  Let copy := arm_copy_of (Some (ROpt t)) (Some (ROpt t)) (static_category N global T sc env a) (static_category N global T sc env nullopt).
  Lemma eval_conditional_nullopt :
    eval sc env (ECond c a nullopt) = (r <- eval sc env c ; x <- truth call (casts T) r ;
      if x then take_arm refuse ArmSame copy (eval sc env a) else ret (RVal (VOpt t None))) /\
    eval sc env (ECond c nullopt a) = (r <- eval sc env c ; x <- truth call (casts T) r ;
      if x then ret (RVal (VOpt t None)) else take_arm refuse ArmSame copy (eval sc env a)).
  Proof.
    pose proof arm_type_nullopt as L. pose proof arm_type_optional as R.
    rewrite !eval_conditional, L, R. cbv zeta. fold copy.
    assert (arm_rule_of a (Some (ROpt t)) (Some (ROpt t)) = ArmSame) as A by (unfold arm_rule_of; rewrite other; reflexivity).
    assert (arm_rule_of nullopt (Some (ROpt t)) (Some (ROpt t)) = ArmValue (VOpt t None)) as O by reflexivity.
    rewrite A, O. split; reflexivity.
  Qed.
  (* It initializes an std::optional<t> as the empty one. *)
  Lemma coerce_nullopt : coerce layout 64 (ROpt t) (VOpt t None) = Some (VOpt t None).
  Proof. reflexivity. Qed.
End Nullopt.

Lemma eval_cast : forall t a, eval sc env (ECast t a) = match resolved N sc t with
  | Some u => r <- eval sc env a ; v <- read r ; w <- cast u v ; ret (RVal w) | None => undefined end.
Proof. reflexivity. Qed.

(* A call of a name that the block does not declare. *)
Definition instances : list expr -> list (place -> exec rv) :=
  fix instances fs := match fs with
    | [] => []
    | ELambda _ ps r body :: fs =>
        match result_of sc r with
        | Some kind => fun q => closure sc kind ps body env [RLoc q] | None => fun _ => undefined end :: instances fs
    | _ :: fs => (fun _ => undefined) :: instances fs end%list.
Definition visit_call (es : list expr) : exec rv := match es with
  | a :: fs => x <- eval sc env a ; visit_instances (instances fs) x
  | [] => undefined end.
Definition merge_call (es : list expr) : exec rv := match es with
  | [a; b; o; ELambda _ ps _ body] => x <- eval sc env a ; y <- eval sc env b ; z <- eval sc env o ;
      merge refuse (fun p q => r <- closure sc (ByValue (RInt KBool)) ps body env [RLoc p; RLoc q] ; truth call (casts T) r) x y z
  | _ => undefined end.
Lemma eval_call : forall f ts es, eval sc env (ECall (EId f ts) es) = match assoc f env with
  | Some (BFun g) => evals sc env es g
  | Some _ => undefined
  | None => if String.eqb f "std::visit" then visit_call es
      else if String.eqb f "std::ranges::merge" then merge_call es
      else if is_library f && negb (String.eqb f "std::string")
      then type_arguments N sc env ts (fun us => evals sc env es (library_function layout refuse f us))
      else match resolved N sc (TyName f ts) with
      | Some t => evals sc env es (fun rs => v <- constructed layout refuse T t false rs ; ret (RVal v))
      | None => undefined end end.
Proof. reflexivity. Qed.
Local Abbreviation units sc env i := (fun es k => argument_units refuse layout (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))
  (roles_in (drops_self env) (one_of sc env) es) k).
Lemma eval_function : forall i es, eval sc env (ECall (EFunction i) es) = units sc env i es (call i).
Proof. reflexivity. Qed.
Lemma eval_member_function : forall a t c i es, eval sc env (ECall (EMethod a t c i) es) = (r <- eval sc env a ;
  if t then q <- arrow call (arrows T) r ; units sc env i es (call_member call c i q) else units sc env i es (call_member call c i r)).
Proof. reflexivity. Qed.
Lemma eval_method : forall a m es, eval sc env (ECall (EMember a m) es) = (r <- eval sc env a ;
  evals sc env es (library_method layout refuse call (functors T) m r)).
Proof. reflexivity. Qed.
Lemma eval_arrow_method : forall a m es, eval sc env (ECall (EArrow a m) es) = (r <- eval sc env a ; q <- arrow call (arrows T) r ;
  evals sc env es (library_method layout refuse call (functors T) m q)).
Proof. reflexivity. Qed.

Variables (kind : result_kind) (current : option exception_kind) (k : environment -> exec control).
Local Abbreviation inner env s := (exec_stmt sc kind current env s (fun _ => ret CNext)).

Definition plain_declaration (t : cty) (x : string) (i : init) : exec control :=
  if is_reference t then match i with IEq e => r <- eval sc env e ; declare N layout refuse sc t x r env k | _ => undefined end
  else match local_type N sc env t with
  | None => undefined
  | Some u => v <- init_value sc env u i ;
      with_object T call u v (fun p => k ((x, BObj (declared_type N global T sc env u i) p) :: env)%list) end.
Definition lambda_declaration (x : string) (ps : list param) (r : option cty) (body : stmt) : exec control :=
  match result_of sc r with
  | None => undefined
  | Some rk => match ps with
      | Param _ y :: qs => if String.eqb y "self"
          then k ((x, BFun (recursive (fun self => closure sc rk qs body (("self", BFun self) :: env)%list))) :: env)%list
          else k ((x, BFun (closure sc rk ps body env)) :: env)%list
      | [] => k ((x, BFun (closure sc rk ps body env)) :: env)%list end end.
Lemma exec_declaration : forall t x i, exec_stmt sc kind current env (SDecl t x i) k =
  match i with IEq (ELambda _ ps r body) => lambda_declaration x ps r body | _ => plain_declaration t x i end.
Proof. reflexivity. Qed.
Lemma exec_return : forall e, exec_stmt sc kind current env (SReturn (Some e)) k = match e, kind with
  | EId x _, ByValue t => match assoc x env with
      | Some (BObj _ p) => v <- load p ; w <- initialize refuse layout t v ; ret (CReturn (RVal w))
      | _ => r <- eval sc env e ; finish layout refuse kind r end
  | _, _ => r <- eval sc env e ; finish layout refuse kind r end.
Proof. reflexivity. Qed.
Lemma exec_return_list : forall es, exec_stmt sc kind current env (SReturnList es) k = match kind with
  | ByValue t => vs <- argument_list (eval sc env) es ; v <- initialize refuse layout t (VInit vs) ; ret (CReturn (RVal v))
  | ByReference => undefined end.
Proof. reflexivity. Qed.
Lemma exec_if : forall b f c s s', exec_stmt sc kind current env (SIf b f c s s') k =
  then_ (exec_stmt sc kind current env f (fun env => test sc env c (fun env x => if x then inner env s else inner env s'))) (k env).
Proof. reflexivity. Qed.
Lemma exec_while : forall e s, exec_stmt sc kind current env (SWhile (CExpr e) s) k =
  then_ (repeat (r <- eval sc env e ; truth call (casts T) r) (inner env s) (ret CNext)) (k env).
Proof. reflexivity. Qed.
Lemma exec_while_declaring : forall t x e s, exec_stmt sc kind current env (SWhile (CDecl t x e) s) k =
  then_ (repeat (ret true) (test sc env (CDecl t x e) (fun env x => if x then inner env s else ret CBreak)) (ret CNext)) (k env).
Proof. reflexivity. Qed.
Lemma exec_for : forall f c e s, exec_stmt sc kind current env (SFor f c e s) k =
  then_ (exec_stmt sc kind current env f (fun env =>
    repeat (r <- eval sc env c ; truth call (casts T) r) (inner env s) (_ <- eval sc env e ; ret CNext))) (k env).
Proof. reflexivity. Qed.

(* A range-based for: the body on one element, and the two orders. *)
Definition element_body (t : cty) (xs : list string) (s : stmt) (p : place) : exec control := match xs with
  | [x] => declare N layout refuse sc t x (RLoc p) env (fun env => inner env s)
  | _ => declare_names layout refuse sc t xs (RLoc p) env (fun env => inner env s) end.
Definition forwards (e : expr) (body : place -> exec control) : exec control :=
  let over r := ps <- elements r ; for_each ps body in
  r <- eval sc env e ;
  match r with
  | RVal (VSpan _ _ _) | RLoc _ | RMove _ => over r
  | RVal (VInit vs) => with_cell (VVec RAny vs) (fun p => over (RLoc p))
  | RVal v => with_cell v (fun p => over (RLoc p)) end.
Lemma exec_range : forall t xs e s, exec_stmt sc kind current env (SForRange t xs e s) k =
  then_ (on_reversed e (fun a => r <- eval sc env a ; ps <- elements r ; for_each (rev ps) (element_body t xs s))
    (forwards e (element_body t xs s))) (k env).
Proof. reflexivity. Qed.

(* The groups of a switch, and the handler of an exception. *)
Definition case_label (v : value) (l : label) : option value := match l with
  | LCase (EId x _) => match enumerator N sc x with Some w => Some w | None => Some VUnit end
  | LCase (EInt z s) => match literal_value z s, v with Some (VInt _ z), VInt k _ => Some (VInt k z) | _, _ => Some VUnit end
  | LCase _ => Some VUnit
  | LDefault => None end.
Definition switch_groups (v : value) : list (list label * stmt) -> list (list (option value) * exec control) :=
  fix go gs := match gs with [] => [] | (ls, s) :: gs => (map (case_label v) ls, inner env s) :: go gs end%list.
Definition handler (ex : exception_kind) : list (option cty * stmt) -> option (exec control) :=
  fix go hs := match hs with
    | [] => None
    | (t, h) :: hs => if catches t ex then Some (exec_stmt sc kind (Some ex) env h (fun _ => ret CNext)) else go hs end.
Lemma exec_switch : forall e gs, exec_stmt sc kind current env (SSwitch e gs) k =
  (r <- eval sc env e ; v <- read r ; then_ (switch v (switch_groups v gs)) (k env)).
Proof. reflexivity. Qed.
Lemma exec_try : forall s hs, exec_stmt sc kind current env (STry s hs) k =
  then_ (catching (inner env s) (fun ex => handler ex hs)) (k env).
Proof. reflexivity. Qed.

Lemma test_declaration : forall t x e (j : environment -> bool -> exec control), test sc env (CDecl t x e) j =
  (r <- eval sc env e ; declare N layout refuse sc t x r env (fun env => match env with
     | (_, (BObj _ p | BRef _ p)) :: _ => b <- truth call (casts T) (RLoc p) ; j env b
     | _ => undefined end)).
Proof. reflexivity. Qed.

End Forms.
End Equations.
