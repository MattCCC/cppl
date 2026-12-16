(* What the evaluator does at each syntax form, as equations between named
   functions: a proof about a form rewrites with its equation and never unfolds
   the mutual recursion. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope string_scope.

Section Equations.

Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : nat -> nat -> bool.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Local Abbreviation eval := (eval N global layout refuse T call).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T call).
Local Abbreviation init_value := (init_value N global layout refuse T call).
Local Abbreviation test := (test N global layout refuse T call).
Implicit Types (sc : scope) (env : environment) (kind : result_kind) (current : option exception_kind).

(* Argument lists. *)
Definition arguments {A} (ev : expr -> exec rv) (skip : expr -> bool) : list expr -> (list rv -> exec A) -> exec A :=
  fix evals (es : list expr) (k : list rv -> exec A) : exec A := match es with
    | [] => k []
    | e :: es => if skip e then evals es k else r <- ev e ; evals es (fun rs => k (r :: rs)%list) end.
Definition plain_arguments {A} (ev : expr -> exec rv) : list expr -> (list rv -> exec A) -> exec A :=
  fix evals (es : list expr) (k : list rv -> exec A) : exec A := match es with
    | [] => k []
    | e :: es => r <- ev e ; evals es (fun rs => k (r :: rs)%list) end.
Definition argument_list (ev : expr -> exec rv) : list expr -> exec (list value) :=
  fix values (es : list expr) : exec (list value) := match es with
    | [] => ret []
    | e :: es => r <- ev e ; v <- obtain refuse r ; vs <- values es ; ret (v :: vs)%list end.
Local Abbreviation evals sc env := (arguments (A := rv) (eval sc env) (drops_self env)).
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
Lemma eval_arrow : forall a f, eval sc env (EArrow a f) = (r <- eval sc env a ; q <- arrow layout call (arrows T) r ;
  match intern N f with Some s => field_access (member_of f (reference_fields T)) s q | None => undefined end).
Proof. reflexivity. Qed.
Lemma eval_index : forall a i, eval sc env (EIndex a i) =
  (r <- eval sc env a ; j <- eval sc env i ; index_any layout refuse call (functors T) r j).
Proof. reflexivity. Qed.
Lemma eval_list : forall es, eval sc env (EList es) = (vs <- argument_list (eval sc env) es ; ret (RVal (VInit vs))).
Proof. reflexivity. Qed.
Lemma eval_braced : forall t es, eval sc env (EBraced t es) = match resolved N sc t with
  | Some u => evals sc env es (fun rs => v <- construct layout refuse call (constructors T u (List.length rs)) u true rs ; ret (RVal v))
  | None => undefined end.
Proof. reflexivity. Qed.
Lemma eval_unary : forall o a, eval sc env (EUn o a) = (r <- eval sc env a ; match o with
  | UDeref => dereference layout call (stars T) r
  | UAddr => match r with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
  | UPreInc => match r with RLoc p => compound refuse layout BAdd p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | UPreDec => match r with RLoc p => compound refuse layout BSub p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | UNot => b <- truth layout call (casts T) r ; ret (RVal (VBool (negb b)))
  | _ => v <- read r ; w <- prefix_unary o v ; ret (RVal w) end).
Proof. intros []; reflexivity. Qed.
Lemma eval_binary : forall o a b, eval sc env (EBin o a b) = match o with
  | BLogAnd => r <- eval sc env a ; x <- truth layout call (casts T) r ;
      if x then r <- eval sc env b ; y <- truth layout call (casts T) r ; ret (RVal (VBool y)) else ret (RVal (VBool false))
  | BLogOr => r <- eval sc env a ; x <- truth layout call (casts T) r ;
      if x then ret (RVal (VBool true)) else r <- eval sc env b ; y <- truth layout call (casts T) r ; ret (RVal (VBool y))
  | _ => r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary refuse o x y ; ret (RVal v) end.
Proof. intros []; reflexivity. Qed.
Lemma eval_assign : forall a b, eval sc env (EAssign a b) = (r <- eval sc env b ; q <- eval sc env a ;
  match q with RLoc p => assign_from refuse layout p r | _ => undefined end).
Proof. reflexivity. Qed.
Lemma eval_compound : forall o a b, eval sc env (EOpAssign o a b) = (r <- eval sc env b ; q <- eval sc env a ;
  match q with RLoc p => compound refuse layout o p r | _ => undefined end).
Proof. reflexivity. Qed.
Lemma eval_conditional : forall c a b, eval sc env (ECond c a b) = (r <- eval sc env c ; x <- truth layout call (casts T) r ;
  let ta := static_type N global T sc env a in let tb := static_type N global T sc env b in
  let ca := static_category N global T sc env a in let cb := static_category N global T sc env b in
  if x then take_arm refuse (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (eval sc env a)
  else take_arm refuse (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (eval sc env b)).
Proof. reflexivity. Qed.
Lemma eval_cast : forall t a, eval sc env (ECast t a) = match resolved N sc t with
  | Some u => r <- eval sc env a ; v <- read r ; w <- cast u v ; ret (RVal w) | None => undefined end.
Proof. reflexivity. Qed.

(* A call of a name that the block does not declare. *)
Definition visit_call (es : list expr) : exec rv := match es with
  | [ELambda _ ps r body; a] => match result_of sc r with
      | Some kind => x <- eval sc env a ; visit (fun q => closure sc kind ps body env [RLoc q]) x
      | None => undefined end
  | _ => undefined end.
Definition merge_call (es : list expr) : exec rv := match es with
  | [a; b; o; ELambda _ ps _ body] => x <- eval sc env a ; y <- eval sc env b ; z <- eval sc env o ;
      merge refuse (fun p q => r <- closure sc (ByValue (RInt KBool)) ps body env [RLoc p; RLoc q] ; truth layout call (casts T) r) x y z
  | _ => undefined end.
Definition scoped_call (f : string) (es : list expr) : exec rv :=
  let n := List.length es in
  let mine := match intern N (sc_class sc) with Some c => member_signatures T c f | None => [] end in
  if existsb (fun _ => true) mine then
    let cs := map sg_candidate (filter (takes n) mine) in
    if existsb (fun g => fn_static (sg_function g)) mine then evals sc env es (invoke layout call cs)
    else match this_place env with Some p => evals sc env es (invoke_method layout call cs (RLoc p)) | None => undefined end
  else evals sc env es (invoke layout call (scoped_candidates N T sc f n)).
Lemma eval_call : forall f ts es, eval sc env (ECall (EId f ts) es) = match assoc f env with
  | Some (BFun g) => evals sc env es g
  | Some _ => undefined
  | None => if String.eqb f "std::visit" then visit_call es
      else if String.eqb f "std::ranges::merge" then merge_call es
      else if is_library f && negb (String.eqb f "std::string")
      then type_arguments N sc env ts (fun us => evals sc env es (library_function layout refuse f us))
      else match resolved N sc (TyName f ts) with
      | Some t => evals sc env es (fun rs => v <- construct layout refuse call (constructors T t (List.length rs)) t false rs ; ret (RVal v))
      | None => scoped_call f es end end.
Proof. reflexivity. Qed.
Lemma eval_method : forall a m es, eval sc env (ECall (EMember a m) es) = (r <- eval sc env a ;
  evals sc env es (method_call layout call (member_functions T m (List.length es)) (library_method layout refuse call (functors T) m) r)).
Proof. reflexivity. Qed.
Lemma eval_arrow_method : forall a m es, eval sc env (ECall (EArrow a m) es) = (r <- eval sc env a ; q <- arrow layout call (arrows T) r ;
  evals sc env es (method_call layout call (member_functions T m (List.length es)) (library_method layout refuse call (functors T) m) q)).
Proof. reflexivity. Qed.

Variables (kind : result_kind) (current : option exception_kind) (k : environment -> exec control).
Local Abbreviation inner env s := (exec_stmt sc kind current env s (fun _ => ret CNext)).

Definition plain_declaration (t : cty) (x : string) (i : init) : exec control :=
  if is_reference t then match i with IEq e => r <- eval sc env e ; declare N layout refuse sc t x r env k | _ => undefined end
  else match local_type N sc env t with
  | None => undefined
  | Some u => v <- init_value sc env u i ;
      with_object layout T call u v (fun p => k ((x, BObj (declared_type N global T sc env u i) p) :: env)%list) end.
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
  then_ (repeat (r <- eval sc env e ; truth layout call (casts T) r) (inner env s) (ret CNext)) (k env).
Proof. reflexivity. Qed.
Lemma exec_while_declaring : forall t x e s, exec_stmt sc kind current env (SWhile (CDecl t x e) s) k =
  then_ (repeat (ret true) (test sc env (CDecl t x e) (fun env x => if x then inner env s else ret CBreak)) (ret CNext)) (k env).
Proof. reflexivity. Qed.
Lemma exec_for : forall f c e s, exec_stmt sc kind current env (SFor f c e s) k =
  then_ (exec_stmt sc kind current env f (fun env =>
    repeat (r <- eval sc env c ; truth layout call (casts T) r) (inner env s) (_ <- eval sc env e ; ret CNext))) (k env).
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
Lemma exec_range : forall t xs e s, exec_stmt sc kind current env (SForRange t xs e s) k = then_ match e with
    | ECall (EId f _) [a] => if String.eqb f "std::views::reverse"
        then r <- eval sc env a ; ps <- elements r ; for_each (rev ps) (element_body t xs s) else forwards e (element_body t xs s)
    | _ => forwards e (element_body t xs s) end (k env).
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
     | (_, (BObj _ p | BRef _ p)) :: _ => b <- truth layout call (casts T) (RLoc p) ; j env b
     | _ => undefined end)).
Proof. reflexivity. Qed.

End Forms.
End Equations.
