(* The static types in an elaborated program.

   NativeCxxElaboration types every expression to resolve the calls, and keeps
   only the resolved program. A statement about the uses of a class in the
   text ("no such object is copied", "every call is one of these") needs the
   types again. This pass types the elaborated program with the rules and the
   tables of NativeCxxElaboration, where a call of a function of the program
   already carries its number, and lists what it sees:
   - every expression that is evaluated or named, with where it stands, the
     types and value categories of its operands, and its own (`Value`);
   - every name a function declares, with its type (`Name`);
   - the elements that a range-for hands its declaration (`Element`).
   It refuses a program where a type does not come out, where a member function
   is not one of the class of its object, or where an argument does not
   convert to its parameter.

   Whether the list is complete can be computed: `function_expressions` lists
   the expressions of a function from the tree alone, in the same order, and
   `declared_expressions` those of the initializers outside the functions.

   The pass is a definition, and no theorem relates the types to the values a
   run computes. A fact stated with it is a fact about the text.

   Functions of the containers are outside: their class templates are run from
   their sources by machines of their own, and their texts hold packs, which
   have no rule here.

   Place under the M7 theorem: NativeUnrTableUses computes with it that the
   kernel uses its tables only as the theorems on OrderedTable say. *)
From Stdlib Require Import String List ZArith Bool Arith PeanoNat.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxElaboration.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope checked_scope.

(* Where an expression stands. *)
Inductive role : Type :=
| Operand (e : expr) (i : nat)    (* operand i of the expression e; the object of a member call is its operand 0 *)
| Dropped                         (* the whole of a statement, or what a for statement steps by *)
| Initial (t : cty)               (* the initializer of a name, a member or a parameter declared with the type t *)
| Returned (t : cty)              (* of a function with the result t *)
| Ranged                          (* the range of a range-for *)
| Tested                          (* a condition, the value of a switch, a label *)
| Thrown.
Inductive item : Type :=
| Value (r : role) (e : expr) (operands : list argument) (gives : argument)
| Name (x : string) (t : cty)     (* a reference keeps its reference type *)
| Element (t u : cty).            (* declared with t, from an element of type u *)

(* ------------------------------------------------------------------------ *)
(* The expressions of a tree, each before its parts. A lambda is one, and the
   name of a function that is called is none. *)
Fixpoint expressions (e : expr) {struct e} : list expr :=
  let all := fix all (es : list expr) : list expr := match es with [] => [] | e :: es => expressions e ++ all es end in
  e :: match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a => expressions a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => expressions a ++ expressions b
  | ECond a b c => expressions a ++ expressions b ++ expressions c
  | ECall (EMember a _ | EArrow a _ | EMethod a _ _ _) es => expressions a ++ all es
  | ECall _ es | EBraced _ es | EList es => all es
  | ELambda _ _ _ body => stmt_expressions body
  | _ => []
  end
with stmt_expressions (s : stmt) {struct s} : list expr :=
  let all := fix all (es : list expr) : list expr := match es with [] => [] | e :: es => expressions e ++ all es end in
  match s with
  | SSeq a b => stmt_expressions a ++ stmt_expressions b
  | SBlock a => stmt_expressions a
  | SExpr e | SBind _ _ e | SReturn (Some e) | SThrow (Some e) => expressions e
  | SDecl _ _ i => init_expressions i
  | SReturnList es => all es
  | SIf _ first k a b => stmt_expressions first ++ condition_expressions k ++ stmt_expressions a ++ stmt_expressions b
  | SWhile k a => condition_expressions k ++ stmt_expressions a
  | SFor first k e a => stmt_expressions first ++ expressions k ++ expressions e ++ stmt_expressions a
  | SForRange _ _ e a => expressions e ++ stmt_expressions a
  | SSwitch e groups =>
      expressions e ++ (fix go (gs : list (list label * stmt)) : list expr := match gs with
        | [] => []
        | (ls, a) :: gs =>
            (fix labels (ls : list label) : list expr := match ls with
              | [] => [] | LCase e :: ls => expressions e ++ labels ls | LDefault :: ls => labels ls end) ls ++ stmt_expressions a ++ go gs
        end) groups
  | STry a handlers =>
      stmt_expressions a ++ (fix go (hs : list (option cty * stmt)) : list expr := match hs with
        | [] => [] | (_, h) :: hs => stmt_expressions h ++ go hs end) handlers
  | _ => []
  end
with init_expressions (i : init) {struct i} : list expr :=
  let all := fix all (es : list expr) : list expr := match es with [] => [] | e :: es => expressions e ++ all es end in
  match i with INone => [] | IEq e => expressions e | IParen es | IBrace es => all es end
with condition_expressions (k : condition) {struct k} : list expr :=
  match k with CExpr e | CDecl _ _ e => expressions e end.
Definition function_expressions (f : func) : list expr :=
  flat_map (fun d => match d with Some e => expressions e | None => [] end) (fn_defaults f)
  ++ flat_map (fun q => init_expressions (snd q)) (fn_inits f)
  ++ match fn_body f with Some b => stmt_expressions b | None => [] end.

(* ------------------------------------------------------------------------ *)
Section Typing.
Variable P : program.
Variable N : names.
Variable E : dictionary (list entity).
Variable constants : dictionary (cty * category).
Variable functions : list (positive * func).

Definition object (a : argument) : checked (cty * category) :=
  match a with Typed t c _ => Fine (t, c) | Braced _ => Refused "a braced list for an object" end.
Definition typed (r : cty * category) : argument := Typed (fst r) (snd r) false.
(* What a call with the declared result t gives. *)
Definition result (t : cty) : argument := Typed (referred t) (category_of_type t) false.
(* A lambda has no type here. *)
Definition a_lambda : argument := Braced [].

Definition function_at (i : positive) : checked func := known "a function" (table_lookup i functions).
Definition is_constructor (f : func) : bool := String.eqb (last_component (fn_name f) "") "constructor".
(* A constructor gives an object of its class. The arguments of a class
   template are those of the object it copies, or the ones its argument
   deduces. *)
Definition made_object (f : func) (args : list argument) : checked cty :=
  match class_template N f, args with
  | [], _ => Fine (plain (fn_class f))
  | [_], [Typed t _ _] =>
      let u := if named (fn_class f) t then unqualified t else deduced_class N E (plain (fn_class f)) args in
      _ <- require (Nat.eqb (List.length (arguments_of u)) 1) "the arguments of a class template" ; Fine u
  | _, _ => Refused ("a constructor of the class template " ++ fn_class f)
  end.

Section Place.
Variable sc : scope.
Definition full (env : static_names) (t : cty) : checked cty := known "a type" (typed_name N sc env t).
(* The type of a declared name. *)
Definition declared (env : static_names) (t : cty) (a : argument) : checked cty :=
  if has_placeholder t then match a with
    | Typed u c _ => known "a placeholder type" (deduced t u c)
    | Braced _ => Refused "a placeholder for a braced list" end
  else full env t.
Fixpoint parameters_named (ps : list param) (ts : list cty) : list item :=
  match ps, ts with p :: ps, t :: ts => Name (par_name p) t :: parameters_named ps ts | _, _ => [] end.
(* The first n names of env, which a structured binding declared: each names a part of the object bound. *)
Definition parts_named (n : nat) (env : static_names) : list item :=
  flat_map (fun b => match snd b with NObject u => [Name (fst b) (TyRef u)] | _ => [] end) (firstn n env).
(* A call of the function i, on an object of type t if it is a member function. *)
Definition call_of (i : positive) (f : func) (bound : list (string * cty)) (args : list argument) : checked cty :=
  let ps := map (substitute bound) (en_parameters (entity_of N (i, f))) in
  _ <- require (Nat.leb (List.length args) (List.length ps) && forallb (fun x => accepted P N E sc (fst x) (snd x)) (combine ps args))
         ("the arguments of " ++ fn_name f) ;
  Fine (substitute bound (en_result (entity_of N (i, f)))).

Fixpoint typed_expr (env : static_names) (r : role) (e : expr) {struct e} : checked (list item * argument) :=
  let all := fix all (i : nat) (es : list expr) : checked (list item * list argument) := match es with
    | [] => Fine ([], [])
    | a :: es => x <- typed_expr env (Operand e i) a ; y <- all (S i) es ; Fine (fst x ++ fst y, snd x :: snd y)
    end in
  let whole (l : list item) (ts : list argument) (t : argument) : checked (list item * argument) := Fine (Value r e ts t :: l, t) in
  let leaf (t : argument) := whole [] [] t in
  match e with
  | EInt z s => t <- known "an integer literal" (literal_type z s) ; leaf (Typed t Prvalue (Z.eqb z 0))
  | EBool _ => leaf (typed (truth_type, Prvalue))
  | EStr _ => leaf (typed (TyConst literal_text, Lvalue))
  | EChr _ => leaf (typed (plain "char", Prvalue))
  | ENull => leaf (typed (null_type, Prvalue))
  | EThis => match assoc "this" env with Some (NObject t) => leaf (typed (TyPtr t, Prvalue)) | _ => Refused "this outside a member function" end
  | EId x [] => t <- name_type N sc constants env x ; leaf (typed t)
  | EId x _ =>
      if member_of x ["std::is_nothrow_move_constructible_v"; "std::is_nothrow_destructible_v"] then leaf (typed (truth_type, Prvalue))
      else if String.eqb x "sizeof" then leaf (typed (size_type, Prvalue)) else Refused ("the name " ++ x)
  | EMember a f =>
      x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ;
      u <- known ("the member " ++ f) (member_type N (fst o) (snd o) f) ; whole (fst x) [snd x] (typed u)
  | EArrow a f =>
      x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ; p <- through_arrow P N E sc (fst o) (snd o) ;
      u <- known ("the member " ++ f) (member_type N (fst p) Lvalue f) ; whole (fst x) [snd x] (typed u)
  | EIndex a i =>
      x <- typed_expr env (Operand e 0) a ; y <- typed_expr env (Operand e 1) i ; o <- object (snd x) ;
      u <- (if named "std::map" (fst o) || named "detail::OrderedTable" (fst o)
            then match arguments_of (fst o) with _ :: v :: _ => Fine v | _ => Refused "the types of a map" end
            else known "an element" (match pointee_type (fst o) with Some v => Some v | None => element_type (fst o) end)) ;
      whole (fst x ++ fst y) [snd x; snd y] (typed (u, Lvalue))
  | EList es => x <- all 0 es ; whole (fst x) (snd x) (Braced (snd x))
  | EBraced t es =>
      u <- full env t ; x <- all 0 es ; whole (fst x) (snd x) (typed (deduced_class N E (unqualified u) (snd x), Prvalue))
  | EUn o a => x <- typed_expr env (Operand e 0) a ; u <- unary_result P N E sc o (snd x) ; whole (fst x) [snd x] (typed u)
  | EBin o a b =>
      x <- typed_expr env (Operand e 0) a ; y <- typed_expr env (Operand e 1) b ; u <- binary_result P N E sc o (snd x) (snd y) ;
      whole (fst x ++ fst y) [snd x; snd y] (typed u)
  | EAssign a b =>
      x <- typed_expr env (Operand e 0) a ; y <- typed_expr env (Operand e 1) b ; u <- assignable (snd x) (snd y) ;
      whole (fst x ++ fst y) [snd x; snd y] (typed u)
  | EOpAssign o a b =>
      x <- typed_expr env (Operand e 0) a ; y <- typed_expr env (Operand e 1) b ; _ <- binary_result P N E sc o (snd x) (snd y) ;
      u <- assignable (snd x) (snd y) ; whole (fst x ++ fst y) [snd x; snd y] (typed u)
  | ECond k a b =>
      z <- typed_expr env Tested k ; x <- typed_expr env (Operand e 1) a ; y <- typed_expr env (Operand e 2) b ;
      u <- conditional_object (snd x) (snd y) ; whole (fst z ++ fst x ++ fst y) [snd z; snd x; snd y] (typed u)
  | ECast t a => u <- full env t ; x <- typed_expr env (Operand e 0) a ; whole (fst x) [snd x] (result u)
  | ECall (EId f ts) es =>
      match assoc f env with
      | Some (NLambda self ps u) =>
          x <- match self, es with
               | true, EId _ _ as me :: es => x <- all 1 es ; Fine (Value (Operand e 0) me [] a_lambda :: fst x, a_lambda :: snd x)
               | true, _ => Refused "the lambda that a lambda is given"
               | false, _ => all 0 es
               end ;
          whole (fst x) (snd x) (result u)
      | Some _ => Refused ("a call of the object " ++ f)
      | None =>
          if String.eqb f "std::visit" then
            (* the variant, and one lambda for each of its alternatives *)
            match es with
            | a :: ls =>
                x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ;
                y <- (fix arms (i : nat) (ts : list cty) (ls : list expr) {struct ls} : checked (list item * list cty) := match ts, ls with
                       | [], [] => Fine ([], [])
                       | u :: ts, ELambda _ [p] (Some r) body as l :: ls =>
                           w <- full env r ;
                           v <- known "the parameter of a visitor" (deduced (par_type p) (part_of (fst o) u) (snd o)) ;
                           s <- typed_stmt w ((par_name p, NObject (referred v)) :: env) body ;
                           z <- arms (S i) ts ls ;
                           Fine (Value (Operand e i) l [] a_lambda :: Name (par_name p) v :: fst (fst s) ++ fst z, w :: snd z)
                       | _, _ => Refused "the arms of std::visit"
                       end) 1 (arguments_of (fst o)) ls ;
                w <- match snd y with
                     | w :: ws => _ <- require (forallb (same w) ws) "the results of std::visit" ; Fine w
                     | [] => Refused "std::visit of no alternative" end ;
                whole (fst x ++ fst y) [snd x] (result w)
            | [] => Refused "std::visit"
            end
          else if String.eqb f "assert" then x <- all 0 es ; whole (fst x) (snd x) (result (plain "void"))
          else if String.eqb f "std::ranges::merge" then
            match es with
            | [a; b; o; ELambda _ ps _ body as l] =>
                x <- typed_expr env (Operand e 0) a ; y <- typed_expr env (Operand e 1) b ; z <- typed_expr env (Operand e 2) o ;
                us <- each (parameter N sc env) ps ; s <- typed_stmt unknown_type (bind_objects ps us env) body ;
                whole (fst x ++ fst y ++ fst z ++ Value (Operand e 3) l [] a_lambda :: parameters_named ps us ++ fst (fst s))
                  [snd x; snd y; snd z] (typed (plain "std::ranges::merge_result", Prvalue))
            | _ => Refused "std::ranges::merge"
            end
          else
            x <- all 0 es ;
            if is_library f && negb (String.eqb f "std::string") then
              us <- each (full env) ts ; u <- library_call P N E sc f us (snd x) ; whole (fst x) (snd x) (typed u)
            else
              u <- full env (TyName f ts) ; whole (fst x) (snd x) (typed (deduced_class N E (unqualified u) (snd x), Prvalue))
      end
  | ECall (EFunction i) es =>
      f <- function_at i ; x <- all 0 es ;
      if is_constructor f then
        u <- made_object f (snd x) ; _ <- call_of i f (bound_by N u) (snd x) ; whole (fst x) (snd x) (typed (u, Prvalue))
      else u <- call_of i f [] (snd x) ; whole (fst x) (snd x) (result u)
  | ECall (EMethod a through n i) es =>
      x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ;
      p <- (if through then through_arrow P N E sc (fst o) (snd o) else Fine o) ;
      m <- number_of N (fst p) ; f <- function_at i ;
      _ <- require (Pos.eqb m n && String.eqb (fn_class f) (class_name (fst p))) "the class of a member function" ;
      y <- all 1 es ; u <- call_of i f (bound_by N (fst p)) (snd y) ;
      whole (fst x ++ fst y) (snd x :: snd y) (result u)
  | ECall (EMember a m) es =>
      x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ; y <- all 1 es ;
      u <- library_member P N E sc (fst o) (snd o) m (snd y) ; whole (fst x ++ fst y) (snd x :: snd y) (typed u)
  | ECall (EArrow a m) es =>
      x <- typed_expr env (Operand e 0) a ; o <- object (snd x) ; p <- through_arrow P N E sc (fst o) (snd o) ; y <- all 1 es ;
      u <- library_member P N E sc (fst p) (snd p) m (snd y) ; whole (fst x ++ fst y) (snd x :: snd y) (typed u)
  | _ => Refused "an expression without a type"
  end
(* A statement of a function with the result ret: what it holds, the names after it, and the types of its `return`s. *)
with typed_stmt (ret : cty) (env : static_names) (s : stmt) {struct s} : checked (list item * static_names * list cty) :=
  let all := fix all (r : role) (es : list expr) : checked (list item) := match es with
    | [] => Fine []
    | a :: es => x <- typed_expr env r a ; y <- all r es ; Fine (fst x ++ y)
    end in
  match s with
  | SSkip | SStaticAssert | SBreak | SContinue | SThrow None => Fine ([], env, [])
  | SSeq a b =>
      '(l, env', ts) <- typed_stmt ret env a ; '(l', env'', us) <- typed_stmt ret env' b ; Fine (l ++ l', env'', ts ++ us)
  | SBlock a => '(l, _, ts) <- typed_stmt ret env a ; Fine (l, env, ts)
  | SExpr e => x <- typed_expr env Dropped e ; Fine (fst x, env, [])
  | SDecl t x (IEq (ELambda _ ps r body as f)) =>
      stated <- match r with Some r => u <- full env r ; Fine (Some u) | None => Fine None end ;
      let self := match ps with Param (TyRRef TyAuto) y :: _ => String.eqb y "self" | _ => false end in
      let qs := if self then tl ps else ps in
      us <- each (parameter N sc env) qs ;
      env' <- (if self then match stated with Some u => Fine (("self", NLambda true us u) :: env)
                                     | None => Refused "the result of a lambda that calls itself" end else Fine env) ;
      '(l, _, ts) <- typed_stmt (match stated with Some u => u | None => unknown_type end) (bind_objects qs us env') body ;
      u <- match stated with Some u => Fine u | None => deduced_result ts end ;
      Fine (Value (Initial t) f [] a_lambda :: parameters_named qs us ++ l, (x, NLambda self us u) :: env, [])
  | SDecl t x i =>
      if is_reference t || has_placeholder t then
        match i with
        | IEq e => y <- typed_expr env (Initial t) e ; u <- declared env t (snd y) ;
                   Fine (fst y ++ [Name x u], (x, NObject (referred u)) :: env, [])
        | _ => Refused ("the initializer of " ++ x)
        end
      else
        u <- full env t ;
        l <- match i with
             | INone => Fine []
             | IEq e => y <- typed_expr env (Initial u) e ; Fine (fst y)
             | IParen es | IBrace es => all (Initial u) es
             end ;
        Fine (l ++ [Name x u], (x, NObject (referred u)) :: env, [])
  | SBind t xs e =>
      y <- typed_expr env (Initial t) e ; o <- object (snd y) ; env' <- structured N t xs (fst o) (snd o) env ;
      Fine (fst y ++ parts_named (List.length xs) env', env', [])
  | SUsing x t => u <- full env t ; Fine ([], (x, NType u) :: env, [])
  | SReturn None => Fine ([], env, [plain "void"])
  | SReturn (Some e) =>
      x <- typed_expr env (Returned ret) e ;
      Fine (fst x, env, [match snd x with Typed t _ _ => decayed t | Braced _ => unknown_type end])
  | SReturnList es => l <- all (Returned ret) es ; Fine (l, env, [unknown_type])
  | SIf true _ _ _ _ => Refused "an if constexpr"
  | SIf false first k a b =>
      '(l0, env', _) <- typed_stmt ret env first ; '(l1, env'') <- typed_condition env' k ;
      '(l2, _, ts) <- typed_stmt ret env'' a ; '(l3, _, us) <- typed_stmt ret env'' b ; Fine (l0 ++ l1 ++ l2 ++ l3, env, ts ++ us)
  | SWhile k a => '(l, env') <- typed_condition env k ; '(l', _, ts) <- typed_stmt ret env' a ; Fine (l ++ l', env, ts)
  | SFor first k e a =>
      '(l, env', _) <- typed_stmt ret env first ; x <- typed_expr env' Tested k ; y <- typed_expr env' Dropped e ;
      '(l', _, ts) <- typed_stmt ret env' a ; Fine (l ++ fst x ++ fst y ++ l', env, ts)
  | SForRange t xs e a =>
      y <- typed_expr env Ranged e ;
      u <- match snd y with
           | Typed u _ _ => known "the elements of a range"
               (element_type (if named "std::ranges::reverse_view" u then match arguments_of u with v :: _ => v | [] => u end else u))
           | Braced (Typed u _ _ :: _) => Fine (constant u)
           | Braced _ => Refused "the elements of a list"
           end ;
      b <- match xs with
           | [x] => v <- declared env t (Typed u Lvalue false) ; Fine ([Name x v], (x, NObject (referred v)) :: env)
           | _ => env' <- structured N t xs u Lvalue env ; Fine (parts_named (List.length xs) env', env')
           end ;
      '(l, _, ts) <- typed_stmt ret (snd b) a ; Fine (fst y ++ Element t u :: fst b ++ l, env, ts)
  | SSwitch e groups =>
      y <- typed_expr env Tested e ;
      gs <- (fix go (gs : list (list label * stmt)) : checked (list item * list cty) := match gs with
               | [] => Fine ([], [])
               | (ls, a) :: gs =>
                   l <- (fix labels (ls : list label) : checked (list item) := match ls with
                           | [] => Fine []
                           | LCase e :: ls => x <- typed_expr env Tested e ; z <- labels ls ; Fine (fst x ++ z)
                           | LDefault :: ls => labels ls end) ls ;
                   '(l', _, ts) <- typed_stmt ret env a ; z <- go gs ; Fine (l ++ l' ++ fst z, ts ++ snd z)
               end) groups ;
      Fine (fst y ++ fst gs, env, snd gs)
  | SThrow (Some e) => x <- typed_expr env Thrown e ; Fine (fst x, env, [])
  | STry a handlers =>
      '(l, _, ts) <- typed_stmt ret env a ;
      hs <- (fix go (hs : list (option cty * stmt)) : checked (list item * list cty) := match hs with
               | [] => Fine ([], [])
               | (_, h) :: hs => '(l', _, us) <- typed_stmt ret env h ; z <- go hs ; Fine (l' ++ fst z, us ++ snd z)
               end) handlers ;
      Fine (l ++ fst hs, env, ts ++ snd hs)
  end
with typed_condition (env : static_names) (k : condition) {struct k} : checked (list item * static_names) :=
  match k with
  | CExpr e => x <- typed_expr env Tested e ; Fine (fst x, env)
  | CDecl t x e =>
      y <- typed_expr env (Initial t) e ; u <- declared env t (snd y) ; Fine (fst y ++ [Name x u], (x, NObject (referred u)) :: env)
  end.
(* The initializer of a member or a variable of type t. *)
Definition typed_init (env : static_names) (t : cty) (i : init) : checked (list item) :=
  match i with
  | INone => Fine []
  | IEq e => y <- typed_expr env (Initial t) e ; Fine (fst y)
  | IParen es | IBrace es => ys <- each (typed_expr env (Initial t)) es ; Fine (List.concat (map fst ys))
  end.
End Place.

(* The type that the member x is declared with, in an object of type t. *)
Definition field_type (t : cty) (x : string) : checked cty :=
  match own_class N (class_name t) with
  | Some k => match find (fun f => String.eqb (fld_name f) x) (cls_fields k) with
              | Some f => u <- known "the type of a member" (typed_name N (class_scope k) [] (fld_type f)) ; Fine (substitute (bound_by N t) u)
              | None => Refused ("the member " ++ x) end
  | None => Refused "the class of a member"
  end.
Definition typed_function (f : func) : checked (list item) :=
  let sc := scope_of f in
  within (fn_file f ++ ": " ++ fn_name f) (
    ts <- each (parameter N sc []) (fn_params f) ;
    let this := TyName (fn_class f) (map plain (class_template N f)) in
    let env := bind_objects (fn_params f) ts
      (if String.eqb (fn_class f) "" || fn_static f then [] else [("this", NObject (if fn_const f then constant this else this))]) in
    ds <- each (fun x => match snd x with None => Fine [] | Some e => y <- typed_expr sc [] (Initial (fst x)) e ; Fine (fst y) end)
            (combine ts (fn_defaults f)) ;
    qs <- each (fun q => t <- field_type this (fst q) ; typed_init sc env t (snd q)) (fn_inits f) ;
    body <- match fn_body f with
            | None => Fine []
            | Some b => x <- typed_stmt sc (or_unknown (typed_name N sc [] (fn_return f))) env b ; Fine (fst (fst x))
            end ;
    Fine (parameters_named (fn_params f) ts ++ List.concat ds ++ List.concat qs ++ body)).
(* The members of a class, with their initializers, and a variable outside the functions. *)
Definition typed_field (k : class) (f : field) : checked (list item) :=
  within (cls_name k ++ "::" ++ fld_name f) (
    t <- full (class_scope k) [] (fld_type f) ; l <- typed_init (class_scope k) [] t (fld_init f) ; Fine (l ++ [Name (fld_name f) t])).
Definition typed_class (k : class) : checked (list item) :=
  ls <- each (typed_field k) (cls_fields k ++ cls_statics k) ; Fine (List.concat ls).
Definition typed_variable (v : global) : checked (list item) :=
  let sc := file_scope (var_file v) (var_name v) "" [] in
  within (var_name v) (t <- full sc [] (var_type v) ; l <- typed_init sc [] t (var_init v) ; Fine (l ++ [Name (var_name v) t])).
End Typing.

(* The functions of a program outside the containers, each with its items. A
   friend that a container declares belongs to it by its name. *)
Definition in_container (c : string) : bool := member_of c container_classes.
Definition of_container (f : func) : bool :=
  in_container (fn_class f)
  || existsb (fun c => String.eqb (fn_name f) (c ++ "::" ++ last_component (fn_name f) "")) container_classes.
Definition client_functions (functions : list (positive * func)) : list (positive * func) :=
  filter (fun d => negb (of_container (snd d))) functions.
Definition typed_functions (P : program) (N : names) : checked (list (positive * list item)) :=
  let E := entity_table P N in
  let constants := constant_table P N in
  let functions := function_table P in
  each (fun d => l <- typed_function P N E constants functions (snd d) ; Fine (fst d, l)) (client_functions functions).
(* The members of its classes outside the containers and its variables. *)
Definition client_classes (P : program) : list class := filter (fun k => negb (in_container (cls_name k))) (prg_classes P).
Definition typed_declarations (P : program) (N : names) : checked (list item) :=
  let E := entity_table P N in
  let constants := constant_table P N in
  let functions := function_table P in
  ks <- each (typed_class P N E constants functions) (client_classes P) ;
  vs <- each (typed_variable P N E constants functions) (prg_variables P) ;
  Fine (List.concat ks ++ List.concat vs).
Definition declared_expressions (P : program) : list expr :=
  flat_map (fun k => flat_map (fun f => init_expressions (fld_init f)) (cls_fields k ++ cls_statics k)) (client_classes P)
  ++ flat_map (fun v => init_expressions (var_init v)) (prg_variables P).
