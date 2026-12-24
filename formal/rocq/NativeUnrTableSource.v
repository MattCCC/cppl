(* What the member functions of detail::OrderedTable, of its Node and of its
   const_iterator do on NativeUnrTableMachine: the parsed and elaborated trees
   of ordered_table.hpp, taken from the function table of a program (for the
   kernel: NativeKernelProgram.kernel_functions, computed from the captured
   bytes), turned into commands form by form. The rules are those
   NativeCxxHeap.heval, hstmt and hrun give the same forms; a form the header
   does not use has no rule and is a Fault.

   Place under the M7 theorem: `kernel_table` is the `enter` of the table
   machine for the kernel. It is what a host runs where client code calls a
   member of a table, in the place of the operation of NativeUnrLibrary on
   the library map.

   The decisions a compiler makes on the text (names, types, value categories,
   the instance of the template) are computed when a function is entered, by
   the functions NativeCxxHeap uses. What happens when the program runs is a
   program of NativeUnrTableLibrary, reached through the record `ops`, so that
   the text of a function can be normalized to its sequence of operations
   without unfolding them (NativeUnrTableCode).

   Where this reading differs from NativeCxxHeap.
   - `this` is the place of the object and is never a pointer value: the text
     uses it as `*this` and to call a member, and both have their own rule.
   - `std::make_unique<Node>` asks the platform for the node of a row of the
     instance (`Row`), which is what the library map asks for an entry, and
     not for an object of the class by its layout: the size of a node of an
     instance is the platform's `row_size`.
   - `Less{}(a, b)` is given the two places. std::less reads them and compares
     two integers; an order of the program is asked (`TAsk`).
   - The comparison of two iterators that the class declares `= default`
     compares their one member, as NativeCxxHeap.combine does where the text
     of a client compares them.
   - A mapped value that is a std::pair may be built from two arguments, its
     two members in order (`try_emplace(key, low, high)`); NativeCxxHeap builds
     a member of a row from one argument or none.
   - The constructor declared `= default` without parameters gives every
     member its default member initializer. The move constructor declared
     `= default` and the two assignments are not run: a table is moved and
     assigned as a value of client code is (NativeUnrTableLibrary.vacated,
     copy). *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* The operations of a running member function. *)
Record ops := Ops {
  o_into : rty -> hrv -> tprog value;                 (* an object of the function from an expression *)
  o_element : rty -> hrv -> tprog value;              (* a member of a pair from an expression *)
  o_obtain : hrv -> tprog value;                      (* a value from an expression *)
  o_initialize : rty -> value -> tprog value;         (* a value of a type from a braced list *)
  o_truth : hrv -> tprog bool;
  o_combine : binop -> value -> value -> tprog value;
  o_unary : unop -> value -> tprog value;
  o_compound : binop -> spot -> hrv -> tprog hrv;     (* ++x, --x *)
  o_assign : spot -> hrv -> tprog hrv;
  o_cast : rty -> value -> tprog value;
  o_arm : arm_rule -> arm_copy -> tprog hrv -> tprog hrv;
  o_order : hrv -> hrv -> tprog bool;                 (* Less{}(a, b) *)
  o_node : positive -> list hrv -> tprog value;       (* std::make_unique<Node> *)
  o_fresh : rty -> option value;
  o_blank : rty -> option value }.
Definition real_ops (layout : sym -> option (list (sym * rty * option value))) (F : shape)
    (batch : bool) (T : instance) : ops := {|
  o_into := into_own F layout batch; o_element := into F layout batch; o_obtain := obtain_own F batch;
  o_initialize := initialize F layout batch; o_truth := truth; o_combine := combine; o_unary := unary;
  o_compound := compound layout; o_assign := assign_to F layout batch; o_cast := cast;
  o_arm := take_arm F batch; o_order := order T; o_node := make_node batch T;
  o_fresh := fresh layout 8; o_blank := blank layout 8 |}.

(* What a name stands for in a running member function. *)
Inductive binding : Type :=
| BObj (t : rty) (l : spot)        (* an object of this scope *)
| BLvalue (t : rty) (l : spot)     (* a reference bound to an lvalue *)
| BXvalue (t : rty) (l : spot)     (* a reference bound to an rvalue *)
| BPack (rs : list hrv).           (* forwarding references, as passed *)
Definition benv := list (string * binding).
(* The names as NativeCxxHeap sees them, for what is decided on the text. *)
Definition plain (r : hrv) : rv :=
  match r with HVal v => RVal v | HLoc l => RLoc (spot_place l) | HMove l => RMove (spot_place l) end.
Definition erased (env : benv) : henv :=
  map (fun x => (fst x, match snd x with
                        | BObj t l => HObj t (spot_place l)
                        | BLvalue t l => HLvalue t (spot_place l)
                        | BXvalue t l => HXvalue t (spot_place l)
                        | BPack rs => HPack (map plain rs)
                        end)) env.
Definition this_spot (env : benv) : option spot :=
  match assoc "this" env with Some (BLvalue _ l) => Some l | _ => None end.
Fixpoint bind_all (xs : list string) (ls : list spot) (env : benv) : option benv :=
  match xs, ls with
  | [], [] => Some env
  | x :: xs, l :: ls => bind_all xs ls ((x, BLvalue RAny l) :: env)
  | _, _ => None
  end.
(* The comparison of two iterators that the class declares `= default`. *)
Definition iterator_equality : string := "detail::OrderedTable::const_iterator::operator==".

Section Program.
Variable N : names.
Variable batch : bool.            (* a copy is in progress *)
Variable T : instance.            (* OrderedTable<Key, Value, Less> *)
Variable o : ops.
Let inst : list (string * rty) := [("Key", i_key T); ("Value", i_value T)].

Definition name (sc : scope) (env : benv) (x : string) : tprog hrv :=
  match assoc x env with
  | Some (BObj _ l) | Some (BLvalue _ l) | Some (BXvalue _ l) => done (HLoc l)
  | Some (BPack _) => fault Access
  | None =>
      match field_type N sc x, intern N x, this_spot env with
      | Some _, Some s, Some l => done (HLoc (member_spot l s))
      | _, _, _ => if String.eqb x "std::piecewise_construct" then done (HVal VUnit) else fault Access
      end
  end.
(* NativeCxxHeap.select. *)
Definition select (f : string) (r : hrv) : tprog hrv :=
  match intern N f with
  | Some s => match r with
              | HLoc l => done (HLoc (member_spot l s))
              | HMove l => done (HMove (member_spot l s))
              | HVal (VObj _ fs) => given Access (option_map HVal (field_get s fs))
              | HVal _ => fault Access
              end
  | None => fault Access
  end.
(* A member function of the object's own class, by its number. *)
Definition call_member (c i : positive) (object : hrv) (rs : list hrv) : tprog hrv :=
  v <- match object with HVal v => done v | HLoc l | HMove l => peek l end ;
  match v with
  | VObj d _ => if same_class c d then call batch T i (object :: rs) else fault Access
  | _ => fault Access
  end.
(* The library functions the header calls by name. *)
Definition call_named (f : string) (rs : list hrv) : tprog hrv :=
  if String.eqb f "std::addressof" then match rs with [r] => address r | _ => fault Library end
  else if String.eqb f "assert" then
    match rs with [a] => b <- o_truth o a ; if b then done (HVal VUnit) else abort | _ => fault Library end
  else fault Library.
Definition method (m : string) (r : hrv) (rs : list hrv) : tprog hrv :=
  if String.eqb m "get" then match rs with [] => get r | _ => fault Library end else fault Library.

(* Expressions: NativeCxxHeap.heval. *)
Fixpoint eval (sc : scope) (env : benv) (e : expr) {struct e} : tprog hrv :=
  let args := fix args (es : list expr) : tprog (list hrv) :=
    match es with
    | [] => done []
    | EExpand (ECall (EId _ _) [EId x _]) :: es =>
        match assoc x env with Some (BPack rs) => rest <- args es ; done (splice rs rest) | _ => fault Control end
    | e :: es => r <- eval sc env e ; rest <- args es ; done (r :: rest)
    end in
  match e with
  | EInt z s => v <- given Integer (literal_value z s) ; done (HVal v)
  | EBool b => done (HVal (VBool b))
  | ENull => done (HVal (VPtr None))
  | EList es =>
      vs <- (fix values (es : list expr) : tprog (list value) := match es with
        | [] => done []
        | e :: es => r <- eval sc env e ; v <- o_obtain o r ; vs <- values es ; done (v :: vs) end) es ;
      done (HVal (VInit vs))
  | EId x _ => name sc env x
  | EMember a f => r <- eval sc env a ; select f r
  | EArrow a f => r <- eval sc env a ; v <- read r ; q <- pointed v ; select f (HLoc (Slot q))
  | EUn UDeref EThis => match this_spot env with Some l => done (HLoc l) | None => fault Access end
  | EUn UDeref a => r <- eval sc env a ; dereference r
  | EUn UAddr a => r <- eval sc env a ; address r
  | EUn UPreInc a => r <- eval sc env a ;
      match r with HLoc l => o_compound o BAdd l (HVal (VInt (KI 32) 1)) | _ => fault Access end
  | EUn UPreDec a => r <- eval sc env a ;
      match r with HLoc l => o_compound o BSub l (HVal (VInt (KI 32) 1)) | _ => fault Access end
  | EUn UNot a => r <- eval sc env a ; b <- o_truth o r ; done (HVal (VBool (negb b)))
  | EUn op a => r <- eval sc env a ; v <- read r ; w <- o_unary o op v ; done (HVal w)
  | EBin BLogAnd a b =>
      r <- eval sc env a ; x <- o_truth o r ;
      if x then r <- eval sc env b ; y <- o_truth o r ; done (HVal (VBool y)) else done (HVal (VBool false))
  | EBin BLogOr a b =>
      r <- eval sc env a ; x <- o_truth o r ;
      if x then done (HVal (VBool true)) else r <- eval sc env b ; y <- o_truth o r ; done (HVal (VBool y))
  | EBin op a b =>
      r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- o_combine o op x y ; done (HVal v)
  | EAssign a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with HLoc l => o_assign o l r | _ => fault Access end
  | ECond c a b =>
      r <- eval sc env c ; x <- o_truth o r ;
      let ta := hstatic N inst sc (erased env) a in let tb := hstatic N inst sc (erased env) b in
      let ca := hcategory N inst sc (erased env) a in let cb := hcategory N inst sc (erased env) b in
      if x then o_arm o (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (eval sc env a)
      else o_arm o (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (eval sc env b)
  | ECast u a =>
      match htyped N inst sc u with
      | Some w => r <- eval sc env a ; v <- read r ; x <- o_cast o w v ; done (HVal x)
      | None => fault Integer
      end
  | ECall (EId f targs) es =>
      if String.eqb f "std::move" then
        match es with
        | [a] => r <- eval sc env a ; done match r with HLoc l => HMove l | _ => r end
        | _ => fault Control
        end
      else if String.eqb f "std::forward" then
        match es with
        | [EId x _] =>
            match assoc x env with
            | Some (BLvalue _ l) => done (HLoc l)
            | Some (BXvalue _ l) | Some (BObj _ l) => done (HMove l)
            | _ => fault Control
            end
        | _ => fault Control
        end
      else if String.eqb f "std::make_unique" then
        match es, targs with
        | [ECall (EFunction i) es], [u] =>
            match htyped N inst sc u with
            | Some (RClass _) => rs <- args es ; v <- o_node o i rs ; done (HVal v)
            | _ => fault Construct
            end
        | _, _ => fault Control
        end
      else rs <- args es ; call_named f rs
  | ECall (EFunction i) es => rs <- args es ; call batch T i rs
  | ECall (EMethod a through c i) es =>
      object <- match a, through with
                | EThis, true => match this_spot env with Some l => done (HLoc l) | None => fault Access end
                | _, true => r <- eval sc env a ; v <- read r ; q <- pointed v ; done (HLoc (Slot q))
                | _, false => eval sc env a
                end ;
      rs <- args es ; call_member c i object rs
  | ECall (EMember a m) es => r <- eval sc env a ; rs <- args es ; method m r rs
  | ECall (EBraced _ []) [a; b] =>
      x <- eval sc env a ; y <- eval sc env b ; c <- o_order o x y ; done (HVal (VBool c))
  | _ => fault Control
  end.
(* NativeCxxHeap.hargs: a pack is passed on as it was passed. *)
Fixpoint eval_args (sc : scope) (env : benv) (es : list expr) : tprog (list hrv) :=
  match es with
  | [] => done []
  | EExpand (ECall (EId _ _) [EId x _]) :: es =>
      match assoc x env with Some (BPack rs) => rest <- eval_args sc env es ; done (splice rs rest) | _ => fault Control end
  | e :: es => r <- eval sc env e ; rest <- eval_args sc env es ; done (r :: rest)
  end.
Fixpoint eval_values (sc : scope) (env : benv) (es : list expr) : tprog (list value) :=
  match es with
  | [] => done []
  | e :: es => r <- eval sc env e ; v <- o_obtain o r ; vs <- eval_values sc env es ; done (v :: vs)
  end.

Definition init_value (sc : scope) (env : benv) (u : rty) (i : init) : tprog value :=
  match i with
  | INone => given Construct (o_fresh o u)
  | IEq e | IParen [e] | IBrace [e] => r <- eval sc env e ; o_into o u r
  | IParen [] | IBrace [] => given Construct (o_blank o u)
  | _ => fault Construct
  end.
Definition returned (kind : result_kind) (c : hcontrol) : tprog hrv :=
  match c, kind with
  | HReturn r, _ => done r
  | HNext, ByValue RUnit => done (HVal VUnit)
  | _, _ => fault Control
  end.

(* Statements: NativeCxxHeap.hstmt. k is the rest of the enclosing block. *)
Fixpoint exec_stmt (sc : scope) (kind : result_kind) (env : benv) (s : stmt) (k : benv -> tprog hcontrol)
    {struct s} : tprog hcontrol :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => exec_stmt sc kind env a (fun env => exec_stmt sc kind env b k)
  | SBlock a => then_ (exec_stmt sc kind env a (fun _ => done HNext)) (k env)
  | SExpr e => _ <- eval sc env e ; k env
  | SDecl u x i =>
      if is_reference u then fault Construct else
      match htyped N inst sc u with
      | Some w => v <- init_value sc env w i ; local v (fun l => k ((x, BObj (declared w v) l) :: env))
      | None => fault Construct
      end
  | SBind u xs e =>
      if is_reference u then fault Construct else
      r <- eval sc env e ; v <- o_obtain o r ;
      with_auto v (fun l => ls <- members_of l ;
        match bind_all xs ls env with Some env => k env | None => fault Construct end)
  | SReturn None => done (HReturn (HVal VUnit))
  | SReturn (Some e) =>
      match kind with
      | ByReference =>
          r <- eval sc env e ; match r with HLoc l | HMove l => done (HReturn (HLoc l)) | HVal _ => fault Construct end
      | ByValue w =>
          r <- match e with
               | EId x _ => match assoc x env with Some (BObj _ l) => done (HMove l) | _ => eval sc env e end
               | _ => eval sc env e
               end ;
          v <- o_into o w r ; done (HReturn (HVal v))
      end
  | SReturnList es =>
      match kind with
      | ByValue w =>
          vs <- eval_values sc env es ;
          match vs with
          | [] => v <- given Construct (o_blank o w) ; done (HReturn (HVal v))
          | _ => v <- o_initialize o w (VInit vs) ; done (HReturn (HVal v))
          end
      | ByReference => fault Construct
      end
  | SIf _ first (CExpr c) a b =>
      then_ (exec_stmt sc kind env first (fun env =>
        r <- eval sc env c ; x <- o_truth o r ;
        if x then exec_stmt sc kind env a (fun _ => done HNext)
        else exec_stmt sc kind env b (fun _ => done HNext))) (k env)
  | SWhile (CExpr c) a =>
      then_ (repeat (r <- eval sc env c ; o_truth o r)
               (exec_stmt sc kind env a (fun _ => done HNext)) (done HNext)) (k env)
  (* The variable a condition declares is made anew for every test. *)
  | SWhile (CDecl u x c) a =>
      then_ (repeat (done true)
               match htyped N inst sc u with
               | Some w =>
                   r <- eval sc env c ; v <- o_into o w r ;
                   local v (fun l => b <- o_truth o (HLoc l) ;
                     if b then exec_stmt sc kind ((x, BObj w l) :: env) a (fun _ => done HNext) else done HBreak)
               | None => fault Construct
               end (done HNext)) (k env)
  | SFor first c e a =>
      then_ (exec_stmt sc kind env first (fun env =>
        repeat (r <- eval sc env c ; o_truth o r)
          (exec_stmt sc kind env a (fun _ => done HNext))
          (_ <- eval sc env e ; done HNext))) (k env)
  | SBreak => done HBreak
  | SContinue => done HContinue
  | _ => fault Control
  end.

(* A member of a std::pair built piecewise: NativeCxxHeap.hconstruct and hinit_member. *)
Definition construct (t : rty) (rs : list hrv) : tprog value :=
  match rs with
  | [] => given Construct (o_blank o t)
  | [r] => o_element o t r
  | [r; s] =>
      match t with
      | RPair a b => x <- o_element o a r ; y <- unwinding (delete x) (o_element o b s) ; done (VPair x y)
      | _ => fault Construct
      end
  | _ => fault Construct
  end.
Definition init_member (sc : scope) (env : benv) (t : rty) (i : init) : tprog value :=
  match piecewise i, t with
  | Some (xs, ys), RPair a b =>
      rs <- eval_args sc env xs ; qs <- eval_args sc env ys ;
      x <- construct a rs ; y <- unwinding (delete x) (construct b qs) ; done (VPair x y)
  | _, _ => init_value sc env t i
  end.
(* The members in order, then k, which is the body of the constructor. *)
Fixpoint init_members {A} (sc : scope) (env : benv) (this : spot) (inits : list (string * init))
    (fields : list field) (k : tprog A) : tprog A :=
  match fields with
  | [] => k
  | f :: fields =>
      match intern N (fld_name f), htyped N inst sc (fld_type f) with
      | Some s, Some t =>
          v <- match assoc (fld_name f) inits with
               | Some i => init_member sc env t i
               | None => init_value sc [] t (fld_init f)
               end ;
          store false (member_spot this s) v ;;
          unwinding (w <- peek (member_spot this s) ; delete w) (init_members sc env this inits fields k)
      | _, _ => fault Construct
      end
  end.
(* A constructor declared `= default` without parameters: every member from
   its default member initializer, in the order of declaration
   ([class.base.init]/9). *)
Definition default_members (sc : scope) : list field -> tprog (list (sym * value)) :=
  fix members fields := match fields with
    | [] => done []
    | f :: fields =>
        match intern N (fld_name f), htyped N inst sc (fld_type f) with
        | Some s, Some w => v <- init_value sc [] w (fld_init f) ; rest <- members fields ; done ((s, v) :: rest)
        | _, _ => fault Construct
        end
    end.

(* Parameters: NativeCxxHeap.hdeclare and hbind. A reference is bound to where
   its argument lies; a prvalue it is bound to is an object of the function. *)
Definition declare {A} (sc : scope) (f : func) (u : cty) (x : string) (r : hrv) (env : benv)
    (k : benv -> tprog A) : tprog A :=
  match u with
  | TyRef _ =>
      match r with
      | HLoc l | HMove l => k ((x, BLvalue (bound N inst sc u) l) :: env)
      | HVal v => with_auto v (fun l => k ((x, BLvalue (bound N inst sc u) l) :: env))
      end
  | TyRRef _ =>
      match r with
      | HLoc l => if forwarding N f u then k ((x, BLvalue (bound N inst sc u) l) :: env) else fault Construct
      | HMove l => k ((x, BXvalue (bound N inst sc u) l) :: env)
      | HVal v => with_auto v (fun l => k ((x, BXvalue (bound N inst sc u) l) :: env))
      end
  | _ =>
      match htyped N inst sc u with
      | Some w => v <- o_into o w r ; local v (fun l => k ((x, BObj (declared w v) l) :: env))
      | None => fault Construct
      end
  end.
Fixpoint bind_params {A} (sc : scope) (f : func) (ps : list param) (args : list hrv) (env : benv)
    (k : benv -> tprog A) : tprog A :=
  match ps with
  | [] => match args with [] => k env | _ => fault Construct end
  | p :: ps =>
      if is_pack p then k ((par_name p, BPack args) :: env)
      else match args with
           | a :: args => declare sc f (par_type p) (par_name p) a env (fun env => bind_params sc f ps args env k)
           | [] => fault Construct
           end
  end.

(* A function on its arguments: NativeCxxHeap.hrun. *)
Definition run_function (f : func) (args : list hrv) : tprog hrv :=
  let sc := scope_of f in
  let guarded (m : tprog hrv) := if fn_noexcept f then quiet m else m in
  match fn_body f, hkind N inst sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := bind_params sc f (fn_params f) args env (fun env =>
        c <- exec_stmt sc kind env body (fun _ => done HNext) ; returned kind c) in
      guarded
        (if String.eqb (fn_name f) (fn_class f ++ "::constructor") then
           match intern N (fn_class f) with
           | Some c =>
               let fields := fields_of_class N (fn_class f) in
               with_auto (VObj c (map (fun x => (match intern N (fld_name x) with Some s => s | None => 1%positive end,
                                                 VMoved)) fields))
                 (fun this => bind_params sc f (fn_params f) args [("this", BLvalue RAny this)] (fun env =>
                    init_members sc env this (fn_inits f) fields
                      (c <- exec_stmt sc (ByValue RUnit) env body (fun _ => done HNext) ;
                       _ <- returned (ByValue RUnit) c ;
                       v <- peek this ; done (HVal v))))
           | None => fault Control
           end
         else if String.eqb (fn_class f) "" || fn_static f then run [] args
         else match args with
              | this :: args => located this (fun l => run [("this", BLvalue RAny l)] args)
              | [] => fault Control
              end)
  | None, _ =>
      if defaulted_constructor f then
        match fn_params f, args, intern N (fn_class f) with
        | [], [], Some c =>
            guarded (fs <- default_members sc (fields_of_class N (fn_class f)) ; done (HVal (VObj c fs)))
        | _, _, _ => fault Control
        end
      else if String.eqb (fn_name f) iterator_equality then
        match args with
        | [a; b] => x <- read a ; y <- read b ; v <- o_combine o BEq x y ; done (HVal v)
        | _ => fault Control
        end
      else fault Control
  | _, _ => fault Control
  end.
End Program.

(* The functions of the header among the functions of a program. *)
Definition table_text : string := "kernel/include/cppl/kernel/ordered_table.hpp".
Definition member_function (functions : list (positive * func)) (i : positive) : option func :=
  match table_lookup i functions with
  | Some f => if String.eqb (fn_file f) table_text then Some f else None
  | None => None
  end.
Definition member_body (N : names) (functions : list (positive * func)) (o : bool -> instance -> ops)
    (batch : bool) (T : instance) (i : positive) (args : list hrv) : tprog hrv :=
  match member_function functions i with
  | Some f => run_function N batch T (o batch T) f args
  | None => fault Control
  end.
(* What a call runs. The command ends the frame of its caller with the result. *)
Definition entered (N : names) (functions : list (positive * func)) (o : bool -> instance -> ops)
    : bool -> instance -> positive -> list hrv -> tcommand :=
  fun batch T i args => member_body N functions o batch T i args TReturn.

(* ------------------------------------------------------------------------ *)
(* The kernel. *)
Definition shape_of (N : names) (functions : list (positive * func)) : option shape :=
  match intern N "detail::OrderedTable", intern N "root_",
        find (fun x => String.eqb (fn_file (snd x)) table_text
                       && String.eqb (fn_name (snd x)) "detail::OrderedTable::constructor"
                       && Nat.eqb (List.length (fn_params (snd x))) 1) functions with
  | Some c, Some r, Some x => Some (Shape c r (fst x))
  | _, _, _ => None
  end.
Definition kernel_shape : shape := Eval vm_compute in
  match shape_of kernel_names kernel_functions with
  | Some F => F
  | None => Shape 1%positive 1%positive 1%positive
  end.
Lemma kernel_shape_found : shape_of kernel_names kernel_functions = Some kernel_shape.
Proof. vm_compute. reflexivity. Qed.
Definition kernel_ops : bool -> instance -> ops := real_ops kernel_layout kernel_shape.
Definition kernel_table : bool -> instance -> positive -> list hrv -> tcommand :=
  entered kernel_names kernel_functions kernel_ops.

(* The functions of the header, with their numbers. *)
Definition kernel_members : list (positive * string) := Eval vm_compute in
  map (fun f => (fst f, fn_name (snd f)))
    (filter (fun f => String.eqb (fn_file (snd f)) table_text) kernel_functions).
