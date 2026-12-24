(* What the special members of Box, Acceptance and Context and the move
   assignment of OrderedTable do on NativeUnrTableMachine: the parsed and
   elaborated trees of box.hpp, check.hpp, context.hpp and ordered_table.hpp,
   taken from the function table of the program, turned into commands form by
   form, as NativeUnrTableSource does it for the other members of a table. A
   form these members do not use has no rule and is a Fault.

   `kernel_special` is the `enter` of the machine: a special member runs as it
   is read here, any other function as NativeUnrTableSource.kernel_table runs
   it.

   Which special members a class writes itself is read off the program too
   (`written_of`): a constructor or an assignment operator from `const C&` or
   `C&&` and an operator== with a body. What a class defaults or leaves out is
   the implicit member (NativeUnrSpecialLibrary). *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource.
From CppL Require Import NativeUnrSpecialLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Definition table_name : string := "detail::OrderedTable".

Section Program.
Variable N : names.
Variable W : sym -> written.
Variable F : shape.
Variable G : positive.            (* the move assignment OrderedTable writes *)
Variable layout : sym -> option (list (sym * rty * option value)).
Variable batch : bool.            (* a copy is in progress *)
Variable T : instance.
Let inst : list (string * rty) := [("T", i_key T)].

(* A new object of type t from an expression. *)
Definition into (t : rty) (r : hrv) : tprog value :=
  v <- obtain W F batch r ; given Construct (coerce layout conversion_depth t v).
(* The members of library types these texts call. *)
Definition library_member (m : string) (r : hrv) : tprog hrv :=
  if String.eqb m "get" then get r
  else match r with
  | HLoc l =>
      v <- load l ;
      match v with
      | VVec t _ => if String.eqb m "clear" then store true l (VVec t []) ;; delete v ;; done (HVal VUnit) else fault Library
      | VShared _ => if String.eqb m "reset" then store false l (VShared None) ;; done (HVal VUnit) else fault Library
      | _ => fault Library
      end
  | _ => fault Library
  end.

(* The member s of the object at l. A member function of the table that the
   library calls runs on the table where it lies in a value. *)
Definition member_at (sc : scope) (l : spot) (s : sym) : spot :=
  if String.eqb (sc_class sc) table_name && Pos.eqb s (root_field F) then root_spot l else member_spot l s.
Definition name (sc : scope) (env : benv) (x : string) : tprog hrv :=
  match assoc x env with
  | Some (BObj _ l) | Some (BLvalue _ l) | Some (BXvalue _ l) => done (HLoc l)
  | Some (BPack _) => fault Access
  | None => match field_type N sc x, intern N x, this_spot env with
            | Some _, Some s, Some l => done (HLoc (member_at sc l s))
            | _, _, _ => fault Access
            end
  end.
Definition select (sc : scope) (f : string) (r : hrv) : tprog hrv :=
  match intern N f, r with
  | Some s, HLoc l => done (HLoc (member_at sc l s))
  | Some s, HMove l => done (HMove (member_at sc l s))
  | _, _ => fault Access
  end.

Fixpoint eval (sc : scope) (env : benv) (e : expr) {struct e} : tprog hrv :=
  let args := fix args (es : list expr) : tprog (list hrv) := match es with
    | [] => done []
    | e :: es => r <- eval sc env e ; rest <- args es ; done (r :: rest) end in
  let values := fix values (es : list expr) : tprog (list value) := match es with
    | [] => done []
    | e :: es => r <- eval sc env e ; v <- obtain W F batch r ; vs <- values es ; done (v :: vs) end in
  match e with
  | EBool b => done (HVal (VBool b))
  | EId x _ => name sc env x
  | EMember a f => r <- eval sc env a ; select sc f r
  | EUn UDeref EThis => match this_spot env with Some l => done (HLoc l) | None => fault Access end
  | EUn UDeref a => r <- eval sc env a ; dereference r
  | EUn UNot a => r <- eval sc env a ; b <- truth r ; done (HVal (VBool (negb b)))
  | EBin BNe EThis (EUn UAddr a) =>
      r <- eval sc env a ;
      match this_spot env, r with
      | Some l, HLoc m => _ <- peek l ; _ <- peek m ; done (HVal (VBool (negb (same_spot l m))))
      | _, _ => fault Access
      end
  | EBin BEq a b =>
      r <- eval sc env a ; s <- eval sc env b ; x <- read r ; y <- read s ;
      c <- compare W x y ; done (HVal (VBool c))
  | EAssign a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with HLoc l => assign_to W G layout l r | _ => fault Access end
  | EBraced u es =>
      match htyped N inst sc u with
      | Some t => vs <- values es ; v <- given Construct (coerce layout conversion_depth t (VInit vs)) ; done (HVal v)
      | None => fault Construct
      end
  | ECall (EId f _) [a] =>
      r <- eval sc env a ;
      if String.eqb f "std::move" then done match r with HLoc l => HMove l | _ => r end
      else if String.eqb f "std::addressof" then address r
      else if String.eqb f "std::make_unique" then v <- make_unique W F batch r ; done (HVal v)
      else fault Library
  | ECall (EFunction i) es => rs <- args es ; call batch of_any i rs
  | ECall (EMethod a through c i) es =>
      object <- match a, through with
                | EThis, true => match this_spot env with Some l => done (HLoc l) | None => fault Access end
                | _, true => fault Access
                | _, false => eval sc env a
                end ;
      rs <- args es ;
      v <- match object with HVal v => done v | HLoc l | HMove l => peek l end ;
      match v with
      | VObj d _ => if same_class c d then call batch of_any i (object :: rs) else fault Access
      | _ => fault Access
      end
  | ECall (EMember a m) [] => r <- eval sc env a ; library_member m r
  | _ => fault Control
  end.

(* k is the rest of the enclosing block. *)
Fixpoint exec_stmt (sc : scope) (kind : result_kind) (env : benv) (s : stmt) (k : benv -> tprog hcontrol)
    {struct s} : tprog hcontrol :=
  match s with
  | SSkip => k env
  | SSeq a b => exec_stmt sc kind env a (fun env => exec_stmt sc kind env b k)
  | SBlock a => then_ (exec_stmt sc kind env a (fun _ => done HNext)) (k env)
  | SExpr e => _ <- eval sc env e ; k env
  | SDecl u x (IEq e) =>
      match htyped N inst sc u with
      | Some t => if is_reference u then fault Construct else
                  r <- eval sc env e ; v <- into t r ; scoped v (fun l => k ((x, BObj (declared t v) l) :: env))
      | None => fault Construct
      end
  | SReturn None => done (HReturn (HVal VUnit))
  | SReturn (Some e) =>
      r <- eval sc env e ;
      match kind with
      | ByReference => match r with HLoc l | HMove l => done (HReturn (HLoc l)) | HVal _ => fault Construct end
      | ByValue t => v <- into t r ; done (HReturn (HVal v))
      end
  | SIf _ SSkip (CExpr c) a b =>
      then_ (r <- eval sc env c ; x <- truth r ;
             if x then exec_stmt sc kind env a (fun _ => done HNext)
             else exec_stmt sc kind env b (fun _ => done HNext)) (k env)
  | SThrow (Some (EBraced (TyName c _) [])) => throw (exception_named c)
  | _ => fault Control
  end.
Definition finished (kind : result_kind) (c : hcontrol) : tprog hrv :=
  match c, kind with
  | HReturn r, _ => done r
  | HNext, ByValue RUnit => done (HVal VUnit)
  | _, _ => fault Control
  end.

(* A reference is bound to where its argument lies, or to a temporary of the call. *)
Definition bind {A} (sc : scope) (p : param) (r : hrv) (env : benv) (k : benv -> tprog A) : tprog A :=
  let t := bound N inst sc (par_type p) in
  match par_type p, r with
  | TyRef _, (HLoc l | HMove l) => k ((par_name p, BLvalue t l) :: env)
  | TyRef _, HVal v => with_auto v (fun l => k ((par_name p, BLvalue t l) :: env))
  | TyRRef _, HMove l => k ((par_name p, BXvalue t l) :: env)
  | TyRRef _, HVal v => with_auto v (fun l => k ((par_name p, BXvalue t l) :: env))
  | TyRRef _, HLoc _ => fault Construct
  | u, _ => match htyped N inst sc u with
            | Some t => v <- into t r ; scoped v (fun l => k ((par_name p, BObj (declared t v) l) :: env))
            | None => fault Construct
            end
  end.
Fixpoint bind_params {A} (sc : scope) (ps : list param) (rs : list hrv) (env : benv) (k : benv -> tprog A) : tprog A :=
  match ps, rs with
  | [], [] => k env
  | p :: ps, r :: rs => bind sc p r env (fun env => bind_params sc ps rs env k)
  | _, _ => fault Construct
  end.
(* The members in the order of declaration, then the body; what was made ends where it throws. *)
Fixpoint init_members {A} (sc : scope) (env : benv) (this : spot) (inits : list (string * init))
    (fields : list field) (k : tprog A) : tprog A :=
  match fields with
  | [] => k
  | f :: fields =>
      match intern N (fld_name f), htyped N inst sc (fld_type f), assoc (fld_name f) inits with
      | Some s, Some t, Some (IParen [e]) =>
          r <- eval sc env e ; v <- into t r ; store false (member_spot this s) v ;;
          unwinding (w <- peek (member_spot this s) ; delete w) (init_members sc env this inits fields k)
      | _, _, _ => fault Construct
      end
  end.

Definition run_function (f : func) (args : list hrv) : tprog hrv :=
  let sc := scope_of f in
  let guarded (m : tprog hrv) := if fn_noexcept f then quiet m else m in
  match fn_body f, hkind N inst sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := bind_params sc (fn_params f) args env (fun env =>
        c <- exec_stmt sc kind env body (fun _ => done HNext) ; finished kind c) in
      guarded
        (if String.eqb (fn_name f) (fn_class f ++ "::constructor") then
           match intern N (fn_class f) with
           | Some c =>
               let fields := fields_of_class N (fn_class f) in
               with_auto (VObj c (map (fun x => (match intern N (fld_name x) with Some s => s | None => 1%positive end,
                                                 VMoved)) fields))
                 (fun this => bind_params sc (fn_params f) args [("this", BLvalue RAny this)] (fun env =>
                    init_members sc env this (fn_inits f) fields
                      (c <- exec_stmt sc (ByValue RUnit) env body (fun _ => done HNext) ;
                       _ <- finished (ByValue RUnit) c ; v <- peek this ; done (HVal v))))
           | None => fault Control
           end
         else if String.eqb (fn_class f) "" || fn_static f then run [] args
         else match args with
              | (HLoc l | HMove l) :: args => run [("this", BLvalue RAny l)] args
              | HVal v :: args => with_auto v (fun l => run [("this", BLvalue RAny l)] args)
              | [] => fault Control
              end)
  (* A constructor declared `= default` that copies or moves. *)
  | None, _ =>
      if defaulted_constructor f then
        match args with [r] => guarded (v <- obtain W F batch r ; done (HVal v)) | _ => fault Control end
      else fault Control
  | _, _ => fault Control
  end.
End Program.

(* ------------------------------------------------------------------------ *)
(* What the classes of a program write themselves. *)
Definition written_of (functions : list (positive * func)) (c : string) : written :=
  let writes (name : string) (t : cty) := option_map fst (find (fun f =>
    String.eqb (fn_name (snd f)) name && match fn_body (snd f), fn_params (snd f) with
      | Some _, [p] => same_type (par_type p) t | _, _ => false end) functions) in
  let copied := TyRef (TyConst (TyName c [])) in let moved := TyRRef (TyName c []) in
  let constructor := (c ++ "::constructor")%string in let assignment := (c ++ "::operator=")%string in
  Written (writes constructor copied) (writes constructor moved) (writes assignment copied) (writes assignment moved)
    (option_map fst (find (fun f => String.eqb (fn_name (snd f)) (c ++ "::operator==") &&
       match fn_body (snd f) with Some _ => true | None => false end) functions)).
Definition writes_some (w : written) : bool :=
  match w with Written None None None None None => false | _ => true end.
Definition written_table (N : names) (P : program) (functions : list (positive * func)) : list (sym * written) :=
  flat_map (fun c => match intern N (cls_name c) with
    | Some s => let w := written_of functions (cls_name c) in if writes_some w then [(s, w)] else []
    | None => [] end) (prg_classes P).
(* The move assignment that the class template OrderedTable writes. *)
Definition assigns_table (f : func) : bool :=
  String.eqb (fn_name f) (table_name ++ "::operator=") &&
  match fn_body f, fn_params f with
  | Some _, [p] => match par_type p with TyRRef _ => true | _ => false end
  | _, _ => false end.

(* The kernel. *)
Definition kernel_written_table : list (sym * written) := Eval vm_compute in
  written_table kernel_names kernel_program kernel_functions.
Lemma kernel_written_table_is : kernel_written_table = written_table kernel_names kernel_program kernel_functions.
Proof. vm_compute. reflexivity. Qed.
Definition kernel_written (c : sym) : written :=
  match table_lookup c kernel_written_table with Some w => w | None => writes_nothing end.
Definition kernel_table_assignment : positive := Eval vm_compute in
  match find (fun f => assigns_table (snd f)) kernel_functions with Some f => fst f | None => 1%positive end.
Lemma kernel_table_assignment_is :
  option_map fst (find (fun f => assigns_table (snd f)) kernel_functions) = Some kernel_table_assignment.
Proof. vm_compute. reflexivity. Qed.

(* The functions read here: the members of the three classes, Box's friend and
   the move assignment of the table. *)
Definition special_function (f : func) : bool :=
  member_of (fn_class f) ["Box"; "Acceptance"; "Context"] || String.eqb (fn_name f) "Box::operator==" || assigns_table f.
Definition is_special (i : positive) : bool :=
  match table_lookup i kernel_functions with Some f => special_function f | None => false end.
Definition special_body (batch : bool) (T : instance) (i : positive) (args : list hrv) : tprog hrv :=
  match table_lookup i kernel_functions with
  | Some f => if special_function f
              then run_function kernel_names kernel_written kernel_shape kernel_table_assignment kernel_layout batch T f args
              else fault Control
  | None => fault Control
  end.
Definition kernel_special (batch : bool) (T : instance) (i : positive) (args : list hrv) : tcommand :=
  if is_special i then special_body batch T i args TReturn else kernel_table batch T i args.

(* The programs of NativeUnrSpecialLibrary for the kernel. *)
Definition kclone := clone kernel_written kernel_shape.
Definition kcopy := copy kernel_written kernel_shape.
Definition ktake := take kernel_written.
Definition kgive := give kernel_written kernel_table_assignment kernel_layout.
Definition kassign := assign_to kernel_written kernel_table_assignment kernel_layout.
Definition kcompare := compare kernel_written.
