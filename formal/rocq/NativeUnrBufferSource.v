(* What the member functions of FrameBuffer do on NativeUnrBufferMachine: the
   parsed and elaborated trees of frame_buffer.hpp, taken from the function
   table of a program (for the kernel: NativeKernelProgram.kernel_functions,
   computed from the captured bytes), turned into commands form by form. The
   rules are those NativeCxxHeap.heval, hstmt and hrun give the same forms; a
   form frame_buffer.hpp does not use has no rule and is a Fault.

   Place under the M7 theorem: `kernel_buffer` is the `enter` of the buffer
   machine for the kernel, the counterpart of NativeUnrHost.entered for the
   functions NativeKernelProgram.at_heap_level keeps from the client program.
   `member_call` is what a call of client code on a buffer runs in their place
   of NativeUnrLibrary.call_method, and `kernel_uses` computes from the kernel
   text which member functions client code reaches.

   The decisions a compiler makes on the text (names, types, value categories,
   the instance of the template) are computed when a function is entered, by
   the functions NativeCxxHeap uses. What happens when the program runs is a
   program of NativeUnrBufferLibrary, reached through the record `ops`, so that
   the text of a function can be normalized to its sequence of operations
   without unfolding them (`code_*` in NativeUnrBufferContracts). *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope bprog_scope.

(* The operations of a running member function. *)
Record ops := Ops {
  o_into : rty -> hrv -> bprog value;                 (* an object of the function from an expression *)
  o_truth : hrv -> bprog bool;
  o_combine : binop -> value -> value -> bprog value;
  o_compound : binop -> spot -> hrv -> bprog hrv;     (* ++x, --x *)
  o_assign : spot -> hrv -> bprog hrv;
  o_cast : rty -> value -> bprog value;
  o_limit : rty -> bprog value;                       (* std::numeric_limits<T>::max() *)
  o_less : value -> value -> bprog value;             (* std::cmp_less *)
  o_arm : arm_rule -> arm_copy -> bprog hrv -> bprog hrv;
  o_element : hrv -> hrv -> bprog hrv;                (* p[i] *)
  o_construct : value -> hrv -> bprog value;          (* std::construct_at *)
  o_destroy : value -> bprog unit;                    (* std::destroy_at *)
  o_allocate : rty -> value -> bprog value;           (* std::allocator<T>::allocate *)
  o_deallocate : value -> value -> bprog unit;
  o_span : value -> value -> bprog value;             (* std::span{p, n} *)
  o_fresh : rty -> option value;
  o_blank : rty -> option value }.
Definition real_ops (layout : sym -> option (list (sym * rty * option value))) : ops := {|
  o_into := into_own layout; o_truth := truth; o_combine := combine; o_compound := compound layout;
  o_assign := assign_to layout; o_cast := cast; o_limit := limit_max; o_less := cmp_less;
  o_arm := take_arm; o_element := element; o_construct := construct_at layout;
  o_destroy := destroy_at; o_allocate := storage; o_deallocate := deallocate; o_span := span_of;
  o_fresh := fresh layout 8; o_blank := blank layout 8 |}.

(* What a name stands for in a running member function. *)
Inductive binding : Type :=
| BObj (t : rty) (l : spot)        (* an object of this scope *)
| BLvalue (t : rty) (l : spot)     (* a reference bound to an lvalue *)
| BXvalue (t : rty) (l : spot).    (* a reference bound to an rvalue *)
Definition benv := list (string * binding).
(* The names as NativeCxxHeap sees them, for what is decided on the text. *)
Fixpoint spot_place (l : spot) : place := match l with Auto p | Slot p | Raw p => p | Seen l => spot_place l end.
Definition erased (env : benv) : henv :=
  map (fun x => (fst x, match snd x with
                        | BObj t l => HObj t (spot_place l)
                        | BLvalue t l => HLvalue t (spot_place l)
                        | BXvalue t l => HXvalue t (spot_place l)
                        end)) env.
Fixpoint member_spot (l : spot) (s : sym) : spot :=
  match l with
  | Auto p => Auto (member p s) | Slot p => Slot (member p s) | Raw p => Raw (member p s)
  | Seen l => Seen (member_spot l s)
  end.
Definition this_spot (env : benv) : option spot :=
  match assoc "this" env with Some (BLvalue _ l) => Some l | _ => None end.

Section Program.
Variable N : names.
Variable E : platform.
Variable t : rty.                 (* the element type: the instance FrameBuffer<T> *)
Variable o : ops.
Let inst : list (string * rty) := [("T", t)].

Definition name (sc : scope) (env : benv) (x : string) : bprog hrv :=
  match assoc x env with
  | Some (BObj _ l) | Some (BLvalue _ l) | Some (BXvalue _ l) => done (HLoc l)
  | None =>
      match field_type N sc x, intern N x, this_spot env with
      | Some _, Some s, Some l => done (HLoc (member_spot l s))
      | _, _, _ => fault Access
      end
  end.
(* A member function of the object's own class, by its number. *)
Definition call_member (c i : positive) (l : spot) (rs : list hrv) : bprog hrv :=
  v <- peek l ;
  match v with
  | VObj d _ => if Pos.eqb c d then call t i (HLoc l :: rs) else fault Access
  | _ => fault Access
  end.
(* The library functions the header calls. *)
Definition call_named (sc : scope) (f : string) (targs : list cty) (rs : list hrv) : bprog hrv :=
  if String.eqb f "std::construct_at" then
    match rs with [a; b] => p <- read a ; v <- o_construct o p b ; done (HVal v) | _ => fault Library end
  else if String.eqb f "std::destroy_at" then
    match rs with [a] => p <- read a ; o_destroy o p ;; done (HVal VUnit) | _ => fault Library end
  else if String.eqb f "std::numeric_limits::max" then
    match targs, rs with
    | [u], [] => match htyped N inst sc u with Some w => v <- o_limit o w ; done (HVal v) | None => fault Library end
    | _, _ => fault Library
    end
  else if String.eqb f "std::cmp_less" then
    match rs with [a; b] => x <- read a ; y <- read b ; v <- o_less o x y ; done (HVal v) | _ => fault Library end
  else fault Library.
Definition allocator (sc : scope) (u : cty) (m : string) (rs : list hrv) : bprog hrv :=
  match htyped N inst sc u with
  | Some w =>
      if String.eqb m "allocate" then
        match rs with [n] => k <- read n ; v <- o_allocate o w k ; done (HVal v) | _ => fault Library end
      else if String.eqb m "deallocate" then
        match rs with [p; n] => x <- read p ; k <- read n ; o_deallocate o x k ;; done (HVal VUnit) | _ => fault Library end
      else fault Library
  | None => fault Library
  end.

(* Expressions: NativeCxxHeap.heval. sizeof is the platform's size of the type
   named. `this` occurs only as the object of a call of a member function. *)
Fixpoint eval (sc : scope) (env : benv) (e : expr) {struct e} : bprog hrv :=
  let args := fix args (es : list expr) : bprog (list hrv) :=
    match es with [] => done [] | e :: es => r <- eval sc env e ; rest <- args es ; done (r :: rest) end in
  match e with
  | EInt z s => v <- given Integer (literal_value z s) ; done (HVal v)
  | EBool b => done (HVal (VBool b))
  | ENull => done (HVal (VPtr None))
  | EId x targs =>
      if String.eqb x "sizeof" then
        match targs with
        | [u] => match htyped N inst sc u with
                 | Some w => done (HVal (VInt (KU 64) (object_size E w))) | None => fault Control end
        | _ => fault Control
        end
      else name sc env x
  | EIndex a i => r <- eval sc env a ; j <- eval sc env i ; o_element o r j
  | EUn UPreInc a => r <- eval sc env a ;
      match r with HLoc l => o_compound o BAdd l (HVal (VInt (KI 32) 1)) | _ => fault Access end
  | EUn UPreDec a => r <- eval sc env a ;
      match r with HLoc l => o_compound o BSub l (HVal (VInt (KI 32) 1)) | _ => fault Access end
  | EBin (BLogAnd | BLogOr) _ _ => fault Control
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
            | None => fault Control
            end
        | _ => fault Control
        end
      else rs <- args es ; call_named sc f targs rs
  | ECall (EFunction i) es => rs <- args es ; call t i rs
  | ECall (EMethod EThis true c i) es =>
      match this_spot env with Some l => rs <- args es ; call_member c i l rs | None => fault Access end
  | ECall (EMember (EId x _) m) es =>
      match assoc x env, allocator_of (field_type N sc x) with
      | None, Some u => rs <- args es ; allocator sc u m rs
      | _, _ => fault Control
      end
  | _ => fault Control
  end.

(* An object of the function; none is a std::unique_ptr. *)
Definition local {A} (v : value) (k : spot -> bprog A) : bprog A :=
  match v with VUniq _ => fault Construct | _ => with_auto v k end.
Definition init_value (sc : scope) (env : benv) (u : rty) (i : init) : bprog value :=
  match i with
  | INone => given Construct (o_fresh o u)
  | IEq e | IParen [e] | IBrace [e] => r <- eval sc env e ; o_into o u r
  | IParen [] | IBrace [] => given Construct (o_blank o u)
  | _ => fault Construct
  end.
Definition returned (kind : result_kind) (c : hcontrol) : bprog hrv :=
  match c, kind with
  | HReturn r, _ => done r
  | HNext, ByValue RUnit => done (HVal VUnit)
  | _, _ => fault Control
  end.

(* Statements: NativeCxxHeap.hstmt. k is the rest of the enclosing block. *)
Fixpoint exec_stmt (sc : scope) (kind : result_kind) (current : option exception_kind) (env : benv)
    (s : stmt) (k : benv -> bprog hcontrol) {struct s} : bprog hcontrol :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => exec_stmt sc kind current env a (fun env => exec_stmt sc kind current env b k)
  | SBlock a => then_ (exec_stmt sc kind current env a (fun _ => done HNext)) (k env)
  | SExpr e => _ <- eval sc env e ; k env
  | SDecl u x i =>
      if is_reference u then fault Construct else
      match htyped N inst sc u with
      | Some w => v <- init_value sc env w i ; local v (fun l => k ((x, BObj (declared w v) l) :: env))
      | None => fault Construct
      end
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
  | SReturnList [a; b] =>
      match kind with
      | ByValue RSpan =>
          r <- eval sc env a ; p <- read r ; r <- eval sc env b ; n <- read r ;
          v <- o_span o p n ; done (HReturn (HVal v))
      | _ => fault Construct
      end
  | SIf _ first (CExpr c) a b =>
      then_ (exec_stmt sc kind current env first (fun env =>
        r <- eval sc env c ; x <- o_truth o r ;
        if x then exec_stmt sc kind current env a (fun _ => done HNext)
        else exec_stmt sc kind current env b (fun _ => done HNext))) (k env)
  | SWhile (CExpr c) a =>
      then_ (repeat (r <- eval sc env c ; o_truth o r)
               (exec_stmt sc kind current env a (fun _ => done HNext)) (done HNext)) (k env)
  | SFor first c e a =>
      then_ (exec_stmt sc kind current env first (fun env =>
        repeat (r <- eval sc env c ; o_truth o r)
          (exec_stmt sc kind current env a (fun _ => done HNext))
          (_ <- eval sc env e ; done HNext))) (k env)
  | SBreak => done HBreak
  | SContinue => done HContinue
  | SThrow None => match current with Some ex => throw ex | None => fault Control end
  | SThrow (Some (EBraced (TyName c _) [])) => throw (exception_named c)
  | STry a handlers =>
      then_ (catching (exec_stmt sc kind current env a (fun _ => done HNext))
        (fun ex => (fix go hs := match hs with
           | [] => None
           | (u, h) :: hs => if catches u ex
                             then Some (exec_stmt sc kind (Some ex) env h (fun _ => done HNext)) else go hs
           end) handlers)) (k env)
  | _ => fault Control
  end.

(* Parameters: NativeCxxHeap.hdeclare and hbind. A reference is bound to where
   its argument lies; a prvalue it is bound to is an object of the function. *)
Definition declare {A} (sc : scope) (f : func) (u : cty) (x : string) (r : hrv) (env : benv)
    (k : benv -> bprog A) : bprog A :=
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
    (k : benv -> bprog A) : bprog A :=
  match ps, args with
  | [], [] => k env
  | p :: ps, a :: args => declare sc f (par_type p) (par_name p) a env (fun env => bind_params sc f ps args env k)
  | _, _ => fault Construct
  end.

(* A constructor declared `= default` without parameters: every member from
   its default member initializer, in the order of declaration
   ([class.base.init]/9). The allocator has no initializer and no state; its
   value names the element type (NativeUnrBufferMachine.allocator_value). *)
Definition default_members (sc : scope) : list field -> bprog (list (sym * value)) :=
  fix members fields := match fields with
    | [] => done []
    | f :: fields =>
        match intern N (fld_name f) with
        | Some s =>
            v <- match allocator_of (Some (fld_type f)) with
                 | Some u => match htyped N inst sc u with
                             | Some w => done (allocator_value w) | None => fault Construct end
                 | None => match htyped N inst sc (fld_type f) with
                           | Some w => init_value sc [] w (fld_init f) | None => fault Construct end
                 end ;
            rest <- members fields ; done ((s, v) :: rest)
        | None => fault Construct
        end
    end.

(* A function on its arguments: NativeCxxHeap.hrun. *)
Definition run_function (f : func) (args : list hrv) : bprog hrv :=
  let sc := scope_of f in
  let guarded (m : bprog hrv) := if fn_noexcept f then quiet m else m in
  match fn_body f, hkind N inst sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := bind_params sc f (fn_params f) args env (fun env =>
        c <- exec_stmt sc kind None env body (fun _ => done HNext) ; returned kind c) in
      guarded (if String.eqb (fn_class f) "" || fn_static f then run [] args
               else match args with
                    | HLoc l :: args => run [("this", BLvalue RAny l)] args
                    | _ => fault Control
                    end)
  | None, _ =>
      if defaulted_constructor f then
        match fn_params f, args, intern N (fn_class f) with
        | [], [], Some c =>
            guarded (fs <- default_members sc (fields_of_class N (fn_class f)) ; done (HVal (VObj c fs)))
        | _, _, _ => fault Control
        end
      else fault Control
  | _, _ => fault Control
  end.
End Program.

(* The member functions of the buffer among the functions of a program. *)
Definition buffer_class : string := "FrameBuffer".
Definition member_function (functions : list (positive * func)) (i : positive) : option func :=
  match table_lookup i functions with
  | Some f => if String.eqb (fn_class f) buffer_class then Some f else None
  | None => None
  end.
Definition member_body (N : names) (E : platform) (functions : list (positive * func)) (o : ops)
    (t : rty) (i : positive) (args : list hrv) : bprog hrv :=
  match member_function functions i with
  | Some f => run_function N E t o f args
  | None => fault Control
  end.
(* What a call runs. The command ends the frame of its caller with the result. *)
Definition entered (N : names) (E : platform) (functions : list (positive * func)) (o : ops)
    : rty -> positive -> list hrv -> bcommand :=
  fun t i args => member_body N E functions o t i args BReturn.

(* The parts of a header, by the names the class gives them. *)
Definition anatomy_of (N : names) : option anatomy :=
  match intern N buffer_class, intern N "allocator_", intern N "data_", intern N "size_", intern N "capacity_" with
  | Some c, Some a, Some d, Some s, Some k => Some (Anatomy c a d s k)
  | _, _, _, _, _ => None
  end.

(* A call of client code on the buffer at p. The element type is the one the
   header names. The three flags say what the library sequence does in the
   operation's place, and the call makes those accesses as accesses client
   code sees (`Seen`), in the same order:
   - `seen`: the operation reads the sequence first (every operation of
     NativeUnrLibrary.call_method on a sequence does; the end of the object's
     lifetime does not);
   - `asks`: it then asks for storage at the client's clock (append and
     MReserve). The member function names its own questions by that clock,
     which moves once;
   - `structural`: it ends by replacing the sequence, a structural change of
     the object that ends every reference and span client code holds into it.
   The member function itself runs on the object as it lies in its cell, and
   none of its own accesses is marked. *)
Definition renew (p : place) : bprog unit := v <- peek (Raw p) ; store true (Seen (Raw p)) v.
Definition member_call (F : anatomy) (i : positive) (seen asks structural : bool) (p : place) (args : list hrv)
    : bprog hrv :=
  v <- (if seen then load (Seen (Raw p)) else peek (Raw p)) ;
  match header_parts F v with
  | Some (t, _, _) =>
      (if asks then start p else done tt) ;;
      r <- call t i (HLoc (Raw p) :: args) ;
      (if structural then renew p else done tt) ;; done r
  | None => fault Library
  end.

(* ------------------------------------------------------------------------ *)
(* The kernel. *)
Definition kernel_ops : ops := real_ops kernel_layout.
Definition kernel_buffer (E : platform) : rty -> positive -> list hrv -> bcommand :=
  entered kernel_names E kernel_functions kernel_ops.
Definition kernel_anatomy : anatomy := Eval vm_compute in
  match anatomy_of kernel_names with
  | Some F => F
  | None => Anatomy 1%positive 1%positive 1%positive 1%positive 1%positive
  end.
Lemma kernel_anatomy_found : anatomy_of kernel_names = Some kernel_anatomy.
Proof. vm_compute. reflexivity. Qed.

(* The member functions of the class, with their numbers. *)
Definition kernel_members : list (positive * string) := Eval vm_compute in
  map (fun f => (fst f, fn_name (snd f)))
    (filter (fun f => String.eqb (fn_class (snd f)) buffer_class && NativeCxxSemantics.defined (snd f)
                      || defaulted_constructor (snd f) && String.eqb (fn_class (snd f)) buffer_class
                         && Nat.eqb (List.length (fn_params (snd f))) 0) kernel_functions).

(* Which of them client code reaches. In the elaborated program a buffer is an
   object of a function whose type names the class: a parameter or a local.
   Every occurrence of its name is one of: the object of a member call, the
   object of a subscript, an argument of a function of the program (bound to a
   reference to the buffer, or to a std::span through the conversion
   function), or something else, which would be listed as `UOther`. *)
Inductive use : Type :=
| UDeclared                         (* the default constructor and, at the end of its scope, the destructor *)
| UMethod (m : string)
| UIndex
| UArgument (callee : positive) (position : nat)
| UOther.
Fixpoint names_buffer (u : cty) : bool :=
  match u with
  | TyName n _ => String.eqb n buffer_class
  | TyConst u | TyRef u | TyRRef u | TyPtr u | TyPack u => names_buffer u
  | _ => false
  end.
Section Uses.
Variable buffer : string -> bool.
Definition is_buffer (e : expr) : bool := match e with EId x _ => buffer x | _ => false end.
Fixpoint expr_uses (e : expr) {struct e} : list use :=
  let all := fix all (es : list expr) : list use :=
    match es with [] => [] | e :: es => expr_uses e ++ all es end in
  let arguments := fix arguments (i : positive) (j : nat) (es : list expr) : list use :=
    match es with
    | [] => []
    | e :: es => (if is_buffer e then [UArgument i j] else expr_uses e) ++ arguments i (S j) es
    end in
  match e with
  | EId x _ => if buffer x then [UOther] else []
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a => expr_uses a
  | EIndex a i => (if is_buffer a then [UIndex] else expr_uses a) ++ expr_uses i
  | ECall (EMember a m) es => (if is_buffer a then [UMethod m] else expr_uses a) ++ all es
  | ECall (EFunction i) es => arguments i 0 es
  | ECall (EMethod a _ _ i) es => expr_uses a ++ arguments i 1 es
  | ECall f es => expr_uses f ++ all es
  | EBraced _ es | EList es => all es
  | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_uses a ++ expr_uses b
  | ECond c a b => expr_uses c ++ expr_uses a ++ expr_uses b
  | ELambda _ _ _ body => stmt_uses body
  | _ => []
  end
with stmt_uses (s : stmt) {struct s} : list use :=
  let all := fix all (es : list expr) : list use :=
    match es with [] => [] | e :: es => expr_uses e ++ all es end in
  let init_uses (i : init) : list use :=
    match i with INone => [] | IEq e => expr_uses e | IParen es | IBrace es => all es end in
  let condition_uses (c : condition) : list use :=
    match c with CExpr e | CDecl _ _ e => expr_uses e end in
  match s with
  | SSeq a b => stmt_uses a ++ stmt_uses b
  | SBlock a => stmt_uses a
  | SExpr e | SBind _ _ e => expr_uses e
  | SDecl u x i => (if names_buffer u then [UDeclared] else []) ++ init_uses i
  | SReturn (Some e) | SThrow (Some e) => expr_uses e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_uses first ++ condition_uses c ++ stmt_uses a ++ stmt_uses b
  | SWhile c a => condition_uses c ++ stmt_uses a
  | SFor first c e a => stmt_uses first ++ expr_uses c ++ expr_uses e ++ stmt_uses a
  | SForRange _ _ e a => expr_uses e ++ stmt_uses a
  | SSwitch e groups =>
      expr_uses e ++ (fix cases (gs : list (list label * stmt)) : list use :=
        match gs with [] => [] | (_, a) :: gs => stmt_uses a ++ cases gs end) groups
  | STry a handlers =>
      stmt_uses a ++ (fix catches (hs : list (option cty * stmt)) : list use :=
        match hs with [] => [] | (_, a) :: hs => stmt_uses a ++ catches hs end) handlers
  | _ => []
  end.
End Uses.
(* The buffers a function names: its parameters and its locals of the class. *)
Fixpoint declared_buffers (s : stmt) {struct s} : list string :=
  match s with
  | SSeq a b => declared_buffers a ++ declared_buffers b
  | SBlock a | SWhile _ a | SForRange _ _ _ a => declared_buffers a
  | SDecl u x _ => if names_buffer u then [x] else []
  | SIf _ first _ a b => declared_buffers first ++ declared_buffers a ++ declared_buffers b
  | SFor first _ _ a => declared_buffers first ++ declared_buffers a
  | SSwitch _ groups =>
      (fix cases (gs : list (list label * stmt)) : list string :=
        match gs with [] => [] | (_, a) :: gs => declared_buffers a ++ cases gs end) groups
  | STry a handlers =>
      declared_buffers a ++ (fix catches (hs : list (option cty * stmt)) : list string :=
        match hs with [] => [] | (_, a) :: hs => declared_buffers a ++ catches hs end) handlers
  | _ => []
  end.
Definition function_buffers (f : func) : list string :=
  map par_name (filter (fun p => names_buffer (par_type p)) (fn_params f))
  ++ match fn_body f with Some body => declared_buffers body | None => [] end.
Definition function_uses (f : func) : list use :=
  match fn_body f with
  | Some body => stmt_uses (fun x => member_of x (function_buffers f)) body
  | None => []
  end.
(* Every use in the functions client code is made of, with the function. *)
Definition program_uses (functions : list (positive * func)) : list (positive * use) :=
  List.concat (map (fun f => if String.eqb (fn_class (snd f)) buffer_class then []
                             else map (fun u => (fst f, u)) (function_uses (snd f))) functions).
Definition kernel_uses : list (positive * use) := Eval vm_compute in program_uses kernel_functions.
