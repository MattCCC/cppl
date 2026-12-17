(* Raw storage: the meaning of the constructs of frame_buffer.hpp and
   ordered_table.hpp, run on their trees in the elaborated program, below the
   level at which NativeCxxSemantics treats the two containers as a vector and
   an ordered map. A call names the function that overload resolution chose.

   Storage from an allocator is a cell of its own, added at the oldest end of
   the store so that the cells of locals stay a stack. Its slots are `vacant`
   until an object is constructed in them; a pointer into it is the place of a
   slot. A node made by std::make_unique is a cell holding the node, and a
   std::unique_ptr is VUniq of the pointer it owns. Freeing removes the cell:
   a use after free, a second free, a read outside an object's lifetime and a
   pointer past the storage are undefined. Constructing over a live object,
   destroying a dead one and freeing storage that still holds objects are
   undefined too, which is stricter than C++, never laxer. Elements, keys and
   mapped values are values of NativeCxxMachine and are copied, moved and
   converted by it. *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

(* Storage without an object in it. *)
Definition vacant : value := VUninit KLiteral.
Definition is_vacant (v : value) : bool := match v with VUninit KLiteral => true | _ => false end.
Definition slot (a i : nat) : place := Place a None [PIdx i].
Definition owner (a : nat) : value := VUniq (Some (VPtr (Some (at_cell a)))).

Fixpoint remove_cell (a : nat) (m : list (nat * cell)) : option (list (nat * cell)) :=
  match m with
  | [] => None
  | (b, c) :: m => if Nat.eqb a b then Some m else option_map (cons (b, c)) (remove_cell a m)
  end.

(* A new object of its own, at the oldest end of the store. *)
Definition new_cell (v : value) : exec nat := fun _ s =>
  Some (Returned (State (memory s ++ [(next s, Cell 0 v)])%list (S (next s))) (next s)).
Definition free_cell (a : nat) : exec unit := fun _ s =>
  match remove_cell a (memory s) with
  | Some m => Some (Returned (State m (next s)) tt)
  | None => Some Undefined
  end.
Definition terminate {A} : exec A := fun _ _ => Some Terminated.

Definition heap_exception (c : string) : exception_kind := exception_named c.

(* Deleting what a unique_ptr owns: the node's members in reverse order, then
   its cell. The depth bounds the nodes below nodes. *)
Definition node_of (v : value) : option nat :=
  match v with VUniq (Some (VPtr (Some (Place a None [])))) => Some a | _ => None end.
Fixpoint delete (depth : nat) (v : value) : exec unit :=
  match node_of v with
  | Some a =>
      match depth with
      | O => diverge
      | S d =>
          w <- load (at_cell a) ;
          match w with
          | VObj _ fs =>
              (fix members (fs : list (sym * value)) : exec unit :=
                 match fs with [] => ret tt | (_, x) :: fs => delete d x ;; members fs end) (rev fs) ;;
              free_cell a
          | _ => undefined
          end
      end
  | None => ret tt
  end.

Definition deleting (v : value) : exec unit := fun d => delete d v d.
(* The part of an object that m follows is constructed: it is destroyed where m
   throws ([except.ctor]). Values that own no node have nothing to run there. *)
Definition unwinding {A} (last : exec unit) (m : exec A) : exec A := fun d s =>
  match m d s with
  | Some (Raised t e) =>
      match last d t with
      | Some (Returned u _) => Some (Raised u e)
      | Some (Raised _ _) | Some Terminated => Some Terminated
      | Some Undefined => Some Undefined
      | None => None
      end
  | o => o
  end.

Inductive hbinding : Type :=
| HObj (t : rty) (p : place)       (* an object of this scope, of type t *)
| HLvalue (t : rty) (p : place)    (* a reference to t bound to an lvalue *)
| HXvalue (t : rty) (p : place)    (* a reference to t bound to an rvalue *)
| HPack (rs : list rv).     (* forwarding references, as passed *)
Definition henv := list (string * hbinding).

Definition this_of (env : henv) : option place :=
  match assoc "this" env with Some (HLvalue _ p) => Some p | _ => None end.
Definition is_pack (p : param) : bool := match par_type p with TyPack _ => true | _ => false end.
Fixpoint bind_all (xs : list string) (ps : list place) (env : henv) : option henv :=
  match xs, ps with
  | [], [] => Some env
  | x :: xs, p :: ps => bind_all xs ps ((x, HLvalue RAny p) :: env)
  | _, _ => None
  end.

Section Heap.

Variable P : program.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : platform.
Variable inst : list (string * rty).    (* the template arguments of the instance *)
Variable width : Z.                     (* sizeof(T) *)
Variable less : precedes.               (* Less{}(a, b) *)
Variable functions : list (positive * func).
Variable call : positive -> list rv -> exec rv.

(* [temp.local]/1: in a class template its own name, without arguments, is the
   instance at hand; so it is in the classes inside it. *)
Definition injected (sc : scope) (n : string) : option sym :=
  if String.eqb (sc_class sc) n || String.prefix (n ++ "::") (sc_class sc) then intern N n else None.
Fixpoint htype (depth : nat) (sc : scope) (t : cty) : option rty :=
  match depth with
  | O => None
  | S d =>
      match t with
      | TyConst u | TyRef u | TyRRef u | TyPack u => htype d sc u
      | TyName n [] =>
          match assoc n inst, injected sc n with
          | Some u, _ => Some u
          | None, Some c => Some (RClass c)
          | None, None => resolved N sc t
          end
      | TyName "std::pair" [a; b] =>
          match htype d sc a, htype d sc b with Some a, Some b => Some (RPair a b) | _, _ => None end
      | _ => resolved N sc t
      end
  end.
Definition htyped (sc : scope) (t : cty) : option rty := htype 8 sc t.
Definition hkind (sc : scope) (t : cty) : option result_kind :=
  if is_reference t then Some ByReference else option_map ByValue (htyped sc t).
Definition bound (sc : scope) (t : cty) : rty := match htyped sc t with Some u => u | None => RAny end.
(* The type of `auto x = e` is the type of the value of e. *)
Definition declared (u : rty) (v : value) : rty :=
  match u with RAny => match static_value v with Some t => t | None => RAny end | _ => u end.

Definition class_templates (c : string) : list string :=
  match look (nm_classes N) c with Some k => cls_template k | None => [] end.
(* U&& for a template parameter of the function itself. *)
Definition forwarding (f : func) (t : cty) : bool :=
  match t with
  | TyRRef (TyName u []) | TyPack (TyRRef (TyName u [])) =>
      member_of u (fn_template f) && negb (member_of u (class_templates (fn_class f)))
  | _ => false
  end.
Definition class_of (c : sym) : option class :=
  find (fun k => match intern N (cls_name k) with Some d => Pos.eqb c d | None => false end) (prg_classes P).
Definition field_type (sc : scope) (x : string) : option cty :=
  option_map fld_type (find (fun f => String.eqb (fld_name f) x) (fields_of_class N (sc_class sc))).

(* Storage. *)
Definition block_length (a : nat) : exec nat :=
  v <- peek (at_cell a) ; match v with VVec _ xs => ret (List.length xs) | _ => undefined end.
(* allocator<T>::allocate(n). *)
Definition storage (t : rty) (n : value) : exec value :=
  match n with
  | VInt (KU 64) z =>
      acquire refuse [Slots t width z] ;;
      a <- new_cell (VVec t (List.repeat vacant (Z.to_nat z))) ; ret (VPtr (Some (slot a 0)))
  | _ => undefined
  end.
(* allocator<T>::deallocate(p, n): p from allocate(n), no object left in it. *)
Definition deallocate (p n : value) : exec unit :=
  match p, n with
  | VPtr (Some (Place a None [PIdx O])), VInt (KU 64) z =>
      v <- peek (at_cell a) ;
      match v with
      | VVec _ xs => if Z.eqb (Z.of_nat (List.length xs)) z && forallb is_vacant xs then free_cell a else undefined
      | _ => undefined
      end
  | _, _ => undefined
  end.
(* p + z, within the storage or one past its end. *)
Definition offset (p : value) (z : Z) : exec value :=
  match p with
  | VPtr None => if Z.eqb z 0 then ret p else undefined
  | VPtr (Some (Place a None [PIdx i])) =>
      n <- block_length a ;
      let j := (Z.of_nat i + z)%Z in
      if (0 <=? j)%Z && (j <=? Z.of_nat n)%Z then ret (VPtr (Some (slot a (Z.to_nat j)))) else undefined
  | _ => undefined
  end.
(* The object a pointer or a unique_ptr points to. *)
Definition pointed (p : value) : exec place :=
  match p with
  | VPtr (Some (Place a None [PIdx i])) => n <- block_length a ; if Nat.ltb i n then ret (slot a i) else undefined
  | VPtr (Some q) => ret q
  | VUniq (Some (VPtr (Some q))) => ret q
  | _ => undefined
  end.
(* std::construct_at(p, r): an element of the storage's type, in a vacant slot. *)
Definition construct_at (p : value) (r : rv) : exec value :=
  q <- pointed p ;
  b <- peek (at_cell (root q)) ;
  match b with
  | VVec t _ => x <- into refuse layout t r ; old <- peek q ;
                if is_vacant old then store false q x ;; ret p else undefined
  | _ => undefined
  end.
Definition destroy_at (p : value) : exec unit :=
  q <- pointed p ; old <- peek q ; if is_vacant old then undefined else store false q vacant.

(* An object with a std::unique_ptr in it, full or empty: the language makes no
   copy of it. A copy that a class writes itself is a call of its constructor,
   which the elaboration puts in the tree. *)
Fixpoint holds_unique_ptr (v : value) : bool :=
  match v with
  | VUniq None | VUniq (Some (VPtr _)) => true
  | VObj _ fs => (fix any (fs : list (sym * value)) : bool := match fs with [] => false | (_, x) :: fs => holds_unique_ptr x || any fs end) fs
  | _ => false
  end.
(* Initialization from an expression; moving a unique_ptr leaves it empty. *)
Definition hobtain (r : rv) : exec value :=
  match r with
  | RMove p => v <- load p ;
               match v with VUniq _ => store false p (VUniq None) ;; ret v | _ => obtain refuse r end
  | RLoc p => v <- load p ; if holds_unique_ptr v then undefined else copy refuse v
  | RVal v => ret v
  end.
Definition hinto (t : rty) (r : rv) : exec value := v <- hobtain r ; initialize refuse layout t v.
Definition htruth (r : rv) : exec bool := v <- read r ; truthy v.
(* A local; one that owns a node deletes it at the end of its scope. *)
Definition local {A} (v : value) (k : place -> exec A) : exec A :=
  match v with
  | VUniq _ => with_cell v (fun p => destroying (w <- peek p ; deleting w) (k p))
  | _ => with_cell v k
  end.
(* Assignment; to a unique_ptr it is reset(source.release()). *)
Definition hassign (p : place) (r : rv) : exec rv :=
  v <- hobtain r ; old <- peek p ;
  match old with
  | VUniq _ => store false p v ;; deleting old ;; ret (RLoc p)
  | _ => store_converted layout p v ;; ret (RLoc p)
  end.
(* A defaulted comparison of two single-pointer records (the table
   iterators) must check the store just as comparing their members does.
   Other records use the memberwise comparison, which refuses a pointer it
   cannot compare without the store. *)
Definition pointer_members (x y : value) : option (value * value) :=
  match x, y with
  | VObj c [(f, VPtr p)], VObj c' [(f', VPtr q)] =>
      if Pos.eqb c c' && Pos.eqb f f' then Some (VPtr p, VPtr q) else None
  | _, _ => None
  end.
Definition combine (op : binop) (x y : value) : exec value :=
  match op, x, y with
  | BAdd, VPtr _, VInt _ z => offset x z
  | (BEq | BNe), _, _ =>
      match pointer_members x y with
      | Some (p, q) => binary refuse op p q
      | None => binary refuse op x y
      end
  | _, _, _ => binary refuse op x y
  end.
Definition select (f : string) (r : rv) : exec rv :=
  match intern N f with
  | Some s => match r with
              | RLoc p => ret (RLoc (member p s))
              | RMove p => ret (RMove (member p s))
              | RVal (VObj _ fs) => of_option (option_map RVal (field_get s fs))
              | RVal _ => undefined
              end
  | None => undefined
  end.
Definition name (sc : scope) (env : henv) (x : string) : exec rv :=
  match assoc x env with
  | Some (HObj _ p) | Some (HLvalue _ p) | Some (HXvalue _ p) => ret (RLoc p)
  | Some (HPack _) => undefined
  | None =>
      match field_type sc x, intern N x, this_of env with
      | Some _, Some s, Some p => ret (RLoc (member p s))
      | _, _, _ => if String.eqb x "std::piecewise_construct" then ret (RVal VUnit) else undefined
      end
  end.
Definition dereference_heap (r : rv) : exec rv :=
  v <- read r ;
  match v with
  | VObj _ _ => undefined      (* a class's operator* is called by its number *)
  | _ => q <- pointed v ; ret (RLoc q)
  end.
(* new Node(args...): the allocation for the class named, then constructor i. *)
Definition make_node (sc : scope) (targs : list cty) (i : positive) (rs : list rv) : exec value :=
  match targs with
  | [t] =>
      match htyped sc t with
      | Some (RClass c) => acquire refuse [Object (RClass c)] ;; r <- call i rs ; v <- read r ; a <- new_cell v ; ret (owner a)
      | _ => undefined
      end
  | _ => undefined
  end.
(* The element type of a std::allocator member. *)
Definition allocator_of (t : option cty) : option cty :=
  match t with Some (TyName n [u]) => if String.eqb n "std::allocator" then Some u else None | _ => None end.
Definition hallocator (sc : scope) (u : cty) (m : string) (rs : list rv) : exec rv :=
  match htyped sc u with
  | Some t =>
      if String.eqb m "allocate" then
        match rs with [n] => k <- read n ; v <- storage t k ; ret (RVal v) | _ => undefined end
      else if String.eqb m "deallocate" then
        match rs with [p; n] => x <- read p ; k <- read n ; deallocate x k ;; ret (RVal VUnit) | _ => undefined end
      else undefined
  | None => undefined
  end.
Definition hmethod (m : string) (r : rv) (rs : list rv) : exec rv :=
  v <- read r ;
  match v with
  | VUniq o =>
      if String.eqb m "get" then
        match rs, o with
        | [], None => ret (RVal (VPtr None))
        | [], Some (VPtr q) => ret (RVal (VPtr q))
        | _, _ => undefined
        end
      else undefined
  | _ => undefined
  end.
(* The library functions the two headers call. *)
Definition hcall_named (sc : scope) (f : string) (targs : list cty) (rs : list rv) : exec rv :=
  if String.eqb f "std::construct_at" then
    match rs with [a; b] => p <- read a ; v <- construct_at p b ; ret (RVal v) | _ => undefined end
  else if String.eqb f "std::destroy_at" then
    match rs with [a] => p <- read a ; destroy_at p ;; ret (RVal VUnit) | _ => undefined end
  else if String.eqb f "std::numeric_limits::max" then
    match targs, rs with
    | [t], [] => match htyped sc t with Some u => v <- limit_max u ; ret (RVal v) | None => undefined end
    | _, _ => undefined
    end
  else if String.eqb f "std::cmp_less" then
    match rs with
    | [a; b] => x <- read a ; y <- read b ;
        match x, y with VInt _ x, VInt _ y => ret (RVal (VBool (x <? y)%Z)) | _, _ => undefined end
    | _ => undefined
    end
  else if String.eqb f "std::addressof" then
    match rs with [RLoc p] => ret (RVal (VPtr (Some p))) | _ => undefined end
  else if String.eqb f "assert" then
    match rs with [a] => b <- htruth a ; if b then ret (RVal VUnit) else terminate | _ => undefined end
  else undefined.
Definition span_of (p n : value) : exec value :=
  match p, n with
  | VPtr (Some (Place a None [PIdx i])), VInt _ z =>
      m <- block_length a ;
      if (0 <=? z)%Z && (Z.of_nat i + z <=? Z.of_nat m)%Z then ret (VSpan (at_cell a) i (Z.to_nat z)) else undefined
  | VPtr None, VInt _ Z0 => ret (VSpan (at_cell 0) 0 0)
  | _, _ => undefined
  end.

(* The static type of an expression where it is known; [expr.cond]/7 needs it. *)
Fixpoint hstatic (sc : scope) (env : henv) (e : expr) {struct e} : option rty :=
  let go := hstatic sc env in
  match e with
  | EInt z s => match literal_value z s with Some v => static_value v | None => None end
  | EBool _ => Some (RInt KBool)
  | EId x _ =>
      if String.eqb x "sizeof" then Some (RInt (KU 64)) else
      match assoc x env with
      | Some (HObj t _) => definite t
      | Some (HLvalue t _) | Some (HXvalue t _) => non_arithmetic t
      | Some (HPack _) => None
      | None =>
          match field_type sc x with
          | Some t => match htyped sc t with
                      | Some u => if is_reference t then non_arithmetic u else definite u
                      | None => None
                      end
          | None => None
          end
      end
  | EMember a f => match go a with Some t => static_member N t f | None => None end
  | EArrow a f => match go a with Some (RUniq t) | Some (ROpt t) => static_member N t f | _ => None end
  | EBraced t _ | ECast t _ => match htyped sc t with Some u => definite u | None => None end
  | EUn UNot _ => Some (RInt KBool)
  | EUn (UPreInc | UPreDec) a => go a
  | EUn (UNeg | UCompl) a => match go a with Some (RInt k) => option_map RInt (promote k) | _ => None end
  | EBin (BLogAnd | BLogOr | BEq | BNe | BLt | BLe | BGt | BGe) _ _ => Some (RInt KBool)
  | EBin (BShl | BShr | BSpaceship) _ _ => None
  | EBin _ a b =>
      match go a, go b with Some (RInt k), Some (RInt l) => option_map RInt (both k l) | _, _ => None end
  | EAssign a _ | EOpAssign _ a _ => go a
  | ECond _ a b => conditional_type (go a) (go b)
  | ECall (EId f [t]) [] =>
      if String.eqb f "std::numeric_limits::max" then
        match htyped sc t with Some u => definite u | None => None end
      else None
  | ECall (EId f _) _ => if String.eqb f "std::cmp_less" then Some (RInt KBool) else None
  | _ => None
  end.

(* The category of e where it is known, as static_category gives it. *)
Fixpoint hcategory (sc : scope) (env : henv) (e : expr) {struct e} : option category :=
  match e with
  | EInt _ _ | EBool _ | EChr _ | EStr _ | ENull | EThis | EBraced _ _ | ELambda _ _ _ _ => Some Prvalue
  | EUn (UAddr | UNot | UNeg | UCompl) _ | EBin _ _ _ => Some Prvalue
  | EUn (UPreInc | UPreDec) _ | EAssign _ _ | EOpAssign _ _ _ | EArrow _ _ | EIndex _ _ => Some Lvalue
  | ECast t _ => Some (category_of_type t)
  | EId x _ =>
      match assoc x env with
      | Some (HObj _ _ | HLvalue _ _ | HXvalue _ _) => Some Lvalue
      | Some (HPack _) => None
      | None => match field_type sc x with Some _ => Some Lvalue | None => None end
      end
  | EMember a _ => match hcategory sc env a with Some Lvalue => Some Lvalue | _ => None end
  | ECond _ a b =>
      conditional_category (hstatic sc env a) (hstatic sc env b) (hcategory sc env a) (hcategory sc env b)
  | _ => None
  end.

Fixpoint heval (sc : scope) (env : henv) (e : expr) {struct e} : exec rv :=
  let args := fix args (es : list expr) : exec (list rv) :=
    match es with
    | [] => ret []
    | EExpand (ECall (EId _ _) [EId x _]) :: es =>
        match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
    | e :: es => r <- heval sc env e ; rest <- args es ; ret (r :: rest)
    end in
  match e with
  | EInt z s => v <- of_option (literal_value z s) ; ret (RVal v)
  | EBool b => ret (RVal (VBool b))
  | ENull => ret (RVal (VPtr None))
  | EList es =>
      vs <- (fix values (es : list expr) : exec (list value) := match es with
        | [] => ret []
        | e :: es => r <- heval sc env e ; v <- hobtain r ; vs <- values es ; ret (v :: vs) end) es ;
      ret (RVal (VInit vs))
  | EThis => match this_of env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end
  | EId x _ => if String.eqb x "sizeof" then ret (RVal (VInt (KU 64) width)) else name sc env x
  | EMember a f => r <- heval sc env a ; select f r
  | EArrow a f => r <- heval sc env a ; v <- read r ; q <- pointed v ; select f (RLoc q)
  | EIndex a i =>
      r <- heval sc env a ; j <- heval sc env i ; p <- read r ; n <- read j ;
      k <- of_option (index_value n) ; p <- offset p (Z.of_nat k) ; q <- pointed p ; ret (RLoc q)
  | EUn UDeref a => r <- heval sc env a ; dereference_heap r
  | EUn UAddr a => r <- heval sc env a ; match r with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
  | EUn UPreInc a => r <- heval sc env a ;
      match r with RLoc p => compound refuse layout BAdd p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | EUn UPreDec a => r <- heval sc env a ;
      match r with RLoc p => compound refuse layout BSub p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | EUn UNot a => r <- heval sc env a ; b <- htruth r ; ret (RVal (VBool (negb b)))
  | EUn op a => r <- heval sc env a ; v <- read r ; w <- prefix_unary op v ; ret (RVal w)
  | EBin BLogAnd a b =>
      r <- heval sc env a ; x <- htruth r ;
      if x then r <- heval sc env b ; y <- htruth r ; ret (RVal (VBool y)) else ret (RVal (VBool false))
  | EBin BLogOr a b =>
      r <- heval sc env a ; x <- htruth r ;
      if x then ret (RVal (VBool true)) else r <- heval sc env b ; y <- htruth r ; ret (RVal (VBool y))
  | EBin op a b =>
      r <- heval sc env a ; x <- read r ; r <- heval sc env b ; y <- read r ; v <- combine op x y ; ret (RVal v)
  | EAssign a b =>
      r <- heval sc env b ; q <- heval sc env a ;
      match q with RLoc p => hassign p r | _ => undefined end
  | ECond c a b =>
      r <- heval sc env c ; x <- htruth r ;
      let ta := hstatic sc env a in let tb := hstatic sc env b in
      let ca := hcategory sc env a in let cb := hcategory sc env b in
      if x then take_arm refuse (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (heval sc env a)
      else take_arm refuse (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (heval sc env b)
  | ECast t a =>
      match htyped sc t with
      | Some u => r <- heval sc env a ; v <- read r ; w <- cast u v ; ret (RVal w)
      | None => undefined
      end
  | ECall (EId f targs) es =>
      if String.eqb f "std::move" then
        match es with
        | [a] => r <- heval sc env a ; ret match r with RLoc p => RMove p | _ => r end
        | _ => undefined
        end
      else if String.eqb f "std::forward" then
        match es with
        | [EId x _] =>
            match assoc x env with
            | Some (HLvalue _ p) => ret (RLoc p)
            | Some (HXvalue _ p) | Some (HObj _ p) => ret (RMove p)
            | _ => undefined
            end
        | _ => undefined
        end
      else if String.eqb f "std::make_unique" then
        match es with
        | [ECall (EFunction i) es] => rs <- args es ; v <- make_node sc targs i rs ; ret (RVal v)
        | _ => undefined
        end
      else rs <- args es ; hcall_named sc f targs rs
  | ECall (EFunction i) es => rs <- args es ; call i rs
  | ECall (EMethod a through c i) es =>
      r <- heval sc env a ;
      o <- (if through then v <- read r ; q <- pointed v ; ret (RLoc q) else ret r) ;
      rs <- args es ; call_member call c i o rs
  | ECall (EMember a m) es =>
      match a with
      | EId x _ =>
          match assoc x env, allocator_of (field_type sc x) with
          | None, Some u => rs <- args es ; hallocator sc u m rs
          | _, _ => r <- heval sc env a ; rs <- args es ; hmethod m r rs
          end
      | _ => r <- heval sc env a ; rs <- args es ; hmethod m r rs
      end
  | ECall (EBraced _ []) [a; b] =>
      r <- heval sc env a ; x <- read r ; r <- heval sc env b ; y <- read r ; c <- less x y ; ret (RVal (VBool c))
  | _ => undefined
  end.

Definition hinit (sc : scope) (env : henv) (t : rty) (i : init) : exec value :=
  match i with
  | INone => of_option (fresh layout 8 t)
  | IEq e | IParen [e] | IBrace [e] => r <- heval sc env e ; hinto t r
  | IParen [] | IBrace [] => of_option (blank layout 8 t)
  | _ => undefined
  end.

(* The loop variable has its own scope on each iteration. A reference
   denotes the original element, including each member of a structured binding. *)
Definition helement (sc : scope) (env : henv) (t : cty) (xs : list string)
    (k : henv -> exec control) (p : place) : exec control :=
  match xs with
  | [x] =>
      match htyped sc t with
      | None => undefined
      | Some u =>
          if is_reference t then k ((x, HLvalue u p) :: env)
          else v <- hinto u (RLoc p) ; local v (fun q => k ((x, HObj (declared u v) q) :: env))
      end
  | _ =>
      let parts q := ps <- members_of q ;
        match bind_all xs ps env with Some env => k env | None => undefined end in
      if is_reference t then parts p else v <- hobtain (RLoc p) ; local v parts
  end.

Definition hrange (sc : scope) (env : henv) (e : expr) (body : place -> exec control) : exec control :=
  let over r := ps <- elements r ; for_each ps body in
  let forwards :=
    r <- heval sc env e ;
    match r with
    | RVal (VSpan _ _ _) | RLoc _ | RMove _ => over r
    | RVal (VInit vs) => local (VVec RAny vs) (fun p => over (RLoc p))
    | RVal v => local v (fun p => over (RLoc p))
    end in
  on_reversed e (fun a => r <- heval sc env a ; ps <- elements r ; for_each (rev ps) body) forwards.

Fixpoint hstmt (sc : scope) (kind : result_kind) (current : option exception_kind) (env : henv)
    (s : stmt) (k : henv -> exec control) {struct s} : exec control :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => hstmt sc kind current env a (fun env => hstmt sc kind current env b k)
  | SBlock a => then_ (hstmt sc kind current env a (fun _ => ret CNext)) (k env)
  | SExpr e => _ <- heval sc env e ; k env
  | SDecl t x i =>
      if is_reference t then undefined else    (* no container declares a local reference *)
      match htyped sc t with
      | Some u => v <- hinit sc env u i ; local v (fun p => k ((x, HObj (declared u v) p) :: env))
      | None => undefined
      end
  | SBind t xs e =>
      if is_reference t then undefined else
      r <- heval sc env e ; v <- hobtain r ;
      with_cell v (fun p => ps <- members_of p ;
        match bind_all xs ps env with Some env => k env | None => undefined end)
  | SReturn None => ret (CReturn (RVal VUnit))
  | SReturn (Some e) =>
      match kind with
      | ByReference =>
          r <- heval sc env e ; match r with RLoc p | RMove p => ret (CReturn (RLoc p)) | RVal _ => undefined end
      | ByValue t =>
          r <- match e with
               | EId x _ => match assoc x env with Some (HObj _ p) => ret (RMove p) | _ => heval sc env e end
               | _ => heval sc env e
               end ;
          v <- hinto t r ; ret (CReturn (RVal v))
      end
  | SReturnList es =>
      match kind with
      | ByValue t =>
          vs <- (fix values (es : list expr) : exec (list value) := match es with
            | [] => ret []
            | e :: es => r <- heval sc env e ; v <- hobtain r ; vs <- values es ; ret (v :: vs) end) es ;
          match t, vs with
          | _, [] => v <- of_option (blank layout 8 t) ; ret (CReturn (RVal v))
          | RSpan, [p; n] => v <- span_of p n ; ret (CReturn (RVal v))
          | _, _ => v <- initialize refuse layout t (VInit vs) ; ret (CReturn (RVal v))
          end
      | ByReference => undefined
      end
  | SIf _ first (CExpr c) a b =>
      then_ (hstmt sc kind current env first (fun env =>
        r <- heval sc env c ; x <- htruth r ;
        if x then hstmt sc kind current env a (fun _ => ret CNext)
        else hstmt sc kind current env b (fun _ => ret CNext))) (k env)
  | SWhile (CExpr c) a =>
      then_ (NativeCxxMachine.repeat (r <- heval sc env c ; htruth r)
               (hstmt sc kind current env a (fun _ => ret CNext)) (ret CNext)) (k env)
  (* The variable a condition declares is made anew for every test. *)
  | SWhile (CDecl t x c) a =>
      then_ (NativeCxxMachine.repeat (ret true)
               match htyped sc t with
               | Some u =>
                   r <- heval sc env c ; v <- hinto u r ;
                   local v (fun p => b <- htruth (RLoc p) ;
                     if b then hstmt sc kind current ((x, HObj u p) :: env) a (fun _ => ret CNext) else ret CBreak)
               | None => undefined
               end (ret CNext)) (k env)
  | SFor first c e a =>
      then_ (hstmt sc kind current env first (fun env =>
        NativeCxxMachine.repeat (r <- heval sc env c ; htruth r)
          (hstmt sc kind current env a (fun _ => ret CNext))
          (_ <- heval sc env e ; ret CNext))) (k env)
  | SForRange t xs e a =>
      then_ (hrange sc env e (helement sc env t xs (fun env =>
        hstmt sc kind current env a (fun _ => ret CNext)))) (k env)
  | SBreak => ret CBreak
  | SContinue => ret CContinue
  | SThrow None => match current with Some ex => raise ex | None => undefined end
  | SThrow (Some (EBraced (TyName c _) [])) => raise (heap_exception c)
  | STry a handlers =>
      then_ (catching (hstmt sc kind current env a (fun _ => ret CNext))
        (fun ex => (fix go hs := match hs with
           | [] => None
           | (t, h) :: hs => if catches t ex
                             then Some (hstmt sc kind (Some ex) env h (fun _ => ret CNext)) else go hs
           end) handlers)) (k env)
  | _ => undefined
  end.

Fixpoint hargs (sc : scope) (env : henv) (es : list expr) : exec (list rv) :=
  match es with
  | [] => ret []
  | EExpand (ECall (EId _ _) [EId x _]) :: es =>
      match assoc x env with Some (HPack rs) => rest <- hargs sc env es ; ret (rs ++ rest)%list | _ => undefined end
  | e :: es => r <- heval sc env e ; rest <- hargs sc env es ; ret (r :: rest)
  end.

(* An element of a std::pair built piecewise. *)
Definition hconstruct (t : rty) (rs : list rv) : exec value :=
  match rs with
  | [] => of_option (blank layout 8 t)
  | [r] => into refuse layout t r
  | _ => undefined
  end.
(* The argument lists of a std::piecewise_construct initializer. *)
Definition piecewise (i : init) : option (list expr * list expr) :=
  match i with
  | IParen [EId x _; ECall (EId _ _) xs; ECall (EId _ _) ys] =>
      if String.eqb x "std::piecewise_construct" then Some (xs, ys) else None
  | _ => None
  end.
Definition hinit_member (sc : scope) (env : henv) (t : rty) (i : init) : exec value :=
  match piecewise i, t with
  | Some (xs, ys), RPair a b =>
      rs <- hargs sc env xs ; qs <- hargs sc env ys ;
      x <- hconstruct a rs ; y <- unwinding (deleting x) (hconstruct b qs) ; ret (VPair x y)
  | _, _ => hinit sc env t i
  end.
(* The members in order, then k, which is the body of the constructor. *)
Fixpoint hinit_members {A} (sc : scope) (env : henv) (this : place) (inits : list (string * init))
    (fields : list field) (k : exec A) : exec A :=
  match fields with
  | [] => k
  | f :: fields =>
      match intern N (fld_name f), htyped sc (fld_type f) with
      | Some s, Some t =>
          v <- match assoc (fld_name f) inits with
               | Some i => hinit_member sc env t i
               | None => hinit sc [] t (fld_init f)
               end ;
          store false (member this s) v ;;
          unwinding (w <- peek (member this s) ; deleting w) (hinit_members sc env this inits fields k)
      | _, _ => undefined
      end
  end.

Definition hdeclare {A} (sc : scope) (f : func) (t : cty) (x : string) (r : rv) (env : henv)
    (k : henv -> exec A) : exec A :=
  match t with
  | TyRef _ =>
      match r with
      | RLoc p | RMove p => k ((x, HLvalue (bound sc t) p) :: env)
      | RVal v => with_cell v (fun p => k ((x, HLvalue (bound sc t) p) :: env))
      end
  | TyRRef _ =>
      match r with
      | RLoc p => if forwarding f t then k ((x, HLvalue (bound sc t) p) :: env) else undefined
      | RMove p => k ((x, HXvalue (bound sc t) p) :: env)
      | RVal v => with_cell v (fun p => k ((x, HXvalue (bound sc t) p) :: env))
      end
  | _ =>
      match htyped sc t with
      | Some u => v <- hinto u r ; local v (fun p => k ((x, HObj (declared u v) p) :: env))
      | None => undefined
      end
  end.
Fixpoint hbind {A} (sc : scope) (f : func) (ps : list param) (args : list rv) (env : henv)
    (k : henv -> exec A) : exec A :=
  match ps with
  | [] => match args with [] => k env | _ => undefined end
  | p :: ps =>
      if is_pack p then k ((par_name p, HPack args) :: env)
      else match args with
           | a :: args => hdeclare sc f (par_type p) (par_name p) a env (fun env => hbind sc f ps args env k)
           | [] => undefined
           end
  end.

Definition hrun (f : func) (args : list rv) : exec rv :=
  let sc := scope_of f in
  let guarded (m : exec rv) := if fn_noexcept f then quiet m else m in
  match fn_body f, hkind sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := hbind sc f (fn_params f) args env (fun env =>
        c <- hstmt sc kind None env body (fun _ => ret CNext) ; returned kind c) in
      guarded
        (if String.eqb (fn_name f) (fn_class f ++ "::constructor") then
           match intern N (fn_class f) with
           | Some c =>
               let fields := fields_of_class N (fn_class f) in
               with_cell (VObj c (map (fun x => (match intern N (fld_name x) with Some s => s | None => 1%positive end,
                                                 VMoved)) fields))
                 (fun this => hbind sc f (fn_params f) args [("this", HLvalue RAny this)] (fun env =>
                    hinit_members sc env this (fn_inits f) fields
                      (c <- hstmt sc (ByValue RUnit) None env body (fun _ => ret CNext) ;
                       _ <- returned (ByValue RUnit) c ;
                       v <- peek this ; ret (RVal v))))
           | None => undefined
           end
         else if String.eqb (fn_class f) "" || fn_static f then run [] args
         else match args with
              | this :: args => located this (fun p => run [("this", HLvalue RAny p)] args)
              | [] => undefined
              end)
  | _, _ => undefined
  end.

(* A class has one destructor. *)
Definition destructor_of (c : string) : option positive :=
  option_map fst (find (fun g => String.eqb (fn_name (snd g)) (c ++ "::~") && defined (snd g)) functions).
(* The implicit end of an object's lifetime: its destructor, then its members in reverse. *)
Definition destroy (p : place) : exec unit :=
  v <- peek p ;
  match v with
  | VObj c _ =>
      match class_of c with
      | Some k =>
          (match destructor_of (cls_name k) with Some i => _ <- call i [RLoc p] ; ret tt | None => ret tt end) ;;
          w <- peek p ;
          match w with
          | VObj _ gs =>
              (fix members (gs : list (sym * value)) : exec unit :=
                 match gs with [] => ret tt | (_, x) :: gs => deleting x ;; members gs end) (rev gs)
          | _ => undefined
          end
      | None => undefined
      end
  | _ => deleting v
  end.
(* A defaulted move constructor: every member moved. *)
Definition move_members (p : place) : exec value :=
  v <- load p ;
  match v with
  | VObj c fs =>
      gs <- (fix members (fs : list (sym * value)) : exec (list (sym * value)) :=
               match fs with
               | [] => ret []
               | (f, _) :: fs => x <- hobtain (RMove (member p f)) ; gs <- members fs ; ret ((f, x) :: gs)
               end) fs ;
      ret (VObj c gs)
  | _ => undefined
  end.

End Heap.

(* Returning from the loop exposes which element the reference denotes. *)
Example heap_range_reverse_reference :
  let s := State [(0, Cell 0 (VVec (RInt (KI 32)) [VInt (KI 32) 2; VInt (KI 32) 3]))] 1 in
  hstmt (names_of empty_program) (fun _ => None) plain_platform [] 1
    (fun _ _ => undefined) (fun _ _ => undefined) (Scope [] "" "" [])
    (ByValue (RInt (KI 32))) None [("xs", HObj (RVec (RInt (KI 32))) (at_cell 0))]
    (SForRange (TyRef TyAuto) ["x"] (ECall (EId "std::views::reverse" []) [EId "xs" []])
      (SReturn (Some (EId "x" [])))) (fun _ => ret CNext) 8 s =
    Some (Returned s (CReturn (RVal (VInt (KI 32) 3)))).
Proof. reflexivity. Qed.

(* The functions of a program, each call one deeper. *)
Fixpoint heap_at (N : names) (layout : sym -> option (list (sym * rty * option value)))
    (refuse : platform) (inst : list (string * rty)) (width : Z) (less : precedes)
    (functions : list (positive * func)) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth =>
      match table_lookup i functions with
      | Some f => hrun N layout refuse inst width less (heap_at N layout refuse inst width less functions depth) f args
      | None => undefined
      end
  end.
Definition heap_run (N : names) (layout : sym -> option (list (sym * rty * option value)))
    (refuse : platform) (inst : list (string * rty)) (width : Z) (less : precedes)
    (functions : list (positive * func)) (i : positive) (args : list rv) : exec rv := fun d =>
  heap_at N layout refuse inst width less functions d i args d.
