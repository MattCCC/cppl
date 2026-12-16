(* Raw storage: the meaning of the constructs of frame_buffer.hpp and
   ordered_table.hpp, run on their trees in the parsed program, below the level
   at which NativeCxxSemantics treats the two containers as a vector and an
   ordered map.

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
  NativeCxxMachine NativeCxxSemantics.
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

(* std::bad_array_new_length is a std::bad_alloc. *)
Definition heap_exception (c : string) : exception_kind :=
  if String.eqb c "std::bad_array_new_length" then AllocationFailure else exception_named c.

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

Inductive hbinding : Type :=
| HObj (t : rty) (p : place)       (* an object of this scope, of type t *)
| HLvalue (t : rty) (p : place)    (* a reference to t bound to an lvalue *)
| HXvalue (t : rty) (p : place)    (* a reference to t bound to an rvalue *)
| HPack (rs : list rv).     (* forwarding references, as passed *)
Definition henv := list (string * hbinding).

Definition this_of (env : henv) : option place :=
  match assoc "this" env with Some (HLvalue _ p) => Some p | _ => None end.
Definition is_pack (p : param) : bool := match par_type p with TyPack _ => true | _ => false end.
Definition takes_args (f : func) (n : nat) : bool :=
  if existsb is_pack (fn_params f) then Nat.leb (List.length (fn_params f) - 1) n
  else Nat.eqb (List.length (fn_params f)) n.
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
Variable refuse : nat -> nat -> bool.
Variable inst : list (string * rty).    (* the template arguments of the instance *)
Variable width : Z.                     (* sizeof(T) *)
Variable less : precedes.               (* Less{}(a, b) *)
Variable functions : list (positive * func).
Variable call : positive -> list rv -> exec rv.

Fixpoint htype (depth : nat) (sc : scope) (t : cty) : option rty :=
  match depth with
  | O => None
  | S d =>
      match t with
      | TyConst u | TyRef u | TyRRef u | TyPack u => htype d sc u
      | TyName n [] => match assoc n inst with Some u => Some u | None => resolved N sc t end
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
(* Overloads: an lvalue prefers T&, an rvalue T&&. *)
Definition prefers (f : func) (t : cty) (r : rv) : bool :=
  match t, r with
  | TyRef _, RLoc _ => true
  | TyRef _, _ => false
  | TyRRef _, RLoc _ => forwarding f t
  | _, _ => true
  end.
Fixpoint prefers_all (f : func) (ps : list param) (rs : list rv) : bool :=
  match ps, rs with
  | p :: ps, r :: rs => if is_pack p then true else prefers f (par_type p) r && prefers_all f ps rs
  | _, _ => true
  end.
Definition named (name : string) (n : nat) : list (positive * func) :=
  filter (fun g => String.eqb (fn_name (snd g)) name && defined (snd g) && takes_args (snd g) n) functions.
Definition choose_function (cs : list (positive * func)) (args : list rv) : option (positive * func) :=
  match cs with
  | [c] => Some c
  | _ => find (fun c => prefers_all (snd c) (fn_params (snd c)) args) cs
  end.
Definition function_named (sc : scope) (f : string) (n : nat) : list (positive * func) :=
  match first_some (fun pre => match named (pre ++ f) n with [] => None | l => Some l end) (sc_enclosing sc) with
  | Some l => l
  | None => []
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
      if (0 <=? z)%Z && (z * width <=? 2 ^ 64 - 1)%Z then
        allocate refuse ;; a <- new_cell (VVec t (List.repeat vacant (Z.to_nat z))) ; ret (VPtr (Some (slot a 0)))
      else raise AllocationFailure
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

(* Initialization from an expression; moving a unique_ptr leaves it empty. *)
Definition hobtain (r : rv) : exec value :=
  match r with
  | RMove p => v <- load p ;
               match v with VUniq _ => store false p (VUniq None) ;; ret v | _ => obtain refuse r end
  | _ => obtain refuse r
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
Definition combine (op : binop) (x y : value) : exec value :=
  match op, x, y with
  | BAdd, VPtr _, VInt _ z => offset x z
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
  | VObj c _ =>
      match class_of c with
      | Some k => match named (cls_name k ++ "::operator*") 0 with [(i, _)] => call i [r] | _ => undefined end
      | None => undefined
      end
  | _ => q <- pointed v ; ret (RLoc q)
  end.
(* new Node(args...): the allocation, then the constructor. *)
Definition make_node (sc : scope) (t : cty) (rs : list rv) : exec value :=
  match htyped sc t with
  | Some (RClass c) =>
      match class_of c with
      | Some k => match choose_function (named (cls_name k ++ "::constructor") (List.length rs)) rs with
                  | Some (i, _) => allocate refuse ;; r <- call i rs ; v <- read r ; a <- new_cell v ; ret (owner a)
                  | None => undefined
                  end
      | None => undefined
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
  | VObj c _ =>
      match class_of c with
      | Some k => match choose_function (named (cls_name k ++ "::" ++ m) (List.length rs)) rs with
                  | Some (i, _) => call i (r :: rs)
                  | None => undefined
                  end
      | None => undefined
      end
  | _ => undefined
  end.
Definition hcall_named (sc : scope) (env : henv) (f : string) (targs : list cty) (rs : list rv) : exec rv :=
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
  else if String.eqb f "std::make_unique" then
    match targs with [t] => v <- make_node sc t rs ; ret (RVal v) | _ => undefined end
  else
    match choose_function (function_named sc f (List.length rs)) rs with
    | Some (i, g) =>
        if String.eqb (fn_class g) "" || fn_static g then call i rs
        else match this_of env with Some p => call i (RLoc p :: rs) | None => undefined end
    | None =>
        match scoped_lookup (fun full => look (nm_classes N) full) sc f with
        | Some k => match choose_function (named (cls_name k ++ "::constructor") (List.length rs)) rs with
                    | Some (i, _) => call i rs
                    | None => undefined
                    end
        | None => undefined
        end
    end.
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
      else rs <- args es ; hcall_named sc env f targs rs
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

Fixpoint hstmt (sc : scope) (kind : result_kind) (current : option exception_kind) (env : henv)
    (s : stmt) (k : henv -> exec control) {struct s} : exec control :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => hstmt sc kind current env a (fun env => hstmt sc kind current env b k)
  | SBlock a => then_ (hstmt sc kind current env a (fun _ => ret CNext)) (k env)
  | SExpr e => _ <- heval sc env e ; k env
  | SDecl t x i =>
      match htyped sc t with
      | Some u => v <- hinit sc env u i ; local v (fun p => k ((x, HObj (declared u v) p) :: env))
      | None => undefined
      end
  | SBind _ xs e =>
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
      x <- hconstruct a rs ; y <- hconstruct b qs ; ret (VPair x y)
  | _, _ => hinit sc env t i
  end.
Fixpoint hinit_members (sc : scope) (env : henv) (this : place) (inits : list (string * init))
    (fields : list field) : exec unit :=
  match fields with
  | [] => ret tt
  | f :: fields =>
      match intern N (fld_name f), htyped sc (fld_type f) with
      | Some s, Some t =>
          v <- match assoc (fld_name f) inits with
               | Some i => hinit_member sc env t i
               | None => hinit sc [] t (fld_init f)
               end ;
          store false (member this s) v ;; hinit_members sc env this inits fields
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
                    hinit_members sc env this (fn_inits f) fields ;;
                    c <- hstmt sc (ByValue RUnit) None env body (fun _ => ret CNext) ;
                    _ <- returned (ByValue RUnit) c ;
                    v <- peek this ; ret (RVal v)))
           | None => undefined
           end
         else if String.eqb (fn_class f) "" || fn_static f then run [] args
         else match args with
              | this :: args => located this (fun p => run [("this", HLvalue RAny p)] args)
              | [] => undefined
              end)
  | _, _ => undefined
  end.

(* The implicit end of an object's lifetime: its destructor, then its members in reverse. *)
Definition destroy (p : place) : exec unit :=
  v <- peek p ;
  match v with
  | VObj c _ =>
      match class_of c with
      | Some k =>
          (match named (cls_name k ++ "::~") 0 with [(i, _)] => _ <- call i [RLoc p] ; ret tt | _ => ret tt end) ;;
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

(* The functions of a program, each call one deeper. *)
Fixpoint heap_at (P : program) (N : names) (layout : sym -> option (list (sym * rty * option value)))
    (refuse : nat -> nat -> bool) (inst : list (string * rty)) (width : Z) (less : precedes)
    (functions : list (positive * func)) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth =>
      match table_lookup i functions with
      | Some f => hrun P N layout refuse inst width less functions
                    (heap_at P N layout refuse inst width less functions depth) f args
      | None => undefined
      end
  end.
Definition heap_run (P : program) (N : names) (layout : sym -> option (list (sym * rty * option value)))
    (refuse : nat -> nat -> bool) (inst : list (string * rty)) (width : Z) (less : precedes)
    (functions : list (positive * func)) (i : positive) (args : list rv) : exec rv := fun d =>
  heap_at P N layout refuse inst width less functions d i args d.
