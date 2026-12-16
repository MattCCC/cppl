(* The meaning of the C++ subset: what running a function of a parsed program
   does on NativeCxxMachine.

   Everything the compiler decides (scopes, name lookup, aliases, the arity
   part of overload resolution, which names are members) is decided here on
   the tree alone, so for a fixed function the definition computes down to a
   plain machine computation. What needs the operand types (conversions, the
   rest of overload resolution, whether a generic lambda's `Node` is `Var`) is
   decided on the values, which carry their types. A form with no rule is
   undefined behavior here, never skipped.

   Operands and arguments are evaluated left to right and an assignment's
   right side first. FrameBuffer and OrderedTable are a vector and an ordered
   map at this level; their own sources are the subject of NativeCxxHeap. *)
From Stdlib Require Import ZArith List String Ascii Bool Arith FMapPositive.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

(* Dictionaries with string keys. *)
Fixpoint key_of (s : string) : positive :=
  match s with
  | EmptyString => 1
  | String (Ascii a b c d e f g h) s =>
      let bit (x : bool) (p : positive) := if x then xI p else xO p in
      bit a (bit b (bit c (bit d (bit e (bit f (bit g (bit h (key_of s))))))))
  end.
Definition dictionary (A : Type) := PositiveMap.t A.
Definition look {A} (d : dictionary A) (s : string) : option A := PositiveMap.find (key_of s) d.
(* The first entry of a name wins. *)
Definition dictionary_of {A} (l : list (string * A)) : dictionary A :=
  fold_right (fun e d => PositiveMap.add (key_of (fst e)) (snd e) d) (PositiveMap.empty A) l.
(* All the entries of a name, in order. *)
Definition groups_of {A} (l : list (string * A)) : dictionary (list A) :=
  fold_right (fun e d => PositiveMap.add (key_of (fst e))
                           (snd e :: match look d (fst e) with Some r => r | None => [] end) d) (PositiveMap.empty _) l.

Fixpoint deduplicate (l seen : list string) : list string :=
  match l with
  | [] => []
  | x :: l => if member_of x seen then deduplicate l seen else x :: deduplicate l (x :: seen)
  end.

(* "a::b::c" is looked up from a::b:: outwards. *)
Fixpoint prefixes_from (done rest : string) : list string :=
  match rest with
  | EmptyString => [done]
  | String a r => done :: prefixes_from (done ++ String a "") r
  end%list%string.
Fixpoint ends_with_colons (s : string) : bool :=
  match s with
  | EmptyString => false
  | String ":" (String ":" EmptyString) => true
  | String _ r => ends_with_colons r
  end.
Definition enclosing (name : string) : list string :=
  rev ("" :: filter ends_with_colons (prefixes_from "" name)).

Fixpoint first_some {A B} (f : A -> option B) (l : list A) : option B :=
  match l with [] => None | a :: l => match f a with Some b => Some b | None => first_some f l end end.

(* An object and a reference carry the type C++ gives them, RAny where it is
   not known here. *)
Inductive binding : Type :=
| BObj (t : rty) (p : place)              (* an object of this scope *)
| BRef (t : rty) (p : place)              (* a reference *)
| BFun (f : list rv -> exec rv)           (* a named lambda *)
| BType (t : rty)
| BTypeOf (p : place).                    (* std::decay_t<decltype(x)> *)
Definition environment := list (string * binding).

Record scope := Scope {
  sc_enclosing : list string;
  sc_class : string;
  sc_file : string;
  sc_templates : list string
}.

Inductive result_kind : Type := ByValue (t : rty) | ByReference.

Fixpoint is_reference (t : cty) : bool :=
  match t with TyRef _ | TyRRef _ => true | TyConst t | TyPack t => is_reference t | _ => false end.

Definition integer_names : list (string * ikind) :=
  [("bool", KBool); ("char", KChar); ("int", KI 32); ("unsigned", KU 32); ("unsigned int", KU 32);
   ("long", KI 64); ("long long", KI 64); ("unsigned long", KU 64); ("unsigned long long", KU 64);
   ("std::uint8_t", KU 8); ("std::uint16_t", KU 16); ("std::uint32_t", KU 32); ("std::uint64_t", KU 64);
   ("std::int8_t", KI 8); ("std::int16_t", KI 16); ("std::int32_t", KI 32); ("std::int64_t", KI 64);
   ("std::size_t", KU 64); ("std::ptrdiff_t", KI 64); ("__int128", KI 128); ("unsigned __int128", KU 128)].

(* Containers whose own classes are read at the heap level. *)
Definition container_classes : list string :=
  ["FrameBuffer"; "detail::OrderedTable"; "detail::OrderedTable::Node"; "detail::OrderedTable::const_iterator"].

Definition exception_named (c : string) : exception_kind :=
  match assoc c [("SubstitutionOverflow", SubstitutionFailure); ("InvalidBoxAccess", InvalidBoxFailure);
                 ("std::bad_variant_access", BadVariantAccess); ("std::bad_alloc", AllocationFailure)] with
  | Some e => e
  | None => OtherException
  end.
Definition catches (t : option cty) (e : exception_kind) : bool :=
  match t with
  | None => true
  | Some t =>
      (fix go t := match t with
       | TyConst t | TyRef t => go t
       | TyName c _ =>
           match exception_named c, e with
           | SubstitutionFailure, SubstitutionFailure | InvalidBoxFailure, InvalidBoxFailure
           | BadVariantAccess, BadVariantAccess | AllocationFailure, AllocationFailure => true
           | _, _ => false
           end
       | _ => false end) t
  end.

Definition library_methods : list (string * method) :=
  [("size", MSize); ("empty", MEmpty); ("push_back", MPushBack); ("emplace_back", MEmplaceBack);
   ("clear", MClear); ("reserve", MReserve); ("pop_back", MPopBack); ("front", MFront);
   ("begin", MBegin); ("end", MEnd); ("rbegin", MRBegin); ("rend", MREnd);
   ("has_value", MHasValue); ("error", MError); ("get", MGet); ("index", MIndex); ("reset", MReset)].

Definition is_lambda (i : init) : bool := match i with IEq (ELambda _ _ _ _) => true | _ => false end.

(* What the names of a program stand for, computed once. Every field, class and
   enumeration has a number; std::pair and its members have the first three. *)
Record names := Names {
  nm_syms : dictionary sym;
  nm_classes : dictionary class;
  nm_enums : dictionary enum;
  nm_aliases : dictionary cty;
  nm_enumerators : dictionary value }.
Fixpoint number {A} (l : list A) (i : positive) : list (A * positive) :=
  match l with [] => [] | x :: l => ((x, i) :: number l (Pos.succ i))%list end.
Definition names_of (P : program) : names :=
  let syms := dictionary_of (number (deduplicate (["std::pair"; "first"; "second"]
    ++ map cls_name (prg_classes P) ++ map enum_name (prg_enums P)
    ++ List.concat (map (fun c => map fld_name (cls_fields c)) (prg_classes P)))%list []) 1) in
  Names syms (dictionary_of (map (fun c => (cls_name c, c)) (prg_classes P)))
    (dictionary_of (map (fun e => (enum_name e, e)) (prg_enums P))) (dictionary_of (prg_aliases P))
    (dictionary_of (([("std::strong_ordering::less", VOrder Lt); ("std::strong_ordering::equal", VOrder Eq);
                      ("std::strong_ordering::greater", VOrder Gt); ("std::nullopt", VInit [])]
     ++ List.concat (map (fun e => match look syms (enum_name e) with
          | Some s => map (fun i => ((enum_name e ++ "::" ++ fst i)%string, VEnum s (Zpos (snd i) - 1))) (number (enum_items e) 1)
          | None => [] end) (prg_enums P)))%list)).

Section Program.

Variable P : program.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : nat -> nat -> bool.

Definition intern (s : string) : option sym := look (nm_syms N) s.
Definition scoped_lookup {A} (f : string -> option A) (sc : scope) (n : string) : option A :=
  first_some (fun p => f (p ++ n)) (sc_enclosing sc).

Fixpoint resolve (fuel : nat) (sc : scope) (t : cty) : option rty :=
  match fuel with
  | O => None
  | S fuel =>
      let go := resolve fuel sc in
      match t with
      | TyConst t | TyRef t | TyRRef t | TyPack t => go t
      | TyPtr _ => Some RPtr
      | TyAuto | TyDecl _ => Some RAny
      | TyNum _ => None
      | TyName n args =>
          if member_of n (sc_templates sc) then Some RAny
          else match assoc n integer_names with
          | Some k => Some (RInt k)
          | None =>
              if String.eqb n "void" then Some RUnit
              else if String.eqb n "std::string" || String.eqb n "std::string_view" then Some RStr
              else if String.eqb n "std::span" then Some RSpan
              else if String.eqb n "std::strong_ordering" then Some ROrder
              else if String.eqb n "std::shared_ptr" then Some RShared
              else if String.eqb n "std::unexpected" || String.eqb n "std::decay_t" then Some RAny
              else if member_of n ["std::vector"; "FrameBuffer"; "std::array"] then
                match args with a :: _ => option_map RVec (go a) | [] => Some RAny end
              else if String.eqb n "std::optional" then
                match args with [a] => option_map ROpt (go a) | _ => None end
              else if String.eqb n "std::unique_ptr" then
                match args with [a] => option_map RUniq (go a) | _ => None end
              else if String.eqb n "std::expected" then
                match args with
                | [a; b] => match go a, go b with Some a, Some b => Some (RExp a b) | _, _ => None end
                | _ => None
                end
              else if String.eqb n "std::pair" then
                match args with
                | [a; b] => match go a, go b with Some a, Some b => Some (RPair a b) | _, _ => None end
                | _ => Some (RPair RAny RAny)
                end
              else if String.eqb n "std::variant" then
                option_map RVariant ((fix all l := match l with
                  | [] => Some []
                  | a :: l => match go a, all l with Some a, Some l => Some (a :: l)%list | _, _ => None end end) args)
              else if member_of n ["std::map"; "detail::OrderedTable"] then
                match args with
                | a :: b :: rest =>
                    let order := match rest with [c] => Some (go c) | _ => None end in
                    match go a, go b, order with
                    | Some a, Some b, None => Some (RMap None a b)
                    | Some a, Some b, Some (Some (RClass c)) => Some (RMap (Some c) a b)
                    | _, _, _ => None
                    end
                | _ => None
                end
              else
                scoped_lookup (fun full =>
                  match look (nm_classes N) full, look (nm_enums N) full with
                  | Some _, _ => option_map RClass (intern full)
                  | None, Some _ => option_map REnum (intern full)
                  | None, None => match look (nm_aliases N) full with Some t => go t | None => None end
                  end) sc n
          end
      end
  end.
Definition resolved (sc : scope) (t : cty) : option rty := resolve 16 sc t.

(* A definition takes the default arguments its declaration gives. *)
Fixpoint same_type (a b : cty) : bool :=
  let all := fix all (xs ys : list cty) := match xs, ys with
    | [], [] => true | x :: xs, y :: ys => same_type x y && all xs ys | _, _ => false end in
  match a, b with
  | TyName n xs, TyName m ys => String.eqb n m && all xs ys
  | TyNum x, TyNum y => Z.eqb x y
  | TyConst x, TyConst y | TyRef x, TyRef y | TyRRef x, TyRRef y | TyPtr x, TyPtr y | TyPack x, TyPack y => same_type x y
  | TyAuto, TyAuto => true
  | TyDecl x, TyDecl y => String.eqb x y
  | _, _ => false
  end.
Fixpoint same_types (xs ys : list param) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => same_type (par_type x) (par_type y) && same_types xs ys
  | _, _ => false
  end.
Fixpoint merge_defaults (a b : list (option expr)) : list (option expr) :=
  match a, b with
  | x :: a, y :: b => (match x with Some _ => x | None => y end) :: merge_defaults a b
  | _, _ => a
  end%list.
Definition with_defaults (f : func) : func :=
  Func (fn_name f) (fn_file f) (fn_internal f) (fn_class f) (fn_static f) (fn_const f) (fn_noexcept f)
    (fn_template f) (fn_params f)
    (fold_left (fun ds g =>
       if String.eqb (fn_name g) (fn_name f) && same_types (fn_params g) (fn_params f)
       then merge_defaults ds (fn_defaults g) else ds) (prg_functions P) (fn_defaults f))
    (fn_return f) (fn_inits f) (fn_body f).

(* Functions are numbered in source order. *)
Fixpoint numbered (fs : list func) (i : positive) : list (positive * func) :=
  match fs with [] => [] | f :: fs => ((i, f) :: numbered fs (Pos.succ i))%list end.
Definition function_table : list (positive * func) := numbered (map with_defaults (prg_functions P)) 1.

Definition scope_of (f : func) : scope :=
  Scope (enclosing (fn_name f)) (fn_class f) (fn_file f) (fn_template f).
(* A constructor declared `= default` with parameters copies or moves memberwise;
   one without parameters makes the object its members' initializers give. *)
Definition defaulted_constructor (f : func) : bool :=
  String.eqb (fn_name f) (fn_class f ++ "::defaulted constructor").
Definition defined (f : func) : bool :=
  match fn_body f with
  | Some _ => true
  | None => defaulted_constructor f && negb (Nat.eqb (List.length (fn_params f)) 0)
  end.
Definition visible (sc : scope) (f : func) : bool :=
  negb (fn_internal f) || String.eqb (fn_file f) (sc_file sc).
Fixpoint required (ds : list (option expr)) : nat :=
  match ds with [] => 0 | None :: ds => S (required ds) | Some _ :: ds => required ds end.

(* How a parameter takes its argument. A forwarding reference, T&& of a
   template parameter T, takes any. *)
Inductive passing : Type := ByCopy | ByLvalue | ByConstRef | ByRvalue.
Definition passing_of (templates : list string) (t : cty) : passing :=
  match t with
  | TyRRef (TyName x []) => if member_of x templates then ByCopy else ByRvalue
  | TyRRef _ => ByRvalue
  | TyRef (TyConst _) => ByConstRef
  | TyRef _ => ByLvalue
  | _ => ByCopy
  end.
(* A candidate and its parameters, for what the arguments decide. *)
Definition candidate := (positive * list (rty * passing))%type.
Definition parameter_types (f : func) : list (rty * passing) :=
  map (fun p => (match resolved (scope_of f) (par_type p) with Some t => t | None => RUnit end,
                 passing_of (fn_template f) (par_type p))) (fn_params f).

(* What name lookup needs of every defined function, computed once. *)
Record signature := Signature {
  sg_function : func; sg_candidate : candidate; sg_required : nat; sg_arity : nat }.
Definition signature_table : list signature :=
  map (fun f => Signature (snd f) (fst f, parameter_types (snd f)) (required (fn_defaults (snd f)))
                  (List.length (fn_params (snd f))))
    (filter (fun f => defined (snd f)) function_table).
Definition takes (n : nat) (f : signature) : bool := Nat.leb (sg_required f) n && Nat.leb n (sg_arity f).

(* Member functions by name, then by class. *)
Definition member_names : list string :=
  deduplicate (map (fun f => last_component (fn_name f) "")
    (filter (fun f => negb (String.eqb (fn_class f) "")) (prg_functions P))) [].
Definition members_by_class (signatures : list signature) (m : string) : list (sym * list signature) :=
  List.concat (map (fun c =>
    if member_of (cls_name c) container_classes then []
    else match filter (fun f => String.eqb (fn_class (sg_function f)) (cls_name c)
                                && String.eqb (fn_name (sg_function f)) (cls_name c ++ "::" ++ m)) signatures,
               intern (cls_name c) with
         | (_ :: _) as fs, Some s => [(s, fs)]
         | _, _ => []
         end) (prg_classes P)).
Definition member_table (signatures : list signature) : list (string * list (sym * list signature)) :=
  map (fun m => (m, members_by_class signatures m)) member_names.

(* Everything name lookup needs, computed once for the program. *)
Definition users := list (sym * list candidate).
Record tables := Tables {
  functions : dictionary (list signature);
  members : dictionary (list (sym * list signature));
  functors : users;       (* the classes with operator(), and their overloads *)
  stars : users;          (* operator* *)
  arrows : users;         (* operator-> *)
  casts : users;          (* operator bool *)
  reference_fields : list string   (* names some class gives to a reference member *)
}.
Variable T : tables.

Definition visible_signatures (sc : scope) (full : string) (n : nat) : list signature :=
  filter (fun f => takes n f && visible sc (sg_function f))
    (match look (functions T) full with Some fs => fs | None => [] end).
Definition candidates (sc : scope) (full : string) (n : nat) : list candidate :=
  map sg_candidate (visible_signatures sc full n).
Definition scoped_signatures (sc : scope) (name : string) (n : nat) : list signature :=
  let found name := scoped_lookup (fun full => match visible_signatures sc full n with [] => None | cs => Some cs end) sc name in
  match found name with
  | Some cs => cs
  | None => match look (nm_aliases N) name with
            | Some (TyName full _) => visible_signatures sc full n
            | _ => []
            end
  end.
Definition scoped_candidates (sc : scope) (name : string) (n : nat) : list candidate :=
  map sg_candidate (scoped_signatures sc name n).

Fixpoint for_class {A} (c : sym) (l : list (sym * A)) : option A :=
  match l with [] => None | (d, a) :: l => if Pos.eqb c d then Some a else for_class c l end.
Definition member_signatures (c : sym) (m : string) : list signature :=
  match look (members T) m with
  | Some cs => match for_class c cs with Some fs => fs | None => [] end
  | None => []
  end.
Definition class_functions (c : sym) (m : string) (n : nat) : list candidate :=
  map sg_candidate (filter (takes n) (member_signatures c m)).
(* Every class with such a member. *)
Definition member_functions (m : string) (n : nat) : users :=
  match look (members T) m with
  | Some cs => List.concat (map (fun c => match filter (takes n) (snd c) with
                                          | [] => [] | fs => [(fst c, map sg_candidate fs)] end) cs)
  | None => []
  end.

Definition fields_of_class (c : string) : list field :=
  match look (nm_classes N) c with Some c => cls_fields c | None => [] end.

Definition enumerator (sc : scope) (name : string) : option value := scoped_lookup (look (nm_enumerators N)) sc name.

(* Running another function, by number. *)
Variable call : positive -> list rv -> exec rv.

Definition fits (t : rty) (v : value) : bool :=
  has_type t v || match t, v with RSpan, VVec _ _ => true | _, _ => false end.
Definition converts (t : rty) (v : value) : bool :=
  fits t v || match coerce layout conversion_depth t v with Some _ => true | None => false end.
(* An lvalue binds no rvalue reference and an rvalue no reference to non-const;
   for an rvalue, a reference to const is the worse match. *)
Definition binds (q : passing) (r : rv) : bool :=
  match q, r with ByRvalue, RLoc _ | ByLvalue, (RVal _ | RMove _) => false | _, _ => true end.
Definition binds_best (q : passing) (r : rv) : bool :=
  match q, r with ByConstRef, (RVal _ | RMove _) => false | _, _ => binds q r end.
Fixpoint all_args (f : rty -> passing -> rv -> value -> bool) (ts : list (rty * passing)) (rs : list rv)
    (vs : list value) : bool :=
  match ts, rs, vs with
  | t :: ts, r :: rs, v :: vs => f (fst t) (snd t) r v && all_args f ts rs vs
  | _, _, _ => true
  end.
Fixpoint argument_values (rs : list rv) : exec (list value) :=
  match rs with
  | [] => ret []
  | r :: rs => v <- match r with RVal v => ret v | RLoc p | RMove p => peek p end ;
               vs <- argument_values rs ; ret (v :: vs)
  end%list.
Definition choose (cs : list candidate) (args : list rv) : exec positive :=
  match cs with
  | [] => undefined
  | [c] => ret (fst c)
  | _ => vs <- argument_values args ;
         match find (fun c => all_args (fun t q r v => has_type t v && binds_best q r) (snd c) args vs) cs with
         | Some c => ret (fst c)
         | None =>
             match find (fun c => all_args (fun t q r v => has_type t v && binds q r) (snd c) args vs) cs with
             | Some c => ret (fst c)
             | None => match filter (fun c => all_args (fun t q r v => converts t v && binds q r) (snd c) args vs) cs with
                       | [c] => ret (fst c) | _ => undefined end
             end
         end
  end.
Definition invoke (cs : list candidate) (args : list rv) : exec rv :=
  match cs with [c] => call (fst c) args | _ => i <- choose cs args ; call i args end.
Definition invoke_method (cs : list candidate) (object : rv) (args : list rv) : exec rv :=
  match cs with [c] => call (fst c) (object :: args) | _ => i <- choose cs args ; call i (object :: args) end.

Definition truth (us : users) (r : rv) : exec bool :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with
                | Some cs => r <- invoke_method cs r [] ; w <- read r ; truthy w | None => undefined end
  | _ => truthy v
  end.
Definition dereference (us : users) (r : rv) : exec rv :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with Some cs => invoke_method cs r [] | None => undefined end
  | _ => q <- pointee r ; ret match r with RMove _ => RMove q | _ => RLoc q end
  end.
Definition arrow (us : users) (r : rv) : exec rv :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with
                | Some cs => a <- invoke_method cs r [] ; q <- pointee a ; ret (RLoc q) | None => undefined end
  | _ => q <- pointee r ; ret (RLoc q)
  end.
Definition field_access (reference : bool) (f : sym) (r : rv) : exec rv :=
  let through (p : place) (plain : rv) :=
    if reference then v <- peek (member p f) ; ret match v with VRef q => RLoc q | _ => plain end else ret plain in
  match r with
  | RVal (VObj _ fs) => match field_get f fs with
                        | Some (VRef q) => ret (RLoc q)
                        | Some v => ret (RVal v) | None => undefined end
  | RVal _ => undefined
  | RLoc p => through p (RLoc (member p f))
  | RMove p => through p (RMove (member p f))
  end.

Definition map_order (us : users) (o : option sym) : precedes :=
  match o with
  | None => natural_order
  | Some c => fun a b =>
      match for_class c us with
      | Some cs => r <- invoke_method cs (RVal (VObj c [])) [RVal a; RVal b] ; v <- read r ; truthy v
      | None => undefined
      end
  end.
Definition with_order {A} (us : users) (p : place) (k : precedes -> exec A) : exec A :=
  m <- as_map p ; k (map_order us (fst (fst (fst m)))).
Definition index_any (us : users) (r i : rv) : exec rv :=
  v <- read r ;
  match v, r with
  | VMap _ _ _ _, (RLoc p | RMove p) => key <- obtain refuse i ; with_order us p (fun less => map_subscript refuse layout less p key)
  | _, _ => n <- read i ; subscript r n
  end.
Definition map_method (us : users) (m : string) (object : rv) (args : list rv) : exec rv :=
  located object (fun p =>
    with_order us p (fun less =>
      match args with
      | [a] => key <- obtain refuse a ;
               if String.eqb m "find" then map_find layout less p key
               else if String.eqb m "erase" then map_erase layout less p key else undefined
      | [a; b] => key <- obtain refuse a ; v <- obtain refuse b ; map_emplace refuse layout less p key (ret v)
      | [a; b; c] => key <- obtain refuse a ; v <- obtain refuse b ; w <- obtain refuse c ;
                     map_emplace refuse layout less p key (ret (VInit [v; w]))
      | _ => undefined
      end)).
Definition library_method (us : users) (m : string) (object : rv) (args : list rv) : exec rv :=
  if member_of m ["find"; "erase"; "emplace"; "try_emplace"] then map_method us m object args
  else match assoc m library_methods with
       | Some k => call_method refuse layout k object args | None => undefined end.
(* A member call: of the program's class, or of the library. *)
Definition method_call (us : users) (library : rv -> list rv -> exec rv)
    (object : rv) (args : list rv) : exec rv :=
  match us with
  | [] => library object args
  | _ =>
      v <- match object with RVal v => ret v | RLoc p | RMove p => peek p end ;
      match v with
      | VObj c _ => match for_class c us with
                    | Some cs => invoke_method cs object args | None => undefined end
      | _ => library object args
      end
  end.

(* T(args) and T{args}. *)
Definition constructors (t : rty) (n : nat) : list candidate :=
  match t with
  | RClass c => class_functions c "constructor" n ++ class_functions c "defaulted constructor" n
  | _ => []
  end.
Definition construct (own : list candidate) (t : rty) (braces : bool) (args : list rv) : exec value :=
  match own with
  | (_ :: _) as cs => r <- invoke cs args ; read r
  | [] =>
      match args with
      | [] => of_option (blank layout 8 t)
      | [a] => match braces, t with
               | true, RSpan => into refuse layout t a
               | true, _ => v <- obtain refuse a ; initialize refuse layout t (VInit [v])
               | false, _ => into refuse layout t a
               end
      | _ => vs <- (fix go rs := match rs with
               | [] => ret []
               | r :: rs => v <- obtain refuse r ; vs <- go rs ; ret (v :: vs)%list end) args ;
             initialize refuse layout t (VInit vs)
      end
  end.

Definition library_function (f : string) (targs : list (option rty)) (args : list rv) : exec rv :=
  let value m := v <- m ; ret (RVal v) in
  let named g := String.eqb f g in
  match args with
  | [a] =>
      if named "std::move" || named "std::forward" then
        ret match a with RLoc p => RMove p | _ => a end
      else if named "std::addressof" then
        match a with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
      else if named "std::back_inserter" then
        match a with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
      else if named "std::holds_alternative" then
        match targs with [Some t] => b <- holds t a ; ret (RVal (VBool b)) | _ => undefined end
      else if named "std::get_if" then match targs with [Some t] => get_if t a | _ => undefined end
      else if named "std::get" then match targs with [Some t] => get_alternative t a | _ => undefined end
      else if named "std::unexpected" then value (v <- obtain refuse a ; ret (VUnexpected v))
      else if named "std::to_string" then value (v <- read a ; to_string refuse v)
      else if named "std::make_unique" then
        match targs with [Some t] => value (make_unique refuse layout t a) | _ => undefined end
      else if named "std::bit_width" then value (v <- read a ; bit_width v)
      else if named "std::is_eq" then value (v <- read a ; ordering (fun c => match c with Eq => true | _ => false end) v)
      else if named "std::is_neq" then value (v <- read a ; ordering (fun c => match c with Eq => false | _ => true end) v)
      else if named "std::is_lt" then value (v <- read a ; ordering (fun c => match c with Lt => true | _ => false end) v)
      else if named "std::is_gt" then value (v <- read a ; ordering (fun c => match c with Gt => true | _ => false end) v)
      else if named "std::is_lteq" then value (v <- read a ; ordering (fun c => match c with Gt => false | _ => true end) v)
      else undefined
  | [a; b] =>
      if named "std::min" || named "std::max" then
        x <- read a ; y <- read b ;
        match targs with
        | [Some t] => x <- of_option (coerce layout conversion_depth t x) ;
                      y <- of_option (coerce layout conversion_depth t y) ; value (extremum (named "std::max") x y)
        | _ => value (extremum (named "std::max") x y)
        end
      else if named "std::swap" then swap a b
      else undefined
  | [a; b; c] =>
      let overflow op := value (x <- read a ; y <- read b ; z <- read c ; overflowing op x y z) in
      if named "__builtin_add_overflow" then overflow BAdd
      else if named "__builtin_sub_overflow" then overflow BSub
      else if named "__builtin_mul_overflow" then overflow BMul
      else undefined
  | [] =>
      if named "std::make_shared" then value (make_shared refuse)
      else if named "std::numeric_limits::max" then
        match targs with [Some t] => value (limit_max t) | _ => undefined end
      else undefined
  | _ => undefined
  end.
Definition is_library (f : string) : bool :=
  match NativeCxxLexer.strip_prefix "std::" f, NativeCxxLexer.strip_prefix "__builtin_" f with
  | None, None => false | _, _ => true end.

Fixpoint unrolled (n : nat) (body : (list rv -> exec rv) -> list rv -> exec rv) : list rv -> exec rv :=
  match n with
  | O => fun _ => diverge
  | S n => body (unrolled n body)
  end.
(* The function that is passed to itself: `self(self, ...)` is one call deeper. *)
Definition recursive (body : (list rv -> exec rv) -> list rv -> exec rv) (args : list rv) : exec rv := fun d =>
  unrolled d body args d.

(* [lex.icon]: an unsuffixed literal from 2^32 to 2^63 is long in every base.
   From 2^31 to 2^32, and from 2^63, its type depends on the base, which the
   tree does not keep: it has no value. *)
Definition literal_value (z : Z) (s : lit_suffix) : option value :=
  match s with
  | SufNone => if (z <? 2 ^ 31)%Z then Some (VInt (KI 32) z)
               else if (2 ^ 32 <=? z)%Z && (z <? 2 ^ 63)%Z then Some (VInt (KI 64) z) else None
  | SufU => if (z <? 2 ^ 32)%Z then Some (VInt (KU 32) z) else if (z <? 2 ^ 64)%Z then Some (VInt (KU 64) z) else None
  | SufL => if (z <? 2 ^ 63)%Z then Some (VInt (KI 64) z) else None
  | SufUL => if (z <? 2 ^ 64)%Z then Some (VInt (KU 64) z) else None
  end.

Definition finish (kind : result_kind) (r : rv) : exec control :=
  match kind with
  | ByValue t => v <- into refuse layout t r ; ret (CReturn (RVal v))
  | ByReference => match r with RLoc p | RMove p => ret (CReturn (RLoc p)) | RVal _ => undefined end
  end.
Definition kind_of (sc : scope) (t : cty) : option result_kind :=
  if is_reference t then Some ByReference else option_map ByValue (resolved sc t).
Definition returned (kind : result_kind) (c : control) : exec rv :=
  match c, kind with
  | CReturn r, _ => ret r
  | CNext, ByValue RUnit => ret (RVal VUnit)
  | _, _ => undefined
  end.

(* Bind an argument or an initializer to a name of declared type t. *)
Definition declare {A} (sc : scope) (t : cty) (x : string) (r : rv) (env : environment)
    (k : environment -> exec A) : exec A :=
  match resolved sc t with
  | None => undefined
  | Some u =>
      if is_reference t then bind_reference refuse layout u r (fun p => k ((x, BRef u p) :: env)%list)
      else
        let bind r := v <- into refuse layout u r ; with_cell v (fun p => k ((x, BObj u p) :: env)%list) in
        (* A span over a temporary vector: the vector lives as long as the span. *)
        match u, r with
        | RSpan, RVal (VVec _ _ as w) => with_cell w (fun q => bind (RLoc q))
        | _, _ => bind r
        end
  end.
Fixpoint bind_names {A} (xs : list string) (ps : list place) (env : environment)
    (k : environment -> exec A) : exec A :=
  match xs, ps with
  | [], [] => k env
  | x :: xs, p :: ps => bind_names xs ps ((x, BRef RAny p) :: env)%list k
  | _, _ => undefined
  end.
Definition declare_names {A} (sc : scope) (t : cty) (xs : list string) (r : rv) (env : environment)
    (k : environment -> exec A) : exec A :=
  let parts p := ps <- members_of p ; bind_names xs ps env k in
  if is_reference t then bind_reference refuse layout RAny r parts
  else v <- obtain refuse r ; with_cell v parts.

Definition destructor (t : rty) : list candidate :=
  match t with
  | RClass c => class_functions c "~" 0
  | _ => []
  end.
Definition with_object {A} (t : rty) (v : value) (k : place -> exec A) : exec A :=
  with_cell v (fun p =>
    match destructor t with
    | [] => k p
    | cs => destroying (_ <- invoke_method cs (RLoc p) [] ; ret tt) (k p)
    end).

Definition this_place (env : environment) : option place :=
  match assoc "this" env with Some (BRef _ p) => Some p | _ => None end.

Definition variable_named (sc : scope) (env : environment) (x : string) : exec rv :=
  match assoc x env with
  | Some (BObj _ p) | Some (BRef _ p) => ret (RLoc p)
  | Some _ => undefined
  | None =>
      if existsb (fun f => String.eqb (fld_name f) x) (fields_of_class (sc_class sc)) then
        match this_place env, intern x with
        | Some p, Some f => field_access (member_of x (reference_fields T)) f (RLoc p)
        | _, _ => undefined
        end
      else match enumerator sc x with
      | Some v => ret (RVal v)
      | None => match scoped_lookup global sc x with Some v => ret (RVal v) | None => undefined end
      end
  end.

Fixpoint bind_params {A} (sc : scope) (ps : list param) (args : list rv) (env : environment)
    (k : environment -> exec A) : exec A :=
  match ps, args with
  | [], [] => k env
  | p :: ps, a :: args => declare sc (par_type p) (par_name p) a env (fun env => bind_params sc ps args env k)
  | _, _ => undefined
  end.

Definition drops_self (env : environment) (e : expr) : bool :=
  match e with EId x _ => match assoc x env with Some (BFun _) => true | _ => false end | _ => false end.

Definition local_type (sc : scope) (env : environment) (t : cty) : option rty :=
  match match t with TyName n [] => assoc n env | _ => None end with
  | Some (BTypeOf _) => Some RAny     (* initialized by a value of that class *)
  | Some (BType u) => Some u
  | _ => resolved sc t
  end.
(* Type arguments; `Node` is the class of the object it was taken from. *)
Fixpoint type_arguments {A} (sc : scope) (env : environment) (ts : list cty) (k : list (option rty) -> exec A) : exec A :=
  match ts with
  | [] => k []
  | t :: ts =>
      match match t with TyName n [] => assoc n env | _ => None end with
      | Some (BTypeOf p) =>
          v <- peek p ;
          type_arguments sc env ts (fun us => k (match v with VObj c _ => Some (RClass c) | _ => None end :: us))
      | Some (BType u) => type_arguments sc env ts (fun us => k (Some u :: us))
      | _ => type_arguments sc env ts (fun us => k (resolved sc t :: us))
      end
  end%list.

(* The type C++ gives an expression, where it is known here: from the declared
   types of objects, members and functions, and the built-in operators. None
   where it is not. The class of an object is its declared one, but an element
   or pointee keeps an arithmetic type only up to conversions this semantics
   does not make, so only a type that is not arithmetic is taken from it. *)
Definition definite (t : rty) : option rty := match t with RAny => None | _ => Some t end.
Definition non_arithmetic (t : rty) : option rty :=
  match t with RAny | RInt _ | REnum _ => None | _ => Some t end.
Definition arithmetic_type (t : option rty) : bool :=
  match t with Some (RInt _) | Some (REnum _) => true | _ => false end.
Fixpoint rty_eqb (a b : rty) : bool :=
  let all := fix all (xs ys : list rty) := match xs, ys with
    | [], [] => true | x :: xs, y :: ys => rty_eqb x y && all xs ys | _, _ => false end in
  match a, b with
  | RInt k, RInt l => ikind_eqb k l
  | REnum x, REnum y | RClass x, RClass y => Pos.eqb x y
  | RStr, RStr | RPtr, RPtr | RSpan, RSpan | RShared, RShared | ROrder, ROrder | RUnit, RUnit => true
  | RPair a c, RPair b d | RExp a c, RExp b d => rty_eqb a b && rty_eqb c d
  | RVec a, RVec b | ROpt a, ROpt b | RUniq a, RUniq b => rty_eqb a b
  | RMap o a c, RMap q b d =>
      match o, q with Some o, Some q => Pos.eqb o q | None, None => true | _, _ => false end
      && rty_eqb a b && rty_eqb c d
  | RVariant xs, RVariant ys => all xs ys
  | _, _ => false
  end%list.

Definition class_of_sym (c : sym) : option class :=
  find (fun k => match intern (cls_name k) with Some s => Pos.eqb s c | None => false end)
    (map snd (PositiveMap.elements (nm_classes N))).
Definition class_scope (k : class) : scope := Scope (enclosing (cls_name k ++ "::")) (cls_name k) "" (cls_template k).
Definition static_field (k : class) (f : string) : option rty :=
  match find (fun x => String.eqb (fld_name x) f) (cls_fields k) with
  | Some x => match resolved (class_scope k) (fld_type x) with
              | Some t => if is_reference (fld_type x) then non_arithmetic t else definite t
              | None => None
              end
  | None => None
  end.
Definition static_member (t : rty) (f : string) : option rty :=
  match t with
  | RClass c => match class_of_sym c with Some k => static_field k f | None => None end
  | RPair a b => if String.eqb f "first" then definite a else if String.eqb f "second" then definite b else None
  | _ => None
  end.
Definition static_value (v : value) : option rty :=
  match v with
  | VInt KLiteral _ => None
  | VInt k _ => Some (RInt k)
  | VEnum e _ => Some (REnum e)
  | VStr _ => Some RStr
  | VObj c _ => if Pos.eqb c s_pair then None else Some (RClass c)
  | _ => None
  end.
(* The return type that all the candidates of a call agree on. *)
Definition static_return (g : signature) : option rty :=
  let f := sg_function g in
  match resolved (scope_of f) (fn_return f) with
  | Some t => if is_reference (fn_return f) then non_arithmetic t else definite t
  | None => None
  end.
Fixpoint static_returns (gs : list signature) : option rty :=
  match gs with
  | [] => None
  | [g] => static_return g
  | g :: gs => match static_return g, static_returns gs with
               | Some t, Some u => if rty_eqb t u then Some t else None
               | _, _ => None
               end
  end.
Definition static_library (f : string) (argument : option rty) : option rty :=
  if String.eqb f "std::move" || String.eqb f "std::forward" then argument
  else if String.eqb f "std::bit_width" then Some (RInt (KI 32))
  else if member_of f ["std::is_eq"; "std::is_neq"; "std::is_lt"; "std::is_gt"; "std::is_lteq"; "std::holds_alternative"]
  then Some (RInt KBool)
  else if String.eqb f "std::to_string" then Some RStr
  else None.
(* [expr.cond]/7: the type of a conditional. *)
Definition conditional_type (a b : option rty) : option rty :=
  match a, b with
  | Some (RInt k), Some (RInt l) => if ikind_eqb k l then a else option_map RInt (both k l)
  | Some t, Some u => if rty_eqb t u then a else None
  | _, _ => None
  end.

Fixpoint static_type (sc : scope) (env : environment) (e : expr) {struct e} : option rty :=
  let go := static_type sc env in
  let named x := match enumerator sc x with
    | Some v => static_value v
    | None => match scoped_lookup global sc x with Some v => static_value v | None => None end
    end in
  match e with
  | EInt z s => match literal_value z s with Some v => static_value v | None => None end
  | EBool _ => Some (RInt KBool)
  | EChr _ => Some (RInt KChar)
  | EStr _ => Some RStr
  | ENull | EThis => Some RPtr
  | EId x _ =>
      if String.eqb x "std::is_same_v" then Some (RInt KBool)
      else match assoc x env with
      | Some (BObj t _) | Some (BRef t _) => definite t
      | Some _ => None
      | None =>
          match look (nm_classes N) (sc_class sc) with
          | Some k => if existsb (fun f => String.eqb (fld_name f) x) (cls_fields k) then static_field k x else named x
          | None => named x
          end
      end
  | EMember a f => match go a with Some t => static_member t f | None => None end
  | EArrow a f =>
      match go a with
      | Some (ROpt t) | Some (RUniq t) | Some (RExp t _) => static_member t f
      | _ => None
      end
  | EIndex a _ =>
      match go a with
      | Some (RVec t) | Some (RMap _ _ t) => non_arithmetic t
      | Some RStr => Some (RInt KChar)
      | _ => None
      end
  | EBraced t _ | ECast t _ => match resolved sc t with Some u => definite u | None => None end
  | EUn UDeref a =>
      match go a with
      | Some (ROpt t) | Some (RUniq t) | Some (RExp t _) => non_arithmetic t
      | _ => None
      end
  | EUn UAddr _ => Some RPtr
  | EUn UNot _ => Some (RInt KBool)
  | EUn (UPreInc | UPreDec) a => go a
  | EUn (UNeg | UCompl) a => match go a with Some (RInt k) => option_map RInt (promote k) | _ => None end
  | EBin (BLogAnd | BLogOr | BEq | BNe | BLt | BLe | BGt | BGe) _ _ => Some (RInt KBool)
  | EBin BSpaceship _ _ => Some ROrder
  | EBin (BShl | BShr) a _ => match go a with Some (RInt k) => option_map RInt (promote k) | _ => None end
  | EBin op a b =>
      match go a, go b with
      | Some (RInt k), Some (RInt l) => option_map RInt (both k l)
      | Some RStr, Some RStr => match op with BAdd => Some RStr | _ => None end
      | _, _ => None
      end
  | EAssign a _ | EOpAssign _ a _ => go a
  | ECond _ a b => conditional_type (go a) (go b)
  | ECall (EId f targs) es =>
      match assoc f env with
      | Some _ => None
      | None =>
          if String.eqb f "std::visit" || String.eqb f "std::ranges::merge" then None
          else if is_library f && negb (String.eqb f "std::string") then
            match es with [a] => static_library f (go a) | _ => None end
          else match resolved sc (TyName f targs) with
          | Some t => definite t
          | None =>
              let n := List.length es in
              let mine := match intern (sc_class sc) with Some c => member_signatures c f | None => [] end in
              if existsb (fun _ => true) mine then static_returns (filter (takes n) mine)
              else static_returns (scoped_signatures sc f n)
          end
      end
  | EList _ | ECall _ _ | EExpand _ | ELambda _ _ _ _ => None
  end.

(* The type an object declared `auto x = e` has. *)
Definition declared_type (sc : scope) (env : environment) (t : rty) (i : init) : rty :=
  match t, i with
  | RAny, IEq e => match static_type sc env e with Some u => u | None => RAny end
  | _, _ => t
  end.

(* The value category of an expression ([basic.lval]), where it is known here.
   A string literal is the std::string it gives, as in static_type. *)
Inductive category : Type := Prvalue | Lvalue | Xvalue.
Definition category_eqb (a b : category) : bool :=
  match a, b with Prvalue, Prvalue | Lvalue, Lvalue | Xvalue, Xvalue => true | _, _ => false end.
Fixpoint category_of_type (t : cty) : category :=
  match t with
  | TyRef _ => Lvalue
  | TyRRef _ => Xvalue
  | TyConst t | TyPack t => category_of_type t
  | _ => Prvalue
  end.
(* The category of a call that all the candidates agree on. *)
Fixpoint static_categories (gs : list signature) : option category :=
  match gs with
  | [] => None
  | [g] => Some (category_of_type (fn_return (sg_function g)))
  | g :: gs => match static_categories gs with
               | Some c => if category_eqb (category_of_type (fn_return (sg_function g))) c then Some c else None
               | None => None
               end
  end.
(* A part of an object that is not a reference: an lvalue of an lvalue, else an xvalue. *)
Definition part_category (object : option category) : option category :=
  match object with Some Lvalue => Some Lvalue | Some _ => Some Xvalue | None => None end.
Definition library_category (f : string) (argument : option category) : option category :=
  if String.eqb f "std::move" then Some Xvalue
  else if String.eqb f "std::get" then part_category argument
  else if String.eqb f "std::min" || String.eqb f "std::max" then Some Lvalue
  else if String.eqb f "std::forward" then None
  else Some Prvalue.
Definition library_method_category (m : string) (object : option category) : option category :=
  if String.eqb m "front" then Some Lvalue
  else if String.eqb m "error" then part_category object
  else if member_of m (["find"; "erase"; "emplace"; "try_emplace"] ++ map fst library_methods) then Some Prvalue
  else None.
(* A member call goes to the program's class of the object, else to the library. *)
Definition method_category (object : option rty) (own : option category) (m : string) (n : nat) : option category :=
  match member_functions m n, object with
  | [], _ | _, Some (RInt _ | REnum _ | RStr | RVec _ | ROpt _ | RExp _ _ | RMap _ _ _ | RUniq _ | RSpan) =>
      library_method_category m own
  | _, Some (RClass c) => static_categories (filter (takes n) (member_signatures c m))
  | _, _ => None
  end.
(* [expr.cond]/5-6: glvalues of one category and type give a glvalue of it,
   everything else a prvalue. Types not known here are taken to agree. *)
Definition conditional_category (ta tb : option rty) (ca cb : option category) : option category :=
  match ca, cb with
  | Some Prvalue, _ | _, Some Prvalue => Some Prvalue
  | Some x, Some y =>
      let different := match ta, tb with Some t, Some u => negb (rty_eqb t u) | _, _ => false end in
      if category_eqb x y && negb different then ca else Some Prvalue
  | _, _ => None
  end.

Fixpoint static_category (sc : scope) (env : environment) (e : expr) {struct e} : option category :=
  let go := static_category sc env in
  let type := static_type sc env in
  let named x := match enumerator sc x with
    | Some (VOrder _) => Some Lvalue    (* a static member of std::strong_ordering *)
    | Some _ => Some Prvalue            (* an enumerator, or std::nullopt: converted to the other arm's type *)
    | None => match scoped_lookup global sc x with Some _ => Some Lvalue | None => None end
    end in
  match e with
  | EInt _ _ | EBool _ | EChr _ | EStr _ | ENull | EThis | EBraced _ _ | ELambda _ _ _ _ => Some Prvalue
  | EUn (UAddr | UNot | UNeg | UCompl) _ | EBin _ _ _ => Some Prvalue
  | EUn (UPreInc | UPreDec) _ | EAssign _ _ | EOpAssign _ _ _ | EArrow _ _ | EIndex _ _ => Some Lvalue
  | ECast t _ => Some (category_of_type t)
  | EId x _ =>
      if String.eqb x "std::is_same_v" then Some Prvalue
      else match assoc x env with
      | Some (BObj _ _) | Some (BRef _ _) => Some Lvalue
      | Some _ => None
      | None => if existsb (fun f => String.eqb (fld_name f) x) (fields_of_class (sc_class sc)) then Some Lvalue
                else named x
      end
  | EMember a f =>
      match go a, type a with
      | Some Lvalue, _ => Some Lvalue
      | Some _, Some (RClass c) =>
          match option_map cls_fields (class_of_sym c) with
          | Some fs => match find (fun x => String.eqb (fld_name x) f) fs with
                       | Some x => if is_reference (fld_type x) then Some Lvalue else Some Xvalue
                       | None => None
                       end
          | None => None
          end
      | _, _ => None
      end
  | EUn UDeref a =>
      match type a, go a with
      | Some (RPtr | RUniq _ | RShared), _ => Some Lvalue
      | Some (ROpt _ | RExp _ _), c => part_category c
      | Some (RClass c), _ => static_categories (filter (takes 0) (member_signatures c "operator*"))
      | None, Some Lvalue =>
          (* of an lvalue the library gives one, and so must every operator* of the program *)
          match List.concat (map (fun u => filter (takes 0) (snd u))
                  match look (members T) "operator*" with Some us => us | None => [] end) with
          | [] => Some Lvalue
          | gs => match static_categories gs with Some Lvalue => Some Lvalue | _ => None end
          end
      | _, _ => None
      end
  | ECond _ a b => conditional_category (type a) (type b) (go a) (go b)
  | ECall (EId f targs) es =>
      match assoc f env with
      | Some _ => None
      | None =>
          if String.eqb f "std::visit" || String.eqb f "std::ranges::merge" then None
          else if is_library f && negb (String.eqb f "std::string") then
            library_category f (match es with [a] => go a | _ => None end)
          else match resolved sc (TyName f targs) with
          | Some _ => Some Prvalue
          | None =>
              let n := List.length es in
              let mine := match intern (sc_class sc) with Some c => member_signatures c f | None => [] end in
              if existsb (fun _ => true) mine then static_categories (filter (takes n) mine)
              else static_categories (scoped_signatures sc f n)
          end
      end
  | ECall (EMember a m) es => method_category (type a) (go a) m (List.length es)
  | ECall (EArrow a m) es =>
      method_category (match type a with Some (ROpt t | RUniq t | RExp t _) => Some t | _ => None end)
        (Some Lvalue) m (List.length es)
  | EList _ | ECall _ _ | EExpand _ => None
  end.

(* What [expr.cond] does to the arm it takes, given the types of both arms. *)
Inductive arm_rule : Type :=
| ArmSame                         (* no conversion: one type, or neither is arithmetic *)
| ArmConvert (from to : ikind)    (* the usual arithmetic conversions *)
| ArmValue (v : value)            (* a literal, converted already *)
| ArmUnknown                      (* a type not known here: only a value that is not arithmetic *)
| ArmRefused.
Definition arm_literal (e : expr) : option Z :=
  match e with EInt z _ | EChr z => Some z | EBool b => Some (Z.b2z b) | _ => None end.
Definition arm_rule_of (e : expr) (mine other : option rty) : arm_rule :=
  match mine, other with
  | Some (RInt k), Some (RInt l) =>
      if ikind_eqb k l then ArmSame
      else match both k l, arm_literal e with
           | Some c, Some z => ArmValue (VInt c (convert c z))
           | Some c, None => if ikind_eqb k c then ArmSame else ArmConvert k c
           | None, _ => ArmRefused
           end
  | Some (REnum x), Some (REnum y) => if Pos.eqb x y then ArmSame else ArmRefused
  | Some _, Some _ => if arithmetic_type mine || arithmetic_type other then ArmRefused else ArmSame
  | _, _ => if arithmetic_type mine || arithmetic_type other then ArmRefused else ArmUnknown
  end.
(* The arm taken becomes of the conditional's category: a glvalue arm of a
   prvalue conditional is copied or moved from. A prvalue is a value here, so
   an arm of a category not known here is copied too; where the conditional's
   category is not known, only a value is taken. *)
Inductive arm_copy : Type := CopyNone | CopyValue | CopyUnknown.
Definition arm_copy_of (mine other : option rty) (ca cb : option category) : arm_copy :=
  match ca, conditional_category mine other ca cb with
  | Some Prvalue, _ => CopyNone
  | _, Some Prvalue => CopyValue
  | Some _, Some _ => CopyNone
  | _, _ => CopyUnknown
  end.
Definition take_arm (rule : arm_rule) (copy : arm_copy) (m : exec rv) : exec rv :=
  let settle (r : rv) :=
    match copy, r with
    | CopyNone, _ | CopyUnknown, RVal _ => ret r
    | CopyValue, _ => v <- obtain refuse r ; ret (RVal v)
    | CopyUnknown, _ => undefined
    end in
  match rule with
  | ArmSame => match copy with CopyNone => m | _ => r <- m ; settle r end
  | ArmValue v => ret (RVal v)
  | ArmConvert k c =>
      r <- m ; v <- read r ;
      match v with VInt l z => if ikind_eqb k l then ret (RVal (VInt c (convert c z))) else undefined | _ => undefined end
  | ArmUnknown =>
      r <- m ; v <- match r with RVal v => ret v | RLoc p | RMove p => peek p end ;
      match v with VInt _ _ | VEnum _ _ | VUninit _ => undefined | _ => settle r end
  | ArmRefused => undefined
  end.

(* The name whose type std::decay_t<decltype(name)> is. *)
Definition declared_like (t : cty) : option string :=
  match t with TyName f [TyDecl y] => if String.eqb f "std::decay_t" then Some y else None | _ => None end.

Fixpoint eval (sc : scope) (env : environment) (e : expr) {struct e} : exec rv :=
  let evals := fix evals (es : list expr) (k : list rv -> exec rv) : exec rv := match es with
    | [] => k []
    | e :: es => if drops_self env e then evals es k
                 else r <- eval sc env e ; evals es (fun rs => k (r :: rs)) end%list in
  let values := fix values (es : list expr) : exec (list value) := match es with
    | [] => ret []
    | e :: es => r <- eval sc env e ; v <- obtain refuse r ; vs <- values es ; ret (v :: vs) end%list in
  match e with
  | EInt z s => v <- of_option (literal_value z s) ; ret (RVal v)
  | EBool b => ret (RVal (VBool b))
  | EStr s => ret (RVal (VStr s))
  | EChr c => ret (RVal (VInt KChar c))
  | ENull => ret (RVal (VPtr None))
  | EThis => match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end
  | EId x targs =>
      if String.eqb x "std::is_same_v" then
        match targs with
        | [TyName a []; b] =>
            match assoc a env, resolved sc b with
            | Some (BTypeOf p), Some t => v <- peek p ; ret (RVal (VBool (has_type t v)))
            | _, _ => undefined
            end
        | _ => undefined
        end
      else variable_named sc env x
  | EMember a f =>
      r <- eval sc env a ;
      match intern f with Some s => field_access (member_of f (reference_fields T)) s r | None => undefined end
  | EArrow a f =>
      r <- eval sc env a ; q <- arrow (arrows T) r ;
      match intern f with Some s => field_access (member_of f (reference_fields T)) s q | None => undefined end
  | EIndex a i => r <- eval sc env a ; j <- eval sc env i ; index_any (functors T) r j
  | EList es => vs <- values es ; ret (RVal (VInit vs))
  | EBraced t es =>
      match resolved sc t with
      | Some u => evals es (fun rs => v <- construct (constructors u (List.length rs)) u true rs ; ret (RVal v))
      | None => undefined
      end
  | EUn UDeref a => r <- eval sc env a ; dereference (stars T) r
  | EUn UAddr a => r <- eval sc env a ;
      match r with RLoc p => ret (RVal (VPtr (Some p))) | _ => undefined end
  | EUn UPreInc a => r <- eval sc env a ;
      match r with RLoc p => compound refuse layout BAdd p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | EUn UPreDec a => r <- eval sc env a ;
      match r with RLoc p => compound refuse layout BSub p (RVal (VInt (KI 32) 1)) | _ => undefined end
  | EUn UNot a => r <- eval sc env a ; b <- truth (casts T) r ; ret (RVal (VBool (negb b)))
  | EUn op a => r <- eval sc env a ; v <- read r ; w <- prefix_unary op v ; ret (RVal w)
  | EBin BLogAnd a b =>
      r <- eval sc env a ; x <- truth (casts T) r ;
      if x then r <- eval sc env b ; y <- truth (casts T) r ; ret (RVal (VBool y)) else ret (RVal (VBool false))
  | EBin BLogOr a b =>
      r <- eval sc env a ; x <- truth (casts T) r ;
      if x then ret (RVal (VBool true)) else r <- eval sc env b ; y <- truth (casts T) r ; ret (RVal (VBool y))
  | EBin op a b =>
      r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary refuse op x y ; ret (RVal v)
  | EAssign a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with RLoc p => assign_from refuse layout p r | _ => undefined end
  | EOpAssign op a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with RLoc p => compound refuse layout op p r | _ => undefined end
  | ECond c a b =>
      r <- eval sc env c ; x <- truth (casts T) r ;
      let ta := static_type sc env a in let tb := static_type sc env b in
      let ca := static_category sc env a in let cb := static_category sc env b in
      if x then take_arm (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (eval sc env a)
      else take_arm (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (eval sc env b)
  | ECast t a =>
      match resolved sc t with
      | Some u => r <- eval sc env a ; v <- read r ; w <- cast u v ; ret (RVal w)
      | None => undefined
      end
  | ECall (EId f targs) es =>
      match assoc f env with
      | Some (BFun g) => evals es g
      | Some _ => undefined
      | None =>
          if String.eqb f "std::visit" then
            match es with
            | [ELambda _ ps r body; a] =>
                match match r with Some t => kind_of sc t | None => Some (ByValue RAny) end with
                | Some kind =>
                    x <- eval sc env a ;
                    visit (fun q => bind_params sc ps [RLoc q] env (fun env =>
                      c <- exec_stmt sc kind None env body (fun _ => ret CNext) ; returned kind c)) x
                | None => undefined
                end
            | _ => undefined
            end
          else if String.eqb f "std::ranges::merge" then
            match es with
            | [a; b; o; ELambda _ ps _ body] =>
                x <- eval sc env a ; y <- eval sc env b ; z <- eval sc env o ;
                merge refuse (fun p q =>
                  r <- bind_params sc ps [RLoc p; RLoc q] env (fun env =>
                    c <- exec_stmt sc (ByValue (RInt KBool)) None env body (fun _ => ret CNext) ;
                    returned (ByValue (RInt KBool)) c) ;
                  truth (casts T) r) x y z
            | _ => undefined
            end
          else if is_library f && negb (String.eqb f "std::string") then
            type_arguments sc env targs (fun us => evals es (library_function f us))
          else match resolved sc (TyName f targs) with
          | Some t => evals es (fun rs => v <- construct (constructors t (List.length rs)) t false rs ; ret (RVal v))
          | None =>
              let n := List.length es in
              let mine := match intern (sc_class sc) with Some c => member_signatures c f | None => [] end in
              if existsb (fun _ => true) mine then
                let cs := map sg_candidate (filter (takes n) mine) in
                if existsb (fun g => fn_static (sg_function g)) mine then evals es (invoke cs)
                else match this_place env with
                     | Some p => evals es (invoke_method cs (RLoc p))
                     | None => undefined
                     end
              else evals es (invoke (scoped_candidates sc f n))
          end
      end
  | ECall (EMember a m) es =>
      r <- eval sc env a ;
      evals es (method_call (member_functions m (List.length es)) (library_method (functors T) m) r)
  | ECall (EArrow a m) es =>
      r <- eval sc env a ; q <- arrow (arrows T) r ;
      evals es (method_call (member_functions m (List.length es)) (library_method (functors T) m) q)
  | ECall _ _ | EExpand _ | ELambda _ _ _ _ => undefined
  end

(* k is the rest of the enclosing block; objects declared by s live until it
   is done. *)
with exec_stmt (sc : scope) (kind : result_kind) (current : option exception_kind) (env : environment)
    (s : stmt) (k : environment -> exec control) {struct s} : exec control :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => exec_stmt sc kind current env a (fun env => exec_stmt sc kind current env b k)
  | SBlock a => then_ (exec_stmt sc kind current env a (fun _ => ret CNext)) (k env)
  | SExpr e => _ <- eval sc env e ; k env
  | SDecl t x (IEq (ELambda _ ps r body)) =>
      match match r with Some t => kind_of sc t | None => Some (ByValue RAny) end with
      | None => undefined
      | Some rk =>
          let run env ps args := bind_params sc ps args env (fun env =>
            c <- exec_stmt sc rk None env body (fun _ => ret CNext) ; returned rk c) in
          match ps with
          | Param _ y :: qs =>
              if String.eqb y "self" then k ((x, BFun (recursive (fun self => run (("self", BFun self) :: env)%list qs))) :: env)%list
              else k ((x, BFun (run env ps)) :: env)%list
          | [] => k ((x, BFun (run env ps)) :: env)%list
          end
      end
  | SDecl t x i =>
      if is_reference t then
        match i with
        | IEq e => r <- eval sc env e ; declare sc t x r env k
        | _ => undefined
        end
      else match local_type sc env t with
      | None => undefined
      | Some u => v <- init_value sc env u i ; with_object u v (fun p => k ((x, BObj (declared_type sc env u i) p) :: env)%list)
      end
  | SBind t xs e => r <- eval sc env e ; declare_names sc t xs r env k
  | SUsing x t =>
      match declared_like t with
      | Some y =>
          match assoc y env with
          | Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list
          | _ => undefined
          end
      | None => match resolved sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end
      end
  | SReturn None => ret (CReturn (RVal VUnit))
  | SReturn (Some e) =>
      match e, kind with
      | EId x _, ByValue t =>
          match assoc x env with
          | Some (BObj _ p) => v <- load p ; w <- initialize refuse layout t v ; ret (CReturn (RVal w))
          | _ => r <- eval sc env e ; finish kind r
          end
      | _, _ => r <- eval sc env e ; finish kind r
      end
  | SReturnList es =>
      match kind with
      | ByValue t =>
          vs <- (fix values (es : list expr) : exec (list value) := match es with
            | [] => ret []
            | e :: es => r <- eval sc env e ; v <- obtain refuse r ; vs <- values es ; ret (v :: vs) end%list) es ;
          v <- initialize refuse layout t (VInit vs) ; ret (CReturn (RVal v))
      | ByReference => undefined
      end
  | SIf _ first c a b =>
      then_ (exec_stmt sc kind current env first (fun env =>
        test sc env c (fun env x =>
          if x then exec_stmt sc kind current env a (fun _ => ret CNext)
          else exec_stmt sc kind current env b (fun _ => ret CNext)))) (k env)
  | SWhile (CExpr c) a =>
      then_ (repeat (r <- eval sc env c ; truth (casts T) r)
               (exec_stmt sc kind current env a (fun _ => ret CNext)) (ret CNext)) (k env)
  (* The variable a condition declares is made anew for every test. *)
  | SWhile c a =>
      then_ (repeat (ret true)
               (test sc env c (fun env x =>
                  if x then exec_stmt sc kind current env a (fun _ => ret CNext) else ret CBreak)) (ret CNext)) (k env)
  | SFor first c e a =>
      then_ (exec_stmt sc kind current env first (fun env =>
        repeat (r <- eval sc env c ; truth (casts T) r)
          (exec_stmt sc kind current env a (fun _ => ret CNext))
          (_ <- eval sc env e ; ret CNext))) (k env)
  | SForRange t xs e a =>
      let body p := match xs with
        | [x] => declare sc t x (RLoc p) env (fun env => exec_stmt sc kind current env a (fun _ => ret CNext))
        | _ => declare_names sc t xs (RLoc p) env (fun env => exec_stmt sc kind current env a (fun _ => ret CNext))
        end in
      let over r := ps <- elements r ; for_each ps body in
      let forwards :=
        r <- eval sc env e ;
        match r with
        | RVal (VSpan _ _ _) | RLoc _ | RMove _ => over r
        | RVal (VInit vs) => with_cell (VVec RAny vs) (fun p => over (RLoc p))
        | RVal v => with_cell v (fun p => over (RLoc p))
        end in
      then_ match e with
        | ECall (EId f _) [a] =>
            if String.eqb f "std::views::reverse" then r <- eval sc env a ; ps <- elements r ; for_each (rev ps) body
            else forwards
        | _ => forwards
        end (k env)
  | SSwitch e groups =>
      r <- eval sc env e ; v <- read r ;
      then_ (switch v ((fix go gs := match gs with
          | [] => []
          | (ls, a) :: gs => (map (fun l => match l with
                 | LCase (EId x _) => match enumerator sc x with Some w => Some w | None => Some VUnit end
                 | LCase (EInt z s) => match literal_value z s, v with
                     | Some (VInt _ z), VInt k _ => Some (VInt k z) | _, _ => Some VUnit end
                 | LCase _ => Some VUnit
                 | LDefault => None end) ls,
               exec_stmt sc kind current env a (fun _ => ret CNext)) :: go gs end) groups)%list) (k env)
  | SBreak => ret CBreak
  | SContinue => ret CContinue
  | SThrow None => match current with Some e => raise e | None => undefined end
  | SThrow (Some (EBraced (TyName c _) [])) => raise (exception_named c)
  | SThrow (Some _) => undefined
  | STry a handlers =>
      then_ (catching (exec_stmt sc kind current env a (fun _ => ret CNext))
        (fun ex => (fix go hs := match hs with
           | [] => None
           | (t, h) :: hs => if catches t ex
                             then Some (exec_stmt sc kind (Some ex) env h (fun _ => ret CNext)) else go hs
           end) handlers)) (k env)
  end

with init_value (sc : scope) (env : environment) (t : rty) (i : init) {struct i} : exec value :=
  let evals := fix evals (es : list expr) (k : list rv -> exec value) : exec value := match es with
    | [] => k []
    | e :: es => r <- eval sc env e ; evals es (fun rs => k (r :: rs)) end%list in
  match i with
  | INone => match constructors t 0 with
             | [] => of_option (fresh layout 8 t)
             | cs => r <- invoke cs [] ; read r
             end
  | IEq e => r <- eval sc env e ; into refuse layout t r
  | IParen es => evals es (fun rs => construct (constructors t (List.length rs)) t false rs)
  | IBrace es => evals es (fun rs => construct (constructors t (List.length rs)) t true rs)
  end

with test (sc : scope) (env : environment) (c : condition)
    (k : environment -> bool -> exec control) {struct c} : exec control :=
  match c with
  | CExpr e => r <- eval sc env e ; x <- truth (casts T) r ; k env x
  | CDecl t x e =>
      r <- eval sc env e ;
      declare sc t x r env (fun env =>
        match env with
        | (_, (BObj _ p | BRef _ p)) :: _ => b <- truth (casts T) (RLoc p) ; k env b
        | _ => undefined
        end)
  end.

(* Missing arguments are the declared defaults. *)
Definition complete {A} (sc : scope) (f : func) (args : list rv) (k : list rv -> exec A) : exec A :=
  (fix go (ds : list (option expr)) (args : list rv) (k : list rv -> exec A) : exec A := match ds, args with
   | [], [] => k []
   | _ :: ds, a :: args => go ds args (fun rs => k (a :: rs))
   | Some e :: ds, [] => r <- eval sc [] e ; go ds [] (fun rs => k (r :: rs))
   | _, _ => undefined
   end%list) (fn_defaults f) args k.

(* Members in declaration order, from the initializer list or their default. *)
Fixpoint init_members (sc : scope) (env : environment) (this : place) (inits : list (string * init))
    (fields : list field) : exec unit :=
  match fields with
  | [] => ret tt
  | f :: fields =>
      match intern (fld_name f), resolved sc (fld_type f) with
      | Some s, Some t =>
          v <- match assoc (fld_name f) inits with
               | Some i =>
                   if is_reference (fld_type f) then
                     match i with
                     | IParen [e] => r <- eval sc env e ; match r with RLoc p => ret (VRef p) | _ => undefined end
                     | _ => undefined
                     end
                   else init_value sc env t i
               | None => init_value sc [] t (fld_init f)
               end ;
          store false (member this s) v ;;
          init_members sc env this inits fields
      | _, _ => undefined
      end
  end.

Definition run_function (f : func) (args : list rv) : exec rv :=
  let sc := scope_of f in
  let guarded (m : exec rv) := if fn_noexcept f then quiet m else m in
  match fn_body f, kind_of sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := complete sc f args (fun args =>
        bind_params sc (fn_params f) args env (fun env =>
          c <- exec_stmt sc kind None env body (fun _ => ret CNext) ; returned kind c)) in
      guarded
        (if String.eqb (fn_class f) "" || fn_static f then run [] args
         else if String.eqb (fn_name f) (fn_class f ++ "::constructor") then
           match intern (fn_class f) with
           | Some c =>
               let fields := fields_of_class (fn_class f) in
               complete sc f args (fun args =>
               with_cell (VObj c (map (fun x => (match intern (fld_name x) with Some s => s | None => 1%positive end, VMoved)) fields))
                 (fun this =>
                   bind_params sc (fn_params f) args [("this", BRef RAny this)] (fun env =>
                     init_members sc env this (fn_inits f) fields ;;
                     c <- exec_stmt sc (ByValue RUnit) None env body (fun _ => ret CNext) ;
                     _ <- returned (ByValue RUnit) c ;
                     v <- peek this ; ret (RVal v))))
           | None => undefined
           end
         else match args with
         | this :: args => located this (fun p => run [("this", BRef RAny p)]%list args)
         | [] => undefined
         end)
  | None, _ =>
      guarded match defaulted_constructor f, parameter_types f, args with
      | true, [(_, ByRvalue)], [a] => v <- obtain refuse a ; ret (RVal v)
      | true, [_], [RMove p] => v <- obtain refuse (RLoc p) ; ret (RVal v)
      | true, [_], [a] => v <- obtain refuse a ; ret (RVal v)
      | _, _, _ => undefined
      end
  | _, _ => undefined
  end.

End Program.

(* The tables of a program. *)
Definition program_tables (P : program) (N : names) : tables :=
  let signatures := signature_table P N in
  let functions := groups_of (map (fun f => (fn_name (sg_function f), f)) signatures) in
  let members := dictionary_of (member_table P N signatures) in
  let own := Tables functions members [] [] [] [] [] in
  Tables functions members
    (member_functions own "operator()" 2) (member_functions own "operator*" 0)
    (member_functions own "operator->" 0) (member_functions own "operator bool" 0)
    (List.concat (map (fun c => map fld_name (filter (fun f => is_reference (fld_type f)) (cls_fields c))) (prg_classes P))).
Definition no_tables : tables := Tables (PositiveMap.empty _) (PositiveMap.empty _) [] [] [] [] [].

(* Constants and member defaults are initializers evaluated on their own. *)
Definition no_call : positive -> list rv -> exec rv := fun _ _ => undefined.
Definition never : nat -> nat -> bool := fun _ _ => false.
Definition closed_value (m : exec value) : option value :=
  match m 0 (State [] 0) with Some (Returned _ v) => Some v | _ => None end.
Definition file_scope (file name class : string) (templates : list string) : scope :=
  Scope (enclosing name) class file templates.

Definition member_layout (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) (c : class) : list (sym * rty * option value) :=
  let sc := file_scope "" (cls_name c ++ "::") (cls_name c) (cls_template c) in
  map (fun f =>
    let t := match resolved N sc (fld_type f) with Some t => t | None => RUnit end in
    (match intern N (fld_name f) with Some s => s | None => 1%positive end, t,
     match fld_init f with
     | INone => None
     | i => closed_value (init_value N global layout never no_tables no_call sc [] t i)
     end)) (cls_fields c).
Fixpoint table_lookup {A} (c : sym) (t : list (sym * A)) : option A :=
  match t with [] => None | (d, a) :: t => if Pos.eqb c d then Some a else table_lookup c t end.
Definition layout_table (P : program) (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) : list (sym * list (sym * rty * option value)) :=
  map (fun c => (match intern N (cls_name c) with Some s => s | None => 1%positive end,
                 member_layout N global layout c)) (prg_classes P).
Definition global_table (P : program) (N : names)
    (layout : sym -> option (list (sym * rty * option value))) : list (string * value) :=
  let one file name class t i :=
    let sc := file_scope file name class [] in
    match resolved N sc t with
    | Some u => match closed_value (init_value N (fun _ => None) layout never no_tables no_call sc [] u i) with
                | Some v => [(name, v)] | None => [] end
    | None => []
    end in
  (List.concat (map (fun v => one (var_file v) (var_name v) "" (var_type v) (var_init v)) (prg_variables P)) ++
   List.concat (map (fun c => List.concat (map (fun f =>
    one "" (cls_name c ++ "::" ++ fld_name f)%string (cls_name c) (fld_type f) (fld_init f)) (cls_statics c))) (prg_classes P)))%list.
