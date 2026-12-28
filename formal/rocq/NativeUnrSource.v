(* What each form of the elaborated C++ subset does on NativeUnrMachine. The
   decisions a compiler makes on the text (names, types, value categories, the
   role of an operand) are those of NativeCxxSemantics; what happens when the
   program runs is stated here, one operation after the other. A form without a
   rule is a Fault. A call and a lambda are entered when they are reached, so a
   function has no meaning of its own beyond the steps of its body.

   An object of a class whose own text a host runs (NativeUnrMarks) is a value
   of the library here, and what is done to it an operation of the library. The
   text does not run that operation in place: it calls the member, by the
   number the member has among the functions of the program, with the object
   first, and that number enters the operation (member_program). So a run shows
   where such an object begins (Begin, then the call of the constructor on the
   whole place), every member called on it, and its end (the call of the
   destructor before the cell ends, at the end of the scope and on unwinding).
   In these places the text itself neither reads nor writes the value of the
   object: a reference is bound to it when it is there (bind_present), and a
   function that takes a std::span of it is entered by the number that makes it
   call the conversion (Marks.variant). That the kernel names such an object in
   no other place is computed over its text (NativeUnrMarksSurvey).

   The ordered table is a map of the library here. Where the text calls a member
   of one, subscripts one, follows an iterator of one, loops over one or gives
   back an object with one in it, the machine enters the member of
   detail::OrderedTable or of its iterator by its number, and that number enters
   the operation that is run in place where there is no mark (table_call,
   table_program). That these are all uses of a table is computed against the
   typed text of the kernel (NativeUnrTableSurvey). *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrMachine
  NativeUnrLibrary.
From CppL Require NativeUnrMarks.
Module Marks := NativeUnrMarks.
From CppL Require NativeCxxUnits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope prog_scope.

(* The names of a function as the compiler sees them: of a lambda only that
   there is one, which nothing decided on the text ever calls. *)
Definition typed (l : link) : binding :=
  match l with
  | LObj t p => BObj t p
  | LRef t p => BRef t p
  | LFun _ => BFun (fun _ => diverge)
  | LType t => BType t
  | LTypeOf p => BTypeOf p
  end.
Definition declared (env : links) : environment := map (fun x => (fst x, typed (snd x))) env.

Definition call (i : positive) (args : list rv) : prog rv := Invoke i args.
Definition apply (f : lambda) (args : list rv) : prog rv := Apply f args.
(* Of each argument, that it is an rvalue: a value or an object given up. *)
Definition forms (args : list rv) : list bool := map (fun r => match r with RLoc _ => false | _ => true end) args.

Section Program.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable M : Marks.marks.
Local Abbreviation intern := (intern N).
Local Abbreviation resolved := (resolved N).

(* Calls the source writes without the name of a function. *)
Definition call_member (c : sym) (i : positive) (object : rv) (args : list rv) : prog rv :=
  v <- match object with RVal v => done v | RLoc p | RMove p => peek p end ;
  match v with
  | VObj d _ => if Pos.eqb c d then call i (object :: args)%list else fault Access
  | _ => fault Access
  end.
Definition truth (us : users) (r : rv) : prog bool :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with
                | Some i => r <- call i [r] ; w <- read r ; truthy w | None => fault Control end
  | _ => truthy v
  end.
Definition dereference (us : users) (r : rv) : prog rv :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with Some i => call i [r] | None => fault Control end
  | _ => q <- pointee r ; done match r with RMove _ => RMove q | _ => RLoc q end
  end.
Definition arrow (us : users) (r : rv) : prog rv :=
  v <- read r ;
  match v with
  | VObj c _ => match for_class c us with
                | Some i => a <- call i [r] ; q <- pointee a ; done (RLoc q) | None => fault Control end
  | _ => q <- pointee r ; done (RLoc q)
  end.
Definition field_access (reference : bool) (f : sym) (r : rv) : prog rv :=
  let through (p : place) (plain : rv) :=
    if reference then v <- peek (member p f) ; done match v with VRef q => RLoc q | _ => plain end else done plain in
  match r with
  | RVal (VObj _ fs) => match field_get f fs with
                        | Some (VRef q) => done (RLoc q)
                        | Some v => done (RVal v) | None => fault Access end
  | RVal _ => fault Access
  | RLoc p => through p (RLoc (member p f))
  | RMove p => through p (RMove (member p f))
  end.

(* Maps ordered by a function of the program. *)
Definition map_order (us : users) (o : option sym) : precedes :=
  match o with
  | None => natural_order
  | Some c => fun a b =>
      match for_class c us with
      | Some i => r <- call i [RVal (VObj c []); RVal a; RVal b] ; v <- read r ; truthy v
      | None => fault Control
      end
  end.
Definition with_order {A} (us : users) (p : place) (k : precedes -> prog A) : prog A :=
  m <- as_map p ; k (map_order us (fst (fst (fst m)))).
(* The comparison of a map that a class of the program orders: its call
   operator, on the two keys where they are. *)
Definition map_compare (us : users) (c : sym) : precedes_at := fun a b =>
  match for_class c us with
  | Some i => r <- call i [RVal (VObj c []); a; b] ; v <- read r ; truthy v
  | None => fault Control
  end.
(* By the order of the map at p: the comparison of the class that orders it,
   or the order of its keys, as `with_order` gives it. *)
Definition by_order {A} (us : users) (p : place) (program : precedes_at -> prog A) (natural : precedes -> prog A) : prog A :=
  m <- as_map p ;
  match fst (fst (fst m)) with
  | Some c => program (map_compare us c)
  | None => natural (map_order us None)
  end.
(* With an addressed key, operator[] has the effects of try_emplace
   with no arguments for the mapped value. The search precedes any
   acquisition, copy or move. Take the reference at the new generation.
   A prvalue key of a user-ordered map still has no rule here. *)
Definition index_any (us : users) (r i : rv) : prog rv :=
  v <- read r ;
  match v, r with
  | VMap None _ _ _, (RLoc p | RMove p) => key <- obtain i ; with_order us p (fun less => map_subscript layout less p key)
  | VMap (Some c) _ w _, (RLoc p | RMove p) =>
      match i with
      | RVal _ => fault Library
      | _ =>
          pair <- compared_emplace layout (map_compare us c) p i (given Construct (blank layout 8 w)) ;
          match map_iter_position pair with
          | Some (q, n) => row <- part q (PRow n) ; done (RLoc (member row s_second))
          | None => fault Library
          end
      end
  | VMap (Some _) _ _ _, _ => fault Library
  | _, _ => n <- read i ; subscript r n
  end.
(* Erasure by key searches without taking the key. An iterator at end
   reports a miss. A hit uses the same erasure as the iterator overload.
   emplace of std::map is run as try_emplace. *)
Definition compared_method (less : precedes_at) (m : string) (p : place) (args : list rv) : prog rv :=
  match args with
  | [a] => if String.eqb m "find" then compared_find layout less p a
           else if String.eqb m "erase" then
             x <- read a ;
             if iterator_argument x then map_erase layout natural_order p x
             else it <- compared_find layout less p a ;
                  match map_iter_position it with
                  | Some (q, n) =>
                      z <- as_map q ;
                      if Nat.eqb n (List.length (snd z)) then done (RVal (VSize 0))
                      else map_erase layout natural_order p (VIter q n) ;; done (RVal (VSize 1))
                  | None => fault Library
                  end
           else fault Library
  | [a; b] => compared_emplace layout less p a (obtain b)
  | [a; b; c] => compared_emplace layout less p a (v <- obtain b ; w <- obtain c ; done (VInit [v; w]))
  | _ => fault Library
  end.
Definition map_method (us : users) (m : string) (object : rv) (args : list rv) : prog rv :=
  located object (fun p =>
    by_order us p (fun less => compared_method less m p args)
      (fun less =>
        match args with
        | [a] => key <- obtain a ;
                 if String.eqb m "find" then map_find layout less p key
                 else if String.eqb m "erase" then map_erase layout less p key else fault Library
        | [a; b] => key <- obtain a ; v <- obtain b ; map_emplace layout less p key (done v)
        | [a; b; c] => key <- obtain a ; v <- obtain b ; w <- obtain c ;
                       map_emplace layout less p key (done (VInit [v; w]))
        | _ => fault Library
        end)).
Definition library_method (us : users) (m : string) (object : rv) (args : list rv) : prog rv :=
  if member_of m ["find"; "erase"; "emplace"; "try_emplace"] then map_method us m object args
  else match assoc m library_methods with
       | Some k => call_method layout k object args | None => fault Library end.

(* The marked class of which an expression is an object: a name that the
   function declares of the class, bound to an object or to a reference. *)
Definition object_class (sc : scope) (env : links) (e : expr) : option string :=
  match e with
  | EId x _ =>
      match assoc x env with
      | Some (LObj _ _) | Some (LRef _ _) => Marks.declared_class M sc x
      | _ => None
      end
  | _ => None
  end.
(* A member of a marked class is called by its number, the object first: the
   member the arguments choose. Where the class has none, the operation of the
   library is run in place, as on an object of a class that is not marked. *)
Definition marked_method (c m : string) (object : rv) (args : list rv) : prog rv :=
  match Marks.chosen M c (Marks.Method m) (forms args) with
  | Some i => call i (object :: args)%list
  | None => library_method (functors T) m object args
  end.
Definition marked_index (c : string) (object i : rv) : prog rv :=
  match Marks.chosen M c Marks.Index (forms [i]) with
  | Some f => call f [object; i]
  | None => index_any (functors T) object i
  end.
(* What the number of a member enters: the operation of the library on the
   object. The constructor finds the object as the library has it from its
   first moment and the destructor leaves it to the end of its cell, so neither
   does a thing. A member function runs for the arguments that choose it and
   for no others. *)
Definition member_program (i : positive) (mk : Marks.mark) (args : list rv) : prog rv :=
  match Marks.mark_role mk, args with
  | Marks.Constructs, [RLoc _] | Marks.Destroys, [RLoc _] => done (RVal VUnit)
  | Marks.Method m, object :: args =>
      match Marks.chosen M (Marks.mark_class mk) (Marks.Method m) (forms args) with
      | Some j => if Pos.eqb i j then library_method (functors T) m object args else fault Control
      | None => fault Control
      end
  | Marks.Index, [object; j] => index_any (functors T) object j
  | Marks.Spans, [object] => v <- into layout RSpan object ; done (RVal v)
  | _, _ => fault Control
  end%list.

(* A member of the table or of its iterator is entered by its number where the
   text names one (Marks.table_marks), the object first. Elsewhere, and for
   arguments no member takes, the operation is run in place. *)
Definition table_call (here : bool) (u : Marks.table_use) (object : rv) (args : list rv) (library : prog rv) : prog rv :=
  if here then
    match Marks.table_entry M u (forms args) with Some i => call i (object :: args)%list | None => library end
  else library.
Definition table_method (here : bool) (m : string) (object : rv) (args : list rv) : prog rv :=
  table_call here (Marks.Calls m) object args (library_method (functors T) m object args).
(* The row an iterator stands at. *)
Definition row_at (q : place) (n : nat) : place := Place (root q) (version q) (path q ++ [PRow n])%list.
(* What such a number enters: of the table the operation of the library, `->`
   of an iterator as it is run in place. The iterator of a loop is no object
   of the machine: its members take it as a value and look at no table, since
   the loop looks at the table once, before its first turn (range_from). The
   move constructor gives the value of the object; the machine leaves it in
   the cell, which ends next. *)
Definition table_program (i : positive) (u : Marks.table_use) (args : list rv) : prog rv :=
  match u, args with
  | Marks.Calls m, object :: args =>
      match Marks.table_entry M u (forms args) with
      | Some j => if Pos.eqb i j then library_method (functors T) m object args else fault Control
      | None => fault Control
      end
  | Marks.Subscripts, [object; j] => index_any (functors T) object j
  | Marks.Follows, [r] => arrow (arrows T) r
  | Marks.Reads, [RVal (VIter q n)] => done (RLoc (row_at q n))
  | Marks.Advances, [RVal (VIter q n)] => done (RVal (VIter q (S n)))
  | Marks.Gives, [RMove p] => v <- load p ; done (RVal v)
  | _, _ => fault Control
  end%list.

(* Objects of a type no constructor of the program makes. *)
Definition construct (t : rty) (braces : bool) (args : list rv) : prog value :=
  match args with
  | [] => given Construct (blank layout 8 t)
  | [a] => match braces, t with
           | true, RSpan => into layout t a
           | true, _ => v <- obtain a ; initialize layout t (VInit [v])
           | false, _ => into layout t a
           end
  | _ => vs <- (fix go rs := match rs with
           | [] => done []
           | r :: rs => v <- obtain r ; vs <- go rs ; done (v :: vs)%list end) args ;
         initialize layout t (VInit vs)
  end.
Definition constructed (t : rty) (braces : bool) (args : list rv) : prog value :=
  if aggregate T t (List.length args) then construct t braces args else fault Construct.

(* std::visit, with the instance of the generic lambda for each alternative. *)
Definition visit_instances (fs : list (place -> prog rv)) (r : rv) : prog rv :=
  located r (fun p =>
    v <- load p ;
    match v with
    | VAlt i _ => match nth_error fs i with Some f => q <- part p (PAlt i) ; f q | None => fault Library end
    | _ => fault Library
    end).

Definition library_function (f : string) (targs : list (option rty)) (args : list rv) : prog rv :=
  let value m := v <- m ; done (RVal v) in
  let named g := String.eqb f g in
  match args with
  | [a] =>
      if named "std::move" || named "std::forward" then
        done match a with RLoc p => RMove p | _ => a end
      else if named "std::addressof" then
        match a with RLoc p => done (RVal (VPtr (Some p))) | _ => fault Library end
      else if named "std::back_inserter" then
        match a with RLoc p => done (RVal (VPtr (Some p))) | _ => fault Library end
      else if named "std::holds_alternative" then
        match targs with [Some t] => b <- holds t a ; done (RVal (VBool b)) | _ => fault Library end
      else if named "std::get_if" then match targs with [Some t] => get_if t a | _ => fault Library end
      else if named "std::get" then match targs with [Some t] => get_alternative t a | _ => fault Library end
      else if named "std::unexpected" then value (v <- obtain a ; done (VUnexpected v))
      else if named "std::to_string" then value (v <- read a ; to_string v)
      else if named "std::make_unique" then
        match targs with [Some t] => value (make_unique layout t a) | _ => fault Library end
      else if named "std::bit_width" then value (v <- read a ; bit_width v)
      else if named "std::is_eq" then value (v <- read a ; ordering (fun c => match c with Eq => true | _ => false end) v)
      else if named "std::is_neq" then value (v <- read a ; ordering (fun c => match c with Eq => false | _ => true end) v)
      else if named "std::is_lt" then value (v <- read a ; ordering (fun c => match c with Lt => true | _ => false end) v)
      else if named "std::is_gt" then value (v <- read a ; ordering (fun c => match c with Gt => true | _ => false end) v)
      else if named "std::is_lteq" then value (v <- read a ; ordering (fun c => match c with Gt => false | _ => true end) v)
      else fault Library
  | [a; b] =>
      if named "std::min" || named "std::max" then
        x <- read a ; y <- read b ;
        match targs with
        | [Some t] => x <- given Construct (coerce layout conversion_depth t x) ;
                      y <- given Construct (coerce layout conversion_depth t y) ; value (extremum (named "std::max") x y)
        | _ => value (extremum (named "std::max") x y)
        end
      else if named "std::swap" then swap a b
      else fault Library
  | [a; b; c] =>
      let overflow op := value (x <- read a ; y <- read b ; z <- read c ; overflowing op x y z) in
      if named "__builtin_add_overflow" then overflow BAdd
      else if named "__builtin_sub_overflow" then overflow BSub
      else if named "__builtin_mul_overflow" then overflow BMul
      else fault Library
  | [] =>
      if named "std::make_shared" then value make_shared
      else if named "std::numeric_limits::max" then
        match targs with [Some t] => value (limit_max t) | _ => fault Library end
      else fault Library
  | _ => fault Library
  end.

(* The end of a function: its result is made from the returned expression. *)
Definition finish (kind : result_kind) (r : rv) : prog control :=
  match kind with
  | ByValue t => v <- into layout t r ; done (CReturn (RVal v))
  | ByReference => match r with RLoc p | RMove p => done (CReturn (RLoc p)) | RVal _ => fault Construct end
  end.
Definition returned (kind : result_kind) (c : control) : prog rv :=
  match c, kind with
  | CReturn r, _ => done r
  | CNext, ByValue RUnit => done (RVal VUnit)
  | _, _ => fault Control
  end.

(* A reference to an object of a marked class. The machine asks that the object
   is there (Anchor), as `bind_reference` does by a look at it, so a reference
   to one that is gone is as undefined; it does not look at the value. The
   comparison of the type that `bind_reference` makes with the value is left
   out: the type of a marked object is the one C++ gives the name
   (kernel_types_plain, kernel_uniform in NativeUnrMarksSurvey). Where nothing
   is known of the type (RAny), neither of the two looks. *)
Definition bind_present {A} (t : rty) (r : rv) (k : place -> prog A) : prog A :=
  match r with
  | RVal _ => bind_reference layout t r k
  | RLoc p | RMove p => match t with RAny => k p | _ => _ <- anchor p ; k p end
  end.
(* Names bound to an argument, an initializer or the members of an object. *)
Definition declare {A} (sc : scope) (t : cty) (x : string) (r : rv) (env : links) (k : links -> prog A) : prog A :=
  match resolved sc t with
  | None => fault Construct
  | Some u =>
      if is_reference t then
        let bind p := k ((x, LRef u p) :: env)%list in
        match Marks.named_class (Marks.mk_classes M) t with
        | Some _ => bind_present u r bind
        | None => bind_reference layout u r bind
        end
      else
        let bind r := v <- into layout u r ; with_cell v (fun p => k ((x, LObj u p) :: env)%list) in
        match u with RSpan => spanned r bind | _ => bind r end
  end.
(* A parameter that takes a std::span, handed a marked object: where it is
   bound, the conversion of the object's class is called, and the parameter is
   the span that comes back. *)
Definition declare_handed {A} (sc : scope) (c : option positive) (t : cty) (x : string) (r : rv) (env : links)
    (k : links -> prog A) : prog A :=
  match c, r, resolved sc t with
  | Some i, RLoc p, Some RSpan =>
      if is_reference t then declare sc t x r env k
      else r' <- call i [RLoc p] ;
           match r' with
           | RVal v => with_cell v (fun q => k ((x, LObj RSpan q) :: env)%list)
           | _ => fault Construct
           end
  | _, _, _ => declare sc t x r env k
  end.
Fixpoint bind_names {A} (xs : list string) (ps : list place) (env : links) (k : links -> prog A) : prog A :=
  match xs, ps with
  | [], [] => k env
  | x :: xs, p :: ps => bind_names xs ps ((x, LRef RAny p) :: env)%list k
  | _, _ => fault Construct
  end.
Definition declare_names {A} (sc : scope) (t : cty) (xs : list string) (r : rv) (env : links) (k : links -> prog A) : prog A :=
  let parts p := ps <- members_of p ; bind_names xs ps env k in
  if is_reference t then bind_reference layout RAny r parts else v <- obtain r ; with_cell v parts.
Fixpoint bind_params {A} (sc : scope) (ps : list param) (args : list rv) (env : links) (k : links -> prog A) : prog A :=
  match ps, args with
  | [], [] => k env
  | p :: ps, a :: args => declare sc (par_type p) (par_name p) a env (fun env => bind_params sc ps args env k)
  | _, _ => fault Construct
  end.
(* The parameters of an entry of a function: the code of the entry names the
   positions at which a conversion is called (Marks.spanning). *)
Fixpoint bind_entry {A} (sc : scope) (code : BinNums.N) (j : nat) (ps : list param) (args : list rv) (env : links)
    (k : links -> prog A) : prog A :=
  match ps, args with
  | [], [] => k env
  | p :: ps, a :: args =>
      declare_handed sc (Marks.spanning M code j) (par_type p) (par_name p) a env
        (fun env => bind_entry sc code (S j) ps args env k)
  | _, _ => fault Construct
  end.

(* An object, with the destructor its class may have. An object of the marked
   class c is handed to the constructor of the class when its cell has begun
   and to the destructor before the cell ends, at the end of the scope and on
   unwinding. *)
Definition constructor_of (c : option string) : option positive :=
  match c with Some c => Marks.chosen M c Marks.Constructs [] | None => None end.
Definition destructor_of (c : option string) : option positive :=
  match c with Some c => Marks.chosen M c Marks.Destroys [] | None => None end.
Definition with_object {A} (c : option string) (t : rty) (v : value) (k : place -> prog A) : prog A :=
  with_cell v (fun p =>
    let live :=
      match match destructor T t with Some i => Some i | None => destructor_of c end with
      | None => k p
      | Some i => destroying (_ <- call i [RLoc p] ; done tt) (k p)
      end in
    match constructor_of c with
    | Some i => _ <- call i [RLoc p] ; live
    | None => live
    end).
(* The marked class an object is default-constructed of. *)
Definition constructed_class (t : cty) (i : init) : option string :=
  match i with
  | INone | IBrace [] => Marks.named_class (Marks.mk_classes M) t
  | _ => None
  end.

Definition this_place (env : links) : option place :=
  match assoc "this" env with Some (LRef _ p) => Some p | _ => None end.
Definition variable_named (sc : scope) (env : links) (x : string) : prog rv :=
  match assoc x env with
  | Some (LObj _ p) | Some (LRef _ p) => done (RLoc p)
  | Some _ => fault Control
  | None =>
      if existsb (fun f => String.eqb (fld_name f) x) (fields_of_class N (sc_class sc)) then
        match this_place env, intern x with
        | Some p, Some f => field_access (member_of x (reference_fields T)) f (RLoc p)
        | _, _ => fault Access
        end
      else match enumerator N sc x with
      | Some v => done (RVal v)
      | None => match scoped_lookup global sc x with Some v => done (RVal v) | None => fault Control end
      end
  end.

(* The function a lambda passes to itself is no operand. *)
Definition drops_self (env : links) (e : expr) : bool :=
  match e with EId x _ => match assoc x env with Some (LFun _) => true | _ => false end | _ => false end.
(* What a call tells the function it enters: the positions at which it hands
   over a marked object where the function takes a std::span, each with the
   conversion of the object's class. Where there is none the code is 0, and the
   number entered the function's own. *)
Definition handed (sc : scope) (env : links) (i : positive) (es : list expr) : BinNums.N :=
  Marks.encode (Marks.base M)
    ((fix digits (es : list expr) (bs : list bool) : list nat :=
        match es, bs with
        | e :: es, b :: bs =>
            (if b then match object_class sc env e with Some c => Marks.digit_of M c | None => 0 end else 0)
              :: digits es bs
        | _, _ => []
        end%list) (filter (fun e => negb (drops_self env e)) es) (Marks.spans_of M i)).
Definition conversion_code (sc : scope) (env : links) (i : positive) (es : list expr) : option BinNums.N :=
  if existsb (fun b => b) (Marks.spans_of M i) then Some (handed sc env i es) else None.

Definition on_hand (stack_layout : sym -> option (list (sym * rty * option value)))
    (o : option positive) (m : NativeCxxUnits.taking) (r : rv) : prog rv :=
  let make t := sequel (into stack_layout t r) (fun x => done (RVal x)) in
  match m with
  | NativeCxxUnits.ByReference => done r
  | NativeCxxUnits.ByValue RSpan =>
      if temporary_view r then done r else
      match o, r with Some i, RLoc p => call i [RLoc p] | _, _ => make RSpan end
  | NativeCxxUnits.ByValue t => make t
  end.

Definition machine_unit (stack_layout : sym -> option (list (sym * rty * option value)))
    (o : option positive) (v : operand) (m : NativeCxxUnits.taking) : operand :=
  Operand (NativeCxxUnits.parameter_role (kind v) m) (spends v) false
    (sequel (act v) (on_hand stack_layout o m)).

Fixpoint machine_prepared stack_layout marks (code : option BinNums.N) (j : nat)
    (ms : list NativeCxxUnits.taking) (vs : list operand) : list operand :=
  match ms, vs with
  | m :: ms, v :: vs =>
      let o := match code with Some n => Marks.spanning marks n j | None => None end in
      machine_unit stack_layout o v m :: machine_prepared stack_layout marks code (S j) ms vs
  | _, _ => vs
  end.

Definition parameter_units {A} stack_layout marks code (modes : option (list NativeCxxUnits.taking))
    (vs : list operand) (k : list rv -> prog A) : prog A :=
  match modes with
  | None => operands false vs k
  | Some ms =>
      let ws := machine_prepared stack_layout marks code 0 ms vs in
      if interfere ws then sequel choose (fun n => in_any_order n ws k)
      else in_turn ws k
  end.

Definition operand_of (e : expr) (still : bool) (m : prog rv) : operand :=
  Operand (role_of e) (match moved_names e with [] => false | _ => true end) still m.
(* An operand that does nothing: a literal, the name of an object, a member of
   one that is no reference, such a name given up, or a braced value of one
   element that is itself a value and is converted without a step. What it
   hands on is read off the names in scope and off no store. *)
Fixpoint resting (sc : scope) (env : links) (e : expr) : option rv :=
  match e with
  | EInt z s => match literal_value z s with Some v => Some (RVal v) | None => None end
  | EBool b => Some (RVal (VBool b))
  | EChr c => Some (RVal (VInt KChar c))
  | ENull => Some (RVal (VPtr None))
  | EThis => match this_place env with Some p => Some (RVal (VPtr (Some p))) | None => None end
  | EId x _ =>
      if String.eqb x "std::is_same_v" then None else
      match assoc x env with
      | Some (LObj _ p) | Some (LRef _ p) => Some (RLoc p)
      | Some _ => None
      | None =>
          if existsb (fun f => String.eqb (fld_name f) x) (fields_of_class N (sc_class sc)) then
            match this_place env, intern x with
            | Some p, Some f => if member_of x (reference_fields T) then None else Some (RLoc (member p f))
            | _, _ => None
            end
          else match enumerator N sc x with
          | Some v => Some (RVal v)
          | None => match scoped_lookup global sc x with Some v => Some (RVal v) | None => None end
          end
      end
  | EMember a f =>
      if member_of f (reference_fields T) then None else
      match resting sc env a, intern f with
      | Some (RLoc p), Some s => Some (RLoc (member p s))
      | Some (RMove p), Some s => Some (RMove (member p s))
      | _, _ => None
      end
  | ECall (EId f []) [a] =>
      if gives_up f && negb (drops_self env a) then
        match assoc f env, resting sc env a with
        | None, Some r => Some match r with RLoc p => RMove p | _ => r end
        | _, _ => None
        end
      else None
  | EBraced t [a] =>
      if drops_self env a then None else
      match resolved sc t, resting sc env a with
      | Some u, Some (RVal v) =>
          if aggregate T u 1 then
            match u with
            | RSpan | RStr | RVec _ => None
            | _ => match coerce layout conversion_depth u (VInit [v]) with Some w => Some (RVal w) | None => None end
            end
          else None
      | _, _ => None
      end
  | _ => None
  end%list.
Definition rests (sc : scope) (env : links) (e : expr) : bool :=
  match resting sc env e with Some _ => true | None => false end.

(* Type arguments; the class of a generic lambda's parameter is its object's. *)
Fixpoint type_arguments {A} (sc : scope) (env : links) (ts : list cty) (k : list (option rty) -> prog A) : prog A :=
  match ts with
  | [] => k []
  | t :: ts =>
      match match t with TyName n [] => assoc n env | _ => None end with
      | Some (LTypeOf p) =>
          v <- peek p ;
          type_arguments sc env ts (fun us => k (match v with VObj c _ => Some (RClass c) | _ => None end :: us))
      | Some (LType u) => type_arguments sc env ts (fun us => k (Some u :: us))
      | _ => type_arguments sc env ts (fun us => k (resolved sc t :: us))
      end
  end%list.

(* What [expr.cond] does to the arm it takes. *)
Definition take_arm (rule : arm_rule) (copy : arm_copy) (m : prog rv) : prog rv :=
  let settle (r : rv) :=
    match copy, r with
    | CopyNone, _ | CopyUnknown, RVal _ => done r
    | CopyValue, _ => v <- obtain r ; done (RVal v)
    | CopyUnknown, _ => fault Construct
    end in
  match rule with
  | ArmSame => match copy with CopyNone => m | _ => r <- m ; settle r end
  | ArmValue v => done (RVal v)
  | ArmConvert k c =>
      r <- m ; v <- read r ;
      match v with VInt l z => if ikind_eqb k l then done (RVal (VInt c (convert c z))) else fault Integer | _ => fault Integer end
  | ArmUnknown =>
      r <- m ; v <- match r with RVal v => done v | RLoc p | RMove p => peek p end ;
      match v with VInt _ _ | VEnum _ _ | VUninit _ => fault Integer | _ => settle r end
  | ArmRefused => fault Construct
  end.
Definition range_over (r : rv) (body : place -> prog control) : prog control :=
  let over x := ps <- elements x ; for_each ps body in
  match r with
  | RVal (VSpan _ _ _) | RLoc _ | RMove _ => over r
  | RVal (VInit vs) => with_cell (VVec RAny vs) (fun p => over (RLoc p))
  | RVal v => with_cell v (fun p => over (RLoc p))
  end.
(* A loop over a table goes by the iterator from begin() to end(), with a call
   of `*` and one of `++` in every turn ([stmt.ranged]/1). It ends when the two
   iterators are equal; `rows` is only what bounds the recursion. *)
Definition same_spot (a b : rv) : bool :=
  match a, b with RVal (VIter _ m), RVal (VIter _ n) => Nat.eqb m n | _, _ => false end.
Fixpoint turns_over (star step : positive) (rows : nat) (it last : rv) (body : place -> prog control) : prog control :=
  if same_spot it last then done CNext else
  match rows with
  | O => fault Control
  | S rows =>
      x <- call star [it]%list ;
      c <- match x with RLoc q => body q | _ => fault Control end ;
      match c with
      | CBreak => done CNext
      | CReturn r => done (CReturn r)
      | CNext | CContinue => it <- call step [it]%list ; turns_over star step rows it last body
      end
  end.
Definition range_from (sc : scope) (e : expr) (r : rv) (body : place -> prog control) : prog control :=
  if Marks.table_here M sc e then
    match Marks.table_entry M (Marks.Calls "begin") [], Marks.table_entry M (Marks.Calls "end") [],
          Marks.table_entry M Marks.Reads [], Marks.table_entry M Marks.Advances [], r with
    | Some first, Some past, Some star, Some step, RLoc p =>
        v <- load p ;
        match v with
        | VMap _ _ _ rows =>
            it <- call first [r] ; last <- call past [r] ; turns_over star step (List.length rows) it last body
        | _ => range_over r body
        end
    | _, _, _, _, _ => range_over r body
    end%list
  else range_over r body.
(* The value of the object x at p as `return x;` takes it. An object with a
   table in it leaves by the move constructor of the table. *)
Definition leaving (sc : scope) (x : string) (p : place) : prog value :=
  if Marks.given_here M sc x then
    match Marks.table_entry M Marks.Gives [true]%list with Some i => a <- call i [RMove p]%list ; read a | None => load p end
  else load p.
Definition lambda_result (sc : scope) (r : option cty) : option result_kind :=
  match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end.

(* The arguments of a call that are operands, each with how it is evaluated,
   and the elements of a braced list, which are initialized in order. *)
Definition roles_in (skip still : expr -> bool) (one : expr -> prog rv) : list expr -> list operand :=
  fix roles es := match es with
    | [] => []
    | e :: es => if skip e then roles es else operand_of e (still e) (one e) :: roles es end%list.
Definition argument_list (one : expr -> prog rv) : list expr -> prog (list value) :=
  fix values es := match es with
    | [] => done []
    | e :: es => r <- one e ; v <- obtain r ; vs <- values es ; done (v :: vs) end%list.
(* What std::visit calls for one alternative. *)
Definition instance (sc : scope) (env : links) (e : expr) : place -> prog rv :=
  match e with
  | ELambda _ ps r body => match lambda_result sc r with
      | Some kind => fun q => apply (Lambda false sc kind ps body env) [RLoc q]
      | None => fun _ => fault Control end
  | _ => fun _ => fault Control end.

(* Expressions. *)
Fixpoint eval (sc : scope) (env : links) (e : expr) {struct e} : prog rv :=
  let evals es k := operands false (roles_in (drops_self env) (rests sc env) (eval sc env) es) k in
  let units i code es k := parameter_units layout M code (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))
    (roles_in (drops_self env) (rests sc env) (eval sc env) es) k in
  match e with
  | EInt z s => v <- given Integer (literal_value z s) ; done (RVal v)
  | EBool b => done (RVal (VBool b))
  | EStr s => acquire [Text (String.length s)] ;; done (RVal (VStr s))
  | EChr c => done (RVal (VInt KChar c))
  | ENull => done (RVal (VPtr None))
  | EThis => match this_place env with Some p => done (RVal (VPtr (Some p))) | None => fault Access end
  | EId x targs =>
      if String.eqb x "std::is_same_v" then
        match targs with
        | [TyName a []; b] =>
            match assoc a env, resolved sc b with
            | Some (LTypeOf p), Some t => v <- peek p ; done (RVal (VBool (has_type t v)))
            | _, _ => fault Control
            end
        | _ => fault Control
        end
      else variable_named sc env x
  | EMember a f =>
      r <- eval sc env a ;
      match intern f with Some s => field_access (member_of f (reference_fields T)) s r | None => fault Access end
  | EArrow a f =>
      r <- eval sc env a ; q <- table_call (Marks.iterator_here M sc a) Marks.Follows r [] (arrow (arrows T) r) ;
      match intern f with Some s => field_access (member_of f (reference_fields T)) s q | None => fault Access end
  | EIndex a i =>
      r <- eval sc env a ; j <- eval sc env i ;
      match object_class sc env a with
      | Some c => marked_index c r j
      | None => table_call (Marks.table_here M sc a) Marks.Subscripts r [j] (index_any (functors T) r j)
      end
  | EList es => vs <- argument_list (eval sc env) es ; done (RVal (VInit vs))
  | EBraced t es =>
      match resolved sc t with
      | Some u => operands true (roles_in (drops_self env) (rests sc env) (eval sc env) es)
          (fun rs => v <- constructed u true rs ; done (RVal v))
      | None => fault Construct
      end
  | EUn UDeref a => r <- eval sc env a ; dereference (stars T) r
  | EUn UAddr a => r <- eval sc env a ;
      match r with RLoc p => done (RVal (VPtr (Some p))) | _ => fault Access end
  | EUn UPreInc a => r <- eval sc env a ;
      match r with RLoc p => compound layout BAdd p (RVal (VInt (KI 32) 1)) | _ => fault Access end
  | EUn UPreDec a => r <- eval sc env a ;
      match r with RLoc p => compound layout BSub p (RVal (VInt (KI 32) 1)) | _ => fault Access end
  | EUn UNot a => r <- eval sc env a ; b <- truth (casts T) r ; done (RVal (VBool (negb b)))
  | EUn op a => r <- eval sc env a ; v <- read r ; w <- prefix_unary op v ; done (RVal w)
  | EBin BLogAnd a b =>
      r <- eval sc env a ; x <- truth (casts T) r ;
      if x then r <- eval sc env b ; y <- truth (casts T) r ; done (RVal (VBool y)) else done (RVal (VBool false))
  | EBin BLogOr a b =>
      r <- eval sc env a ; x <- truth (casts T) r ;
      if x then done (RVal (VBool true)) else r <- eval sc env b ; y <- truth (casts T) r ; done (RVal (VBool y))
  (* The operands of a shift are ordered ([expr.shift]/4), those of the other
     operators unsequenced. *)
  | EBin op a b =>
      let us := [operand_of a (rests sc env a) (eval sc env a); operand_of b (rests sc env b) (eval sc env b)]%list in
      if match op with BShl | BShr => false | _ => interfere us end
      then operands false (map (operator_operand (calls_only T (declared env) a b)) us) (fun rs => match rs with
             | [r; q] => x <- read r ; y <- read q ; v <- binary op x y ; done (RVal v)
             | _ => fault Control end%list)
      else r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary op x y ; done (RVal v)
  | EAssign a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with RLoc p => assign_from layout p r | _ => fault Access end
  | EOpAssign op a b =>
      r <- eval sc env b ; q <- eval sc env a ;
      match q with RLoc p => compound layout op p r | _ => fault Access end
  | ECond c a b =>
      r <- eval sc env c ; x <- truth (casts T) r ;
      let ta := arm_type N global T sc (declared env) a b in let tb := arm_type N global T sc (declared env) b a in
      let ca := static_category N global T sc (declared env) a in
      let cb := static_category N global T sc (declared env) b in
      if x then take_arm (arm_rule_of a ta tb) (arm_copy_of ta tb ca cb) (eval sc env a)
      else take_arm (arm_rule_of b tb ta) (arm_copy_of tb ta cb ca) (eval sc env b)
  | ECast t a =>
      match resolved sc t with
      | Some u => r <- eval sc env a ; v <- read r ; w <- cast u v ; done (RVal w)
      | None => fault Integer
      end
  | ECall (EId f targs) es =>
      match assoc f env with
      | Some (LFun g) => evals es (apply g)
      | Some _ => fault Control
      | None =>
          if String.eqb f "std::visit" then
            match es with
            | a :: fs => x <- eval sc env a ; visit_instances (map (instance sc env) fs) x
            | [] => fault Library
            end
          else if String.eqb f "std::ranges::merge" then
            match es with
            | [a; b; o; ELambda _ ps _ body] =>
                x <- eval sc env a ; y <- eval sc env b ; z <- eval sc env o ;
                merge (fun p q =>
                  r <- apply (Lambda false sc (ByValue (RInt KBool)) ps body env) [RLoc p; RLoc q] ;
                  truth (casts T) r) x y z
            | _ => fault Library
            end
          else if is_library f && negb (String.eqb f "std::string") then
            type_arguments sc env targs (fun us => evals es (library_function f us))
          else match resolved sc (TyName f targs) with
          | Some t => evals es (fun rs => v <- constructed t false rs ; done (RVal v))
          | None => fault Control
          end
      end
  | ECall (EFunction i) es =>
      units i (conversion_code sc env i es) es (call (Marks.variant (Marks.mk_limit M) i (handed sc env i es)))
  | ECall (EMethod a through c i) es =>
      r <- eval sc env a ;
      if through then q <- arrow (arrows T) r ; units i None es (call_member c i q) else units i None es (call_member c i r)
  | ECall (EMember a m) es =>
      r <- eval sc env a ;
      match object_class sc env a with
      | Some c => evals es (marked_method c m r)
      | None => evals es (table_method (Marks.table_here M sc a) m r)
      end
  | ECall (EArrow a m) es => r <- eval sc env a ; q <- arrow (arrows T) r ; evals es (library_method (functors T) m q)
  | ECall _ _ | EExpand _ | ELambda _ _ _ _ | EFunction _ | EMethod _ _ _ _ => fault Control
  end.

(* An initializer of an object of type t. *)
Definition init_value (sc : scope) (env : links) (t : rty) (i : init) : prog value :=
  let roles := roles_in (fun _ => false) (rests sc env) (eval sc env) in
  match i with
  | INone => if aggregate T t 0 then given Construct (fresh layout 8 t) else fault Construct
  | IEq e => r <- eval sc env e ; into layout t r
  | IParen es => operands false (roles es) (fun rs => constructed t false rs)
  | IBrace es => operands true (roles es) (fun rs => constructed t true rs)
  end.
(* A condition, and what follows in the scope of the name it may declare. *)
Definition test (sc : scope) (env : links) (c : condition) (k : links -> bool -> prog control) : prog control :=
  match c with
  | CExpr e => r <- eval sc env e ; x <- truth (casts T) r ; k env x
  | CDecl t x e =>
      r <- eval sc env e ;
      declare sc t x r env (fun env =>
        match env with
        | (_, (LObj _ p | LRef _ p)) :: _ => b <- truth (casts T) (RLoc p) ; k env b
        | _ => fault Control
        end)
  end.

(* The groups of a switch on v, and the first handler for an exception. *)
Definition case_label (sc : scope) (v : value) (l : label) : option value :=
  match l with
  | LCase (EId x _) => match enumerator N sc x with Some w => Some w | None => Some VUnit end
  | LCase (EInt z s) => match literal_value z s, v with Some (VInt _ z), VInt k _ => Some (VInt k z) | _, _ => Some VUnit end
  | LCase _ => Some VUnit
  | LDefault => None
  end.
Definition switch_groups (sc : scope) (one : stmt -> prog control) (v : value)
    : list (list label * stmt) -> list (list (option value) * prog control) :=
  fix go gs := match gs with [] => [] | (ls, s) :: gs => (map (case_label sc v) ls, one s) :: go gs end%list.
Definition handler (ex : exception_kind) (one : stmt -> prog control) : list (option cty * stmt) -> option (prog control) :=
  fix go hs := match hs with
    | [] => None
    | (t, h) :: hs => if catches t ex then Some (one h) else go hs end.

(* k is the rest of the enclosing block: the objects a declaration makes live
   until it is done. *)
Fixpoint exec_stmt (sc : scope) (kind : result_kind) (current : option exception_kind) (env : links)
    (s : stmt) (k : links -> prog control) {struct s} : prog control :=
  match s with
  | SSkip | SStaticAssert => k env
  | SSeq a b => exec_stmt sc kind current env a (fun env => exec_stmt sc kind current env b k)
  | SBlock a => then_ (exec_stmt sc kind current env a (fun _ => done CNext)) (k env)
  | SExpr e => _ <- eval sc env e ; k env
  | SDecl t x (IEq (ELambda _ ps r body)) =>
      match lambda_result sc r with
      | None => fault Control
      | Some rk =>
          match ps with
          | Param _ y :: qs => if String.eqb y "self"
              then k ((x, LFun (Lambda true sc rk qs body env)) :: env)%list
              else k ((x, LFun (Lambda false sc rk ps body env)) :: env)%list
          | [] => k ((x, LFun (Lambda false sc rk ps body env)) :: env)%list
          end
      end
  | SDecl t x i =>
      if is_reference t then
        match i with
        | IEq e => r <- eval sc env e ; declare sc t x r env k
        | _ => fault Construct
        end
      else match local_type N sc (declared env) t with
      | None => fault Construct
      | Some u => v <- init_value sc env u i ;
          with_object (constructed_class t i) u v
            (fun p => k ((x, LObj (declared_type N global T sc (declared env) u i) p) :: env)%list)
      end
  | SBind t xs e => r <- eval sc env e ; declare_names sc t xs r env k
  | SUsing x t =>
      match declared_like t with
      | Some y =>
          match assoc y env with
          | Some (LObj _ p) | Some (LRef _ p) => k ((x, LTypeOf p) :: env)%list
          | _ => fault Control
          end
      | None => match resolved sc t with Some u => k ((x, LType u) :: env)%list | None => fault Control end
      end
  | SReturn None => done (CReturn (RVal VUnit))
  | SReturn (Some e) =>
      match e, kind with
      | EId x _, ByValue t =>
          match assoc x env with
          | Some (LObj _ p) => v <- leaving sc x p ; w <- initialize layout t v ; done (CReturn (RVal w))
          | _ => r <- eval sc env e ; finish kind r
          end
      | _, _ => r <- eval sc env e ; finish kind r
      end
  | SReturnList es =>
      match kind with
      | ByValue t =>
          vs <- argument_list (eval sc env) es ; v <- initialize layout t (VInit vs) ; done (CReturn (RVal v))
      | ByReference => fault Construct
      end
  | SIf _ first c a b =>
      then_ (exec_stmt sc kind current env first (fun env =>
        test sc env c (fun env x =>
          if x then exec_stmt sc kind current env a (fun _ => done CNext)
          else exec_stmt sc kind current env b (fun _ => done CNext)))) (k env)
  | SWhile (CExpr c) a =>
      then_ (repeat (r <- eval sc env c ; truth (casts T) r)
               (exec_stmt sc kind current env a (fun _ => done CNext)) (done CNext)) (k env)
  | SWhile c a =>
      then_ (repeat (done true)
               (test sc env c (fun env x =>
                  if x then exec_stmt sc kind current env a (fun _ => done CNext) else done CBreak)) (done CNext)) (k env)
  | SFor first c e a =>
      then_ (exec_stmt sc kind current env first (fun env =>
        repeat (r <- eval sc env c ; truth (casts T) r)
          (exec_stmt sc kind current env a (fun _ => done CNext))
          (_ <- eval sc env e ; done CNext))) (k env)
  | SForRange t xs e a =>
      let body p := match xs with
        | [x] => declare sc t x (RLoc p) env (fun env => exec_stmt sc kind current env a (fun _ => done CNext))
        | _ => declare_names sc t xs (RLoc p) env (fun env => exec_stmt sc kind current env a (fun _ => done CNext))
        end in
      let forwards := r <- eval sc env e ; range_from sc e r body in
      then_ (on_reversed e (fun a => r <- eval sc env a ; ps <- elements r ; for_each (rev ps) body) forwards) (k env)
  | SSwitch e groups =>
      r <- eval sc env e ; v <- read r ;
      then_ (switch v (switch_groups sc (fun s => exec_stmt sc kind current env s (fun _ => done CNext)) v groups)) (k env)
  | SBreak => done CBreak
  | SContinue => done CContinue
  | SThrow None => match current with Some e => throw e | None => fault Control end
  | SThrow (Some (EBraced (TyName c _) [])) => throw (exception_named c)
  | SThrow (Some _) => fault Control
  | STry a handlers =>
      then_ (catching (exec_stmt sc kind current env a (fun _ => done CNext))
        (fun ex => handler ex (fun s => exec_stmt sc kind (Some ex) env s (fun _ => done CNext)) handlers)) (k env)
  end.

(* Missing arguments are the declared defaults. *)
Definition complete {A} (sc : scope) (f : func) (args : list rv) (k : list rv -> prog A) : prog A :=
  (fix go (ds : list (option expr)) (args : list rv) (k : list rv -> prog A) : prog A := match ds, args with
   | [], [] => k []
   | _ :: ds, a :: args => go ds args (fun rs => k (a :: rs))
   | Some e :: ds, [] => r <- eval sc [] e ; go ds [] (fun rs => k (r :: rs))
   | _, _ => fault Control
   end%list) (fn_defaults f) args k.

(* Members in declaration order, from the initializer list or their default. *)
Fixpoint init_members (sc : scope) (env : links) (this : place) (inits : list (string * init))
    (fields : list field) : prog unit :=
  match fields with
  | [] => done tt
  | f :: fields =>
      match intern (fld_name f), resolved sc (fld_type f) with
      | Some s, Some t =>
          v <- match assoc (fld_name f) inits with
               | Some i =>
                   if is_reference (fld_type f) then
                     match i with
                     | IParen [e] => r <- eval sc env e ; match r with RLoc p => done (VRef p) | _ => fault Construct end
                     | _ => fault Construct
                     end
                   else init_value sc env t i
               | None => init_value sc [] t (fld_init f)
               end ;
          store false (member this s) v ;;
          init_members sc env this inits fields
      | _, _ => fault Construct
      end
  end.

Definition body_in (sc : scope) (kind : result_kind) (body : stmt) (env : links) : prog rv :=
  c <- exec_stmt sc kind None env body (fun _ => done CNext) ; returned kind c.
Definition run_function (code : BinNums.N) (f : func) (args : list rv) : prog rv :=
  let sc := scope_of f in
  let guarded (m : prog rv) := if fn_noexcept f then quiet m else m in
  match fn_body f, kind_of N sc (fn_return f) with
  | Some body, Some kind =>
      let run env args := complete sc f args (fun args =>
        bind_entry sc code 0 (fn_params f) args env (body_in sc kind body)) in
      guarded
        (if String.eqb (fn_class f) "" || fn_static f then run [] args
         else if String.eqb (fn_name f) (fn_class f ++ "::constructor") then
           match intern (fn_class f) with
           | Some c =>
               let fields := fields_of_class N (fn_class f) in
               complete sc f args (fun args =>
               with_cell (VObj c (map (fun x => (match intern (fld_name x) with Some s => s | None => 1%positive end, VMoved)) fields))
                 (fun this =>
                   bind_params sc (fn_params f) args [("this", LRef RAny this)] (fun env =>
                     init_members sc env this (fn_inits f) fields ;;
                     c <- exec_stmt sc (ByValue RUnit) None env body (fun _ => done CNext) ;
                     _ <- returned (ByValue RUnit) c ;
                     v <- peek this ; done (RVal v))))
           | None => fault Control
           end
         else match args with
         | this :: args => located this (fun p => run [("this", LRef RAny p)]%list args)
         | [] => fault Control
         end)
  | None, _ =>
      guarded match defaulted_constructor f, parameter_types N f, args with
      | true, [(_, ByRvalue)], [a] => v <- obtain a ; done (RVal v)
      | true, [_], [RMove p] => v <- obtain (RLoc p) ; done (RVal v)
      | true, [_], [a] => v <- obtain a ; done (RVal v)
      | _, _, _ => fault Control
      end
  | _, _ => fault Control
  end.

(* What a call runs: the number of a member of a marked class or of the table
   enters the operation of the library, every other number the function it is an
   entry of (Marks.entry_of), with the code of the entry. The command ends the
   frame of its caller with the result. *)
Definition function_program (function : positive -> option func) (i : positive) (args : list rv) : prog rv :=
  match Marks.mark_at M i with
  | Some mk => member_program i mk args
  | None =>
      match Marks.table_at M i with
      | Some u => table_program i u args
      | None =>
          let e := Marks.entry_of (Marks.mk_limit M) i in
          match function (fst e) with Some f => run_function (snd e) f args | None => fault Control end
      end
  end.
Definition lambda_program (f : lambda) (args : list rv) : prog rv :=
  match f with Lambda itself sc kind ps body env =>
    bind_params sc ps args (if itself then ("self", LFun f) :: env else env)%list (body_in sc kind body) end.
Definition function_body (function : positive -> option func) (i : positive) (args : list rv) : command :=
  function_program function i args Return.
Definition lambda_body (f : lambda) (args : list rv) : command := lambda_program f args Return.

End Program.
