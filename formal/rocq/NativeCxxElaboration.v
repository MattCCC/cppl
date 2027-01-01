(* Elaboration: the calls of a parsed program, resolved as a C++ compiler
   resolves them, from the static types and value categories of the arguments.

   Every expression is given its type and category ([expr.type], [basic.lval]).
   The candidates of a call are what name lookup finds at its place: lookup
   stops at the innermost scope that declares the name, sees only what is
   declared before the call or in an included file, and adds what the argument
   types associate. They are ranked by [over.match.best] on the conversion of
   each argument. The number of the one best function is put in the call. A
   call without a viable function, or without a best one, or whose best one is
   deleted, makes the program ill-formed, and it has no elaboration. So has a
   program with a form whose type is not given here: a conversion that is not
   decided counts as viable and as good as it can be where it would compete
   with the function chosen, and as not viable where it would be used.

   An assignment `a = b` to an object of a class that writes the assignment
   operator overload resolution chooses is a call of that operator on a. One
   the class defaults, like one it does not declare, stays an assignment.

   Templates are instantiated. A generic lambda is elaborated once for each
   alternative of the variant it visits, and of an `if constexpr` only the
   branch that its condition selects is elaborated and kept. The classes of
   NativeCxxHeap are class templates whose member functions are elaborated
   once, for every instance: there a conversion that depends on a template
   parameter is never decided, except that a forwarding reference takes any
   argument, so a call has the same one best function in all of them.

   Types are written as in the source with every name in full: std::uint32_t
   is `unsigned`, an alias is what it names. The fundamental types are those
   of the LP64 data model, as in NativeCxxSemantics. *)
From Stdlib Require Import ZArith List String Ascii Bool Arith FMapPositive.
From CppL Require Import NativeCxxSyntax NativeCxxLexer NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxSemantics.
Import ListNotations.
Local Open Scope string_scope.

(* An elaboration, or why there is none. *)
Inductive checked (A : Type) : Type := Fine (a : A) | Refused (why : string).
Arguments Fine {A} _.
Arguments Refused {A} _.
Definition and_then {A B} (m : checked A) (f : A -> checked B) : checked B :=
  match m with Fine a => f a | Refused w => Refused w end.
Declare Scope checked_scope.
Delimit Scope checked_scope with checked.
Notation "x <- m ; k" := (and_then m (fun x => k)) (at level 61, m at next level, right associativity) : checked_scope.
Notation "' p <- m ; k" := (and_then m (fun p => k)) (at level 61, p pattern, m at next level, right associativity) : checked_scope.
Local Open Scope checked_scope.
Definition known {A} (why : string) (o : option A) : checked A := match o with Some a => Fine a | None => Refused why end.
Definition require (b : bool) (why : string) : checked unit := if b then Fine tt else Refused why.
Fixpoint each {A B} (f : A -> checked B) (l : list A) : checked (list B) :=
  match l with [] => Fine [] | a :: l => b <- f a ; bs <- each f l ; Fine (b :: bs) end.

(* ------------------------------------------------------------------------ *)
(* Types.                                                                    *)

Definition plain (n : string) : cty := TyName n [].
Definition unqualified (t : cty) : cty := match t with TyConst t => t | _ => t end.
Definition is_const (t : cty) : bool := match t with TyConst _ => true | _ => false end.
Definition constant (t : cty) : cty := match t with TyConst _ | TyRef _ | TyRRef _ => t | _ => TyConst t end.
(* A part of a const object is const. *)
Definition part_of (whole : cty) (t : cty) : cty := if is_const whole then constant t else t.
Definition referred (t : cty) : cty := match t with TyRef t | TyRRef t => t | _ => t end.
Definition size_type : cty := plain "unsigned long".
Definition truth_type : cty := plain "bool".
Definition literal_text : cty := plain "char[]".   (* a string literal: const char[N] *)
Definition text_type : cty := plain "std::string".
Definition null_type : cty := plain "std::nullptr_t".
Definition class_name (t : cty) : string := match unqualified t with TyName n _ => n | _ => "" end.
Definition named (n : string) (t : cty) : bool := String.eqb (class_name t) n.
Definition arguments_of (t : cty) : list cty := match unqualified t with TyName _ args => args | _ => [] end.
Definition same (a b : cty) : bool := same_type a b.

(* The fundamental types by signedness, conversion rank and width. *)
Definition fundamentals : list (string * (bool * nat * Z)) :=
  [("bool", (false, 0, 1%Z)); ("char", (true, 1, 8%Z)); ("signed char", (true, 1, 8%Z)); ("unsigned char", (false, 1, 8%Z));
   ("short", (true, 2, 16%Z)); ("unsigned short", (false, 2, 16%Z)); ("int", (true, 3, 32%Z)); ("unsigned", (false, 3, 32%Z));
   ("long", (true, 4, 64%Z)); ("unsigned long", (false, 4, 64%Z)); ("long long", (true, 5, 64%Z));
   ("unsigned long long", (false, 5, 64%Z)); ("__int128", (true, 6, 128%Z)); ("unsigned __int128", (false, 6, 128%Z))]%nat.
Definition spellings : list (string * string) :=
  ([("unsigned int", "unsigned"); ("std::uint8_t", "unsigned char"); ("std::uint16_t", "unsigned short");
    ("std::uint32_t", "unsigned"); ("std::uint64_t", "unsigned long"); ("std::int8_t", "signed char");
    ("std::int16_t", "short"); ("std::int32_t", "int"); ("std::int64_t", "long"); ("std::size_t", "unsigned long");
    ("std::ptrdiff_t", "long"); ("void", "void")] ++ map (fun f => (fst f, fst f)) fundamentals)%list.
Definition fundamental (t : cty) : option (bool * nat * Z) :=
  match unqualified t with TyName n [] => assoc n fundamentals | _ => None end.
Definition is_fundamental (t : cty) : bool := match fundamental t with Some _ => true | None => false end.
(* [conv.prom]: every type of a smaller rank fits in int. *)
Definition promoted (t : cty) : option cty :=
  match fundamental t with
  | Some (_, rank, _) => Some (if Nat.ltb rank 3 then plain "int" else unqualified t)
  | None => None
  end.
Definition unsigned_of_rank (rank : nat) : cty :=
  plain (match rank with 3 => "unsigned" | 4 => "unsigned long" | 5 => "unsigned long long" | _ => "unsigned __int128" end)%nat.
(* [expr.arith.conv]. *)
Definition arithmetic_result (a b : cty) : option cty :=
  match promoted a, promoted b with
  | Some a, Some b =>
      match fundamental a, fundamental b with
      | Some (sa, ra, wa), Some (sb, rb, wb) =>
          if Bool.eqb sa sb then Some (if Nat.leb rb ra then a else b)
          else
            let '(s, (rs, ws), u, (ru, wu)) := if sa then (a, (ra, wa), b, (rb, wb)) else (b, (rb, wb), a, (ra, wa)) in
            if Nat.leb rs ru then Some u
            else if Z.ltb wu ws then Some s else Some (unsigned_of_rank rs)
      | _, _ => None
      end
  | _, _ => None
  end.

(* The arguments of a class template, put for its parameters. *)
Fixpoint substitute (bound : list (string * cty)) (t : cty) : cty :=
  match t with
  | TyName n [] => match assoc n bound with Some u => u | None => t end
  | TyName n args => TyName n (map (substitute bound) args)
  | TyConst t => constant (substitute bound t)
  | TyRef t => TyRef (substitute bound t)
  | TyRRef t => TyRRef (substitute bound t)
  | TyPtr t => TyPtr (substitute bound t)
  | TyPack t => TyPack (substitute bound t)
  | TyNum _ | TyAuto | TyDecl _ => t
  end.

(* Names of a block: objects and references, with the type of the object;
   named lambdas, with whether the first parameter is the lambda itself; and
   types. *)
Inductive static_binding : Type :=
| NObject (t : cty)
| NLambda (self : bool) (parameters : list cty) (result : cty)
| NType (t : cty).
Definition static_names := list (string * static_binding).

(* An expression, or a braced list, as an argument. *)
#[warnings="-register-all"]
Inductive argument : Type :=
| Typed (t : cty) (c : category) (zero : bool)    (* zero: a literal that is a null pointer constant *)
| Braced (es : list argument).

(* ------------------------------------------------------------------------ *)
(* The program's declarations.                                               *)

(* One function: a definition with the declarations that go with it. One that
   is only declared, or deleted, is a candidate too. *)
Record entity := Entity {
  en_number : positive;
  en_function : func;
  en_defined : bool;
  en_parameters : list cty;
  en_result : cty;
  en_required : nat;
  en_declared : list (string * positive)     (* the files and the numbers of its declarations *)
}.

(* What the directives of the sources say, which the tree does not keep: the
   files that a file includes, directly or not, and the functions that its
   using-declarations name, all of them at the scope of cppl::kernel. *)
Record directives := Directives { included : list (string * list string); imported : list (string * list string) }.
Definition of_file (t : list (string * list string)) (file : string) : list string :=
  match assoc file t with Some l => l | None => [] end.

Section Elaboration.

Variable P : program.
Variable N : names.
Variable D : directives.

Definition own_class (n : string) : option class := look (nm_classes N) n.
Definition is_own_class (n : string) : bool := match own_class n with Some _ => true | None => false end.
Definition is_own_enum (n : string) : bool := match look (nm_enums N) n with Some _ => true | None => false end.

(* A type in full. A template parameter stands for itself. *)
Fixpoint full_type (fuel : nat) (sc : scope) (env : static_names) (t : cty) : option cty :=
  match fuel with
  | O => None
  | S fuel =>
      let go := full_type fuel sc env in
      let all := fix all (l : list cty) : option (list cty) := match l with
        | [] => Some []
        | a :: l => match go a, all l with Some a, Some l => Some (a :: l) | _, _ => None end end%list in
      match t with
      | TyConst t => option_map constant (go t)
      | TyRef t => option_map TyRef (go t)
      | TyRRef t => option_map TyRRef (go t)
      | TyPtr t => option_map TyPtr (go t)
      | TyPack t => option_map TyPack (go t)
      | TyNum _ => Some t
      | TyAuto | TyDecl _ => None
      | TyName n args =>
          match args, assoc n env with
          | [], Some (NType u) => Some u
          | _, _ =>
          if member_of n (sc_templates sc) then match args with [] => Some t | _ => None end
          else match assoc n spellings with
          | Some m => Some (plain m)
          | None =>
              if String.eqb n "std::decay_t" then
                match args with
                | [TyDecl x] => match assoc x env with Some (NObject u) => Some (unqualified u) | _ => None end
                | _ => None
                end
              else if is_library n then option_map (TyName n) (all args)
              else scoped_lookup (fun full =>
                match own_class full, look (nm_enums N) full with
                | Some k, _ =>
                    match args with
                    | [] => Some (TyName full (if String.eqb (sc_class sc) full || (member_of (sc_class sc) container_classes && member_of full container_classes)
                                               then map plain (cls_template k) else []))
                    | _ => option_map (TyName full) (all args)
                    end
                | None, Some _ => Some (plain full)
                | None, None =>
                    match look (nm_aliases N) full with
                    | Some u => full_type fuel (Scope (enclosing full) (sc_class sc) (sc_file sc) (sc_templates sc)) [] u
                    | None => None
                    end
                end) sc n
          end
          end
      end
  end.
Definition typed_name (sc : scope) (env : static_names) (t : cty) : option cty := full_type 16 sc env t.

(* The type of a declaration that this pass cannot name. *)
Definition unknown_type : cty := TyDecl "?".
Definition or_unknown (o : option cty) : cty := match o with Some t => t | None => unknown_type end.

(* Classes: the fields, their types with the template's arguments put in. *)
Definition bound_by (t : cty) : list (string * cty) :=
  match own_class (class_name t) with Some k => combine (cls_template k) (arguments_of t) | None => [] end.
Definition fields_typed (t : cty) : option (list (string * cty)) :=
  match own_class (class_name t) with
  | Some k =>
      (fix go (l : list field) := match l with
         | [] => Some []
         | f :: l => match typed_name (class_scope k) [] (fld_type f), go l with
                     | Some u, Some us => Some ((fld_name f, substitute (bound_by t) u) :: us)
                     | _, _ => None
                     end
         end%list) (cls_fields k)
  | None => None
  end.
(* A member of an object of type t, as [expr.ref] gives it. *)
Definition member_type (t : cty) (c : category) (f : string) : option (cty * category) :=
  let object u := Some (part_of t u, match c with Lvalue => Lvalue | _ => Xvalue end) in
  if named "std::pair" t then
    match arguments_of t with
    | [a; b] => if String.eqb f "first" then object a else if String.eqb f "second" then object b else None
    | _ => None
    end
  else match own_class (class_name t) with
  | Some k =>
      match find (fun x => String.eqb (fld_name x) f) (cls_fields k) with
      | Some x =>
          match typed_name (class_scope k) [] (fld_type x) with
          | Some (TyRef u | TyRRef u) => Some (substitute (bound_by t) u, Lvalue)
          | Some u => object (substitute (bound_by t) u)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(* Functions, numbered in source order. *)
Definition class_template (f : func) : list string :=
  match own_class (fn_class f) with Some k => cls_template k | None => [] end.
Definition is_template (f : func) : bool :=
  existsb (fun x => negb (member_of x (class_template f))) (fn_template f).
(* A function that only its own file sees. *)
Definition is_internal (f : func) : bool := fn_internal f || (String.eqb (fn_class f) "" && fn_static f).
Definition entity_of (d : positive * func) : entity :=
  let f := snd d in
  Entity (fst d) f (defined f) (map (fun p => or_unknown (typed_name (scope_of f) [] (par_type p))) (fn_params f))
    (or_unknown (typed_name (scope_of f) [] (fn_return f)))
    ((fix required (ds : list (option expr)) := match ds with
        | [] => 0 | None :: ds => S (required ds) | Some _ :: ds => required ds end) (fn_defaults f))
    [(fn_file f, fst d)].
Fixpoint all_same (xs ys : list cty) : bool :=
  match xs, ys with [], [] => true | x :: xs, y :: ys => same x y && all_same xs ys | _, _ => false end.
(* Declarations of one function. *)
Definition one_function (a b : entity) : bool :=
  let f := en_function a in let g := en_function b in
  all_same (en_parameters a) (en_parameters b) && Bool.eqb (fn_const f) (fn_const g)
  && Bool.eqb (is_internal f) (is_internal g) && (negb (is_internal f) || String.eqb (fn_file f) (fn_file g)).
Definition entities_of (ds : list entity) : list entity :=
  map (fun a => Entity (en_number a) (en_function a) (en_defined a) (en_parameters a) (en_result a) (en_required a)
                  (List.concat (map en_declared (filter (one_function a) ds))))
    (filter (fun a => en_defined a
       || negb (existsb (fun b => one_function a b && (en_defined b || Pos.ltb (en_number b) (en_number a))) ds)) ds).
Definition declarations : list entity := map entity_of (function_table P).
Definition group_entities (ds : list entity) : dictionary (list entity) :=
  PositiveMap.map entities_of (groups_of (map (fun d => (fn_name (en_function d), d)) ds)).
Definition entity_table : dictionary (list entity) := group_entities declarations.
Variable E : dictionary (list entity).
Definition entities (full : string) : list entity := match look E full with Some es => es | None => [] end.

(* "detail::BuilderFuel::Scope" is of the namespace "detail::". *)
Definition owner (name : string) : string :=
  match enclosing name with p :: _ => p | [] => "" end.
Definition without_colons (p : string) : string := substring 0 (String.length p - 2) p.
Fixpoint first_namespace (ps : list string) : string :=
  match ps with
  | [] => ""
  | p :: ps => if is_own_class (without_colons p) then first_namespace ps else p
  end.
Definition namespace_of (name : string) : string := first_namespace (enclosing name).
(* A friend is declared in a class and is no member of it: only the arguments
   of a call find it there. *)
Definition is_friend (f : func) : bool :=
  String.eqb (fn_class f) "" && is_own_class (without_colons (owner (fn_name f))).

(* ------------------------------------------------------------------------ *)
(* Conversions of arguments ([over.best.ics]).                               *)

Inductive rank : Type := RankExact | RankPromotion | RankConversion | RankUser.
Definition rank_number (r : rank) : nat := match r with RankExact => 0 | RankPromotion => 1 | RankConversion => 2 | RankUser => 3 end.
(* A member taking a forwarding reference to a map key. In this
   fragment the first argument is the map owner and its only map fixes
   the key type. The original template participates in overload resolution.
   We instantiate its body for the two argument forms checked at calls. *)
Definition forwarded_key (f : func) : option (string * cty) :=
  match fn_template f, fn_params f with
  | [x], Param (TyRef owner) _ :: Param (TyRRef (TyName y [])) _ :: rest =>
      if String.eqb x y && negb (String.eqb (fn_class f) "") && negb (fn_static f)
        && match class_template f with [] => true | _ => false end &&
        String.prefix "kernel/" (fn_file f) then
        match typed_name (scope_of f) [] owner with
        | Some t =>
          match fields_typed t with
          | Some fields =>
            match filter (fun field => named "std::map" (snd field)) fields with
            | [(_,TyName _ (key :: _))] =>
              if named "std::vector" key then Some (x,key) else None
            | _ => None end
          | _ => None end
        | _ => None end
      else None
  | _, _ => None
  end.

Variable move_codes : list (positive * positive).
Definition member_code (e : entity) (args : list argument) : checked positive :=
  let id := en_number e in
  match forwarded_key (en_function e) with
  | None => Fine id
  | Some (_,key) =>
    let bad := Refused ("the forwarded key of " ++ fn_name (en_function e)) in
    match args with
    | _ :: Typed t Lvalue _ :: _ => if same t (constant key) then Fine id else bad
    | _ :: Typed t Xvalue _ :: _ =>
      match find (fun p => Pos.eqb (fst p) id) move_codes with
      | Some (_,code) => if same t key then Fine code else bad
      | _ => bad end
    | _ => bad end
  end.

(* How a parameter that is a reference binds. *)
Inductive reference_binding : Type := NoReference | ToLvalue (const : bool) | ToRvalue.
Record conversion := Conversion {
  decided : bool;               (* false: perhaps there is none, and if there is it may be better than this *)
  ranked : rank;
  binding_of : reference_binding;
  qualifies : bool;             (* a pointer to const made from a pointer to non-const *)
  from_pointer : bool;          (* a pointer made a bool *)
  made : cty                    (* the type it makes *)
}.
Definition sure (r : rank) : option conversion := Some (Conversion true r NoReference false false unknown_type).
Definition perhaps (r : rank) : option conversion := Some (Conversion false r NoReference false false unknown_type).
Definition impossible : option conversion := None.

Definition is_container (c : string) : bool := member_of c container_classes.
Definition pointee_type (t : cty) : option cty := match unqualified t with TyPtr u => Some u | _ => None end.
Definition is_parameter (sc : scope) (t : cty) : bool :=
  match unqualified t with TyName n [] => member_of n (sc_templates sc) | TyDecl _ => true | _ => false end.
Definition same_object (a b : cty) : bool := same (unqualified a) (unqualified b).
Definition occurrences (t : cty) (l : list cty) : nat := List.length (filter (same_object t) l).
(* A class with a constructor converts other types to itself; the tree does
   not keep `explicit`. *)
Definition constructor_entities (c : string) : list entity :=
  (entities (c ++ "::constructor") ++ entities (c ++ "::defaulted constructor"))%list.
Definition converts_to_class (c : string) : bool :=
  existsb (fun e => Nat.leb (en_required e) 1 && Nat.leb 1 (List.length (en_parameters e))
     && negb (match en_parameters e with t :: _ => String.eqb (class_name (referred t)) c | [] => true end))
    (constructor_entities c).
Definition copy_constructor (t : cty) : option positive :=
  match find (fun e => String.eqb (last_component (fn_name (en_function e)) "") "constructor" &&
                       match en_parameters e with [TyRef u] => String.eqb (class_name u) (class_name t) | _ => false end)
             (constructor_entities (class_name t)) with
  | Some e => Some (en_number e) | None => None end.
Definition has_conversion_functions (c : string) : bool :=
  existsb (fun f => String.eqb (fn_class f) c &&
    match strip_prefix "operator " (last_component (fn_name f) "") with Some _ => true | None => false end) (prg_functions P).
(* The element of a range whose elements are adjacent, as seen through it. *)
Definition contiguous_element (t : cty) : option cty :=
  match arguments_of t with
  | u :: _ =>
      if named "std::vector" t || named "std::array" t then Some (part_of t u)
      else if named "std::span" t then Some u
      else if named "FrameBuffer" t then Some (constant u)
      else None
  | [] => None
  end.

(* A value of type a, as a new object of type p, where the two differ. *)
Definition convert_value (sc : scope) (p a : cty) (c : category) (zero : bool) : option conversion :=
  if is_parameter sc p || is_parameter sc a then perhaps RankExact
  else if is_fundamental p then
    if is_fundamental a then
      sure (match promoted a with Some q => if Nat.ltb (match fundamental a with Some (_, r, _) => r | None => 9 end) 3 && same_object p q
                                            then RankPromotion else RankConversion | None => RankConversion end)
    else if named "char[]" a || match pointee_type a with Some _ => true | None => false end then
      if named "bool" p then Some (Conversion true RankConversion NoReference false true p) else impossible
    else if is_own_enum (class_name a) then perhaps RankPromotion     (* the tree does not keep whether it is scoped *)
    else if has_conversion_functions (class_name a) then perhaps RankUser
    else impossible
  else match pointee_type p with
  | Some q =>
      match match pointee_type a with Some b => Some b | None => if named "char[]" a then Some (TyConst (plain "char")) else None end with
      | Some b =>
          if same_object q b then
            if is_const b && negb (is_const q) then impossible
            else Some (Conversion true RankExact NoReference (is_const q && negb (is_const b)) false p)
          else if named "void" q then
            if is_const b && negb (is_const q) then impossible else sure RankConversion
          else impossible
      | None =>
          if same_object a null_type then sure RankConversion
          else if is_fundamental a then if zero then perhaps RankConversion else impossible
          else if has_conversion_functions (class_name a) then perhaps RankUser
          else impossible
      end
  | None =>
      let n := class_name p in
      if is_own_enum n then if has_conversion_functions (class_name a) then perhaps RankUser else impossible
      else if is_own_class n then
        if converts_to_class n || has_conversion_functions (class_name a) then perhaps RankUser else impossible
      else
        let text := named "char[]" a || match pointee_type a with Some b => named "char" b | None => false end in
        let yes := match arguments_of p with
          | [] => (named "std::string" p && text) || (named "std::string_view" p && (text || named "std::string" a))
          | [q] =>
              if named "std::span" p then
                match contiguous_element a with Some u => is_const q && same_object q u | None => false end
              else named "std::optional" p && (same_object q a || named "std::nullopt_t" a)
          | [q; e] => named "std::expected" p
              && (same_object q a || (named "std::unexpected" a && match arguments_of a with [d] => same_object d e | _ => false end))
          | _ => false
          end || (named "std::variant" p && Nat.eqb (occurrences a (arguments_of p)) 1) in
        if yes then sure RankUser
        else if named "std::string" p && named "std::string_view" a then impossible       (* its constructor is explicit *)
        else perhaps RankUser
  end.

(* [over.ics.list], for the lists the kernel writes: the elements of a vector,
   the members of an aggregate and of a pair. *)
Fixpoint convert_list (convert : cty -> argument -> option conversion) (ps : list cty) (es : list argument) : bool :=
  match ps, es with
  | _, [] => true
  | p :: ps, e :: es => match convert p e with Some c => decided c | None => false end && convert_list convert ps es
  | [], _ :: _ => false
  end.
Definition bind (t : cty) (b : reference_binding) (o : option conversion) : option conversion :=
  option_map (fun c => Conversion (decided c) (ranked c) b (qualifies c) (from_pointer c) t) o.
Fixpoint convert_argument (fuel : nat) (sc : scope) (p : cty) (a : argument) : option conversion :=
  match fuel with
  | O => perhaps RankExact
  | S fuel =>
      let target := referred p in
      let binding (c : category) := match p with
        | TyRRef _ => ToRvalue | TyRef u => ToLvalue (is_const u) | _ => NoReference end in
      match a with
      | Typed t c zero =>
          if same_object target t && negb (same target unknown_type) then
            let exact := bind target (binding c) (sure RankExact) in
            match p with
            | TyRef u => if is_const u then exact
                         else match c with Lvalue => if is_const t then impossible else exact | _ => impossible end
            | TyRRef u => match c with
                          | Lvalue => impossible
                          | _ => if is_const t && negb (is_const u) then impossible else exact
                          end
            | _ => match c, copy_constructor t with
                   | Lvalue, Some _ => if is_container (class_name t) && is_container (sc_class sc) then perhaps RankExact else exact   (* a call inside the call *)
                   | _, _ => exact end
            end
          else
            let converted := bind target (binding Prvalue) (convert_value sc (unqualified target) (unqualified t) c zero) in
            match p with TyRef u => if is_const u then converted
                                    else if is_parameter sc u || is_parameter sc t then perhaps RankExact else impossible
                       | _ => converted end
      | Braced es =>
          let list := convert_argument fuel sc in
          let u := unqualified target in
          let b := binding Prvalue in
          let members :=
            if named "std::vector" u then
              match arguments_of u, es with
              | q :: _, [Typed t _ _] => same_object q t
              | q :: _, [Braced _] => false
              | q :: _, _ => convert_list list (map (fun _ => q) es) es
              | [], _ => false
              end
            else if named "std::pair" u then (match es with [] | [_; _] => true | _ => false end) && convert_list list (arguments_of u) es
            else if named "std::array" u then
              match arguments_of u, es with
              | _, [_] => false
              | [q; TyNum n], _ => Z.leb (Z.of_nat (List.length es)) n && convert_list list (map (fun _ => q) es) es
              | _, _ => false
              end
            else if is_own_class (class_name u) then
              match constructor_entities (class_name u), fields_typed u, es with
              | [], Some fs, [Typed t _ _] => negb (same_object t u) && convert_list list (map snd fs) es
              | [], Some fs, [Braced _] => false
              | [], Some fs, _ => convert_list list (map snd fs) es
              | _, _, _ => false
              end
            else match es with [] => negb (is_fundamental u) && is_library (class_name u) | _ => false end in
          let made := bind target b (if members then sure RankUser else perhaps RankExact) in
          match p with
          | TyRef v => if is_const v then made else impossible
          | _ => made
          end
      end
  end.
Definition convert_to (sc : scope) (p : cty) (a : argument) : option conversion := convert_argument 8 sc p a.
(* The argument can initialize a parameter of type p. *)
Definition accepted (sc : scope) (p : cty) (a : argument) : bool :=
  match convert_to sc p a with Some c => decided c | None => false end.

(* ------------------------------------------------------------------------ *)
(* The best viable function ([over.match.best]).                             *)

(* [over.ics.rank]: x is a better conversion of the argument than y. *)
Definition better (rvalue : bool) (x y : conversion) : bool :=
  let a := rank_number (ranked x) in let b := rank_number (ranked y) in
  Nat.ltb a b ||
  (decided x && decided y && Nat.eqb a b && negb (Nat.eqb a 3) &&
   ((negb (from_pointer x) && from_pointer y)
    || match binding_of x, binding_of y with
       | ToRvalue, ToLvalue _ => rvalue
       | ToLvalue false, ToLvalue true => true
       | _, _ => false
       end
    || (Nat.eqb a 0 && negb (qualifies x) && qualifies y))).
(* y is certainly not better than x. Two user-defined conversions to different
   types may be one function and then compare by what follows it. *)
Definition no_worse (rvalue : bool) (x y : conversion) : bool :=
  if decided x && decided y then
    negb (better rvalue y x)
    && (negb (Nat.eqb (rank_number (ranked x)) 3 && Nat.eqb (rank_number (ranked y)) 3) || same_object (made x) (made y))
  else better rvalue x y.
(* One candidate with the conversion of every argument; None: a conversion
   that does not count, of the object to a static member function. *)
Definition viable := (entity * list (option conversion))%type.
Fixpoint compare_conversions (rvalues : list bool) (xs ys : list (option conversion)) : bool * bool :=
  match xs, ys, rvalues with
  | x :: xs, y :: ys, r :: rs =>
      let (none_worse, some_better) := compare_conversions rs xs ys in
      match x, y with
      | Some x, Some y => (no_worse r x y && none_worse, better r x y || some_better)
      | _, _ => (none_worse, some_better)
      end
  | _, _, _ => (true, false)
  end.
Definition beats (rvalues : list bool) (x y : viable) : bool :=
  let (none_worse, some_better) := compare_conversions rvalues (snd x) (snd y) in none_worse && some_better.
Definition certain (x : viable) : bool := forallb (fun c => match c with Some c => decided c | None => true end) (snd x).
Definition is_rvalue (a : argument) : bool := match a with Typed _ Lvalue _ => false | _ => true end.

Fixpoint conversions (sc : scope) (ps : list cty) (args : list argument) : option (list (option conversion)) :=
  match ps, args with
  | _, [] => Some []
  | p :: ps, a :: args =>
      match convert_to sc p a, conversions sc ps args with Some c, Some cs => Some (Some c :: cs) | _, _ => None end
  | [], _ :: _ => None
  end%list.
(* [temp.deduct.call]: a function template is considered where each of its own
   parameters is deduced from a forwarding reference `U&&` or from a trailing
   pack of them, which take any object as it is. *)
Definition own_parameters (f : func) : list string := filter (fun x => negb (member_of x (class_template f))) (fn_template f).
Definition forwarding_of (f : func) (p : cty) : option string :=
  match p with
  | TyRRef (TyName u []) | TyPack (TyRRef (TyName u [])) => if member_of u (own_parameters f) then Some u else None
  | _ => None
  end.
Fixpoint mentions (xs : list string) (t : cty) : bool :=
  match t with
  | TyName n args => member_of n xs || existsb (mentions xs) args
  | TyConst t | TyRef t | TyRRef t | TyPtr t | TyPack t => mentions xs t
  | TyNum _ | TyAuto | TyDecl _ => false
  end.
Definition is_pack_type (t : cty) : bool := match t with TyPack _ => true | _ => false end.
Definition is_expansion (a : argument) : bool := match a with Typed t _ _ => is_pack_type t | Braced _ => false end.
Definition has_pack (ps : list cty) : bool := existsb is_pack_type ps.
Definition deducible (f : func) (ps : list cty) : bool :=
  let found := List.concat (map (fun p => match forwarding_of f p with Some u => [u] | None => [] end) ps) in
  forallb (fun x => member_of x found) (own_parameters f)
  && forallb (fun p => match forwarding_of f p with Some _ => true | None => negb (mentions (own_parameters f) p) && negb (is_pack_type p) end) ps
  && negb (has_pack (removelast ps)).
Definition forwards_to (a : argument) : option conversion :=
  match a with
  | Typed t c _ => Some (Conversion true RankExact (match c with Lvalue => ToLvalue (is_const t) | _ => ToRvalue end) false false t)
  | Braced _ => impossible
  end.
Fixpoint deduced_conversions (sc : scope) (f : func) (ps : list cty) (args : list argument) : option (list (option conversion)) :=
  match ps with
  | [] => match args with [] => Some [] | _ => None end
  | [TyPack _] =>
      if existsb (fun a => match forwards_to a with Some _ => false | None => true end) args then None else Some (map forwards_to args)
  | p :: ps =>
      match args with
      | [] => Some []
      | a :: args =>
          match match forwarding_of f p with Some _ => if is_expansion a then perhaps RankExact else forwards_to a | None => convert_to sc p a end,
                deduced_conversions sc f ps args with
          | Some c, Some cs => Some (Some c :: cs)
          | _, _ => None
          end
      end
  end%list.
(* The candidate on these arguments, if it is viable, with the arguments of
   its class template. The object is the first argument of a member function. *)
Definition consider (sc : scope) (bound : list (string * cty)) (object : option (cty * category)) (args : list argument)
    (e : entity) : list viable :=
  let f := en_function e in
  let ps := map (substitute bound) (en_parameters e) in
  let unknown := [(e, map (fun _ => perhaps RankExact) (match object with Some _ => Braced [] :: args | None => args end))]%list in
  if existsb is_expansion args && negb (has_pack ps) then unknown
  else if negb (if has_pack ps then Nat.leb (en_required e) (S (List.length args))
                else Nat.leb (en_required e) (List.length args) && Nat.leb (List.length args) (List.length ps)) then []
  else if is_template f && negb (deducible f ps) then unknown
  else
    let rest := if is_template f then deduced_conversions sc f ps args else conversions sc ps args in
    match object, rest with
    | _, None => []
    | None, Some cs => [(e, cs)]
    | Some (t, _), Some cs =>
        if fn_static f then [(e, None :: cs)]
        else if is_const t && negb (fn_const f) then []
        else [(e, Some (Conversion true RankExact (ToLvalue (fn_const f)) false false t) :: cs)]
    end%list.
Definition explain (f : string) (cs : list entity) (found : list viable) : string :=
  match cs, found with
  | [], _ => "no declaration of " ++ f
  | _, [] => "no viable function for " ++ f
  | _, [_] => "a conversion that is not decided in a call of " ++ f
  | _, _ => "an ambiguous call of " ++ f
  end.
(* What is viable among the candidates of a call, and the one best function,
   whether it has a definition or not. *)
Definition best_call (sc : scope) (bound : list (string * cty)) (object : option (cty * category))
    (args : list argument) (cs : list entity) : list viable * option entity :=
  let found := List.concat (map (consider sc bound object args) cs) in
  let rvalues := map is_rvalue (match object with Some (t, c) => Typed t c false :: args | None => args end) in
  (found,
   match find (fun x => certain x && forallb (fun y => Pos.eqb (en_number (fst x)) (en_number (fst y)) || beats rvalues x y) found) found with
   | Some (e, _) => Some e
   | None => None
   end).
Definition resolve_call (sc : scope) (f : string) (bound : list (string * cty)) (object : option (cty * category))
    (args : list argument) (cs : list entity) : checked entity :=
  match best_call sc bound object args cs with
  | (_, Some e) => _ <- require (en_defined e) ("a function without a definition in a call of " ++ f) ; Fine e
  | (found, None) => Refused (explain f cs found)
  end.

(* ------------------------------------------------------------------------ *)
(* Name lookup.                                                              *)

Section Place.

Variable sc : scope.
Variable here : positive.         (* the number of the function the call stands in *)

Definition declared_here (e : entity) : bool :=
  existsb (fun d => (String.eqb (fst d) (sc_file sc) && Pos.leb (snd d) here)
                    || member_of (fst d) (of_file (included D) (sc_file sc)))
    (en_declared e).
Definition seen (e : entity) : bool :=
  let f := en_function e in
  (negb (is_internal f) || String.eqb (fn_file f) (sc_file sc)) && (negb (String.eqb (fn_class f) "") || declared_here e).
(* [basic.lookup.argdep]: the namespaces and the classes of the arguments. *)
Fixpoint classes_in (t : cty) : list string :=
  match t with
  | TyName n args => (if is_own_class n || is_own_enum n then [n] else []) ++ List.concat (map classes_in args)
  | TyConst t | TyRef t | TyRRef t | TyPtr t | TyPack t => classes_in t
  | _ => []
  end%list.
Definition associated (f : string) (args : list argument) : list entity :=
  let cs := deduplicate (List.concat (map (fun a => match a with Typed t _ _ => classes_in t | Braced _ => [] end) args)) [] in
  (List.concat (map (fun n => filter (fun e => seen e && negb (is_friend (en_function e)) && String.eqb (fn_class (en_function e)) "")
                                (entities (n ++ f))) (deduplicate (map namespace_of cs) [])) ++
   List.concat (map (fun c => filter (fun e => is_friend (en_function e)) (entities (c ++ "::" ++ f))) cs))%list.
Definition is_qualified (f : string) : bool := negb (String.eqb (last_component f "") f).
Definition candidates (f : string) (args : list argument) : list entity :=
  let usable (full : string) := filter (fun e => seen e && negb (is_friend (en_function e))) (entities full) in
  let files := sc_file sc :: of_file (included D) (sc_file sc) in
  let brought (full : string) := List.concat (map (fun file =>
    List.concat (map (fun q => if String.eqb (last_component q "") full then usable q else []) (of_file (imported D) file))) files) in
  let found := scoped_lookup (fun full => match usable full ++ brought full with [] => None | es => Some es end)%list sc f in
  let usual := match found with Some es => es | None => [] end in
  if is_qualified f || existsb (fun e => negb (String.eqb (fn_class (en_function e)) "")) usual then usual
  else (usual ++ filter (fun e => negb (existsb (fun d => Pos.eqb (en_number d) (en_number e)) usual)) (associated f args))%list.
Definition members_named (t : cty) (f : string) : list entity := entities (class_name t ++ "::" ++ f).


(* ------------------------------------------------------------------------ *)
(* The library's types.                                                      *)

Definition iterator_to (t : cty) : cty := TyName "iterator" [t].
Definition plain_value (t : cty) : checked (cty * category) := Fine (t, Prvalue).
Definition nothing : checked (cty * category) := plain_value (plain "void").
(* The rows of a map: the key of a row is const. *)
Definition row_type (k v : cty) : cty := TyName "std::pair" [constant k; v].
(* What the elements of an object used as a range are: lvalues of this type. *)
Definition element_type (t : cty) : option cty :=
  if named "std::string" t then Some (part_of t (plain "char"))
  else if named "std::string_view" t then Some (constant (plain "char"))
  else match contiguous_element t with
  | Some u => Some u
  | None =>
      match arguments_of t with
      | k :: v :: _ => if named "std::map" t then Some (part_of t (row_type k v))
                       else if named "detail::OrderedTable" t then Some (constant (row_type k v)) else None
      | _ => None
      end
  end.
(* What `*` gives. *)
Definition pointed_type (t : cty) (c : category) : option (cty * category) :=
  let inner (u : cty) := Some (part_of t u, match c with Lvalue => Lvalue | _ => Xvalue end) in
  match unqualified t with
  | TyPtr u => Some (u, Lvalue)
  | TyName _ (u :: _) =>
      if named "iterator" t || named "std::unique_ptr" t || named "std::shared_ptr" t then Some (u, Lvalue)
      else if named "std::optional" t || named "std::expected" t then inner u
      else None
  | _ => None
  end.
Definition library_call (f : string) (targs : list cty) (args : list argument) : checked (cty * category) :=
  let called g := String.eqb f g in
  let refused := Refused ("the library function " ++ f) in
  match args, targs with
  | [Typed t c _], _ =>
      if called "std::move" then Fine (t, Xvalue)
      else if called "std::forward" then
        (* of a forwarding reference: an lvalue or an xvalue, as it was given *)
        match targs with [u] => if is_parameter sc u && same t u then Fine (u, Xvalue) else refused | _ => refused end
      else if called "std::forward_as_tuple" then plain_value (plain "std::tuple")
      else if called "std::destroy_at" then match pointee_type t with Some _ => nothing | None => refused end
      else if called "std::addressof" then match c with Lvalue => plain_value (TyPtr t) | _ => refused end
      else if called "std::back_inserter" then plain_value (TyName "std::back_insert_iterator" [t])
      else if called "std::unexpected" then plain_value (TyName "std::unexpected" [unqualified t])
      else if called "std::to_string" then if is_fundamental t then plain_value text_type else refused
      else if called "std::bit_width" then plain_value (plain "int")
      else if called "std::views::reverse" then plain_value (TyName "std::ranges::reverse_view" [t])
      else if member_of f ["std::is_eq"; "std::is_neq"; "std::is_lt"; "std::is_gt"; "std::is_lteq"] then
        if named "std::strong_ordering" t then plain_value truth_type else refused
      else match targs with
      | [u] =>
          if called "std::holds_alternative" then
            if named "std::variant" t && Nat.eqb (occurrences u (arguments_of t)) 1 then plain_value truth_type else refused
          else if called "std::get" then
            if named "std::variant" t && Nat.eqb (occurrences u (arguments_of t)) 1
            then Fine (part_of t u, match c with Lvalue => Lvalue | _ => Xvalue end) else refused
          else if called "std::get_if" then
            match pointee_type t with
            | Some v => if named "std::variant" v && Nat.eqb (occurrences u (arguments_of v)) 1
                        then plain_value (TyPtr (part_of v u)) else refused
            | None => refused
            end
          else if called "std::make_unique" then
            if accepted sc (unqualified u) (Typed t c false) then plain_value (TyName "std::unique_ptr" [u]) else refused
          else refused
      | _ => refused
      end
  | [Typed t c _; Typed u d _], _ =>
      if called "std::min" || called "std::max" then
        match targs with
        | [v] => if is_fundamental v && is_fundamental t && is_fundamental u then Fine (constant v, Lvalue) else refused
        | [] => if same_object t u then Fine (constant t, Lvalue) else refused
        | _ => refused
        end
      else if called "std::swap" then if same t u && negb (is_const t) then nothing else refused
      else if called "std::cmp_less" then if is_fundamental t && is_fundamental u then plain_value truth_type else refused
      else if called "std::construct_at" then
        (* T(std::forward<U>(value)) is for the caller of the template to have *)
        match pointee_type t with
        | Some v => if negb (is_const v) && (same_object v u || is_parameter sc u) then plain_value t else refused
        | None => refused
        end
      else refused
  | [Typed t _ _; Typed u _ _; Typed v _ _], [] =>
      if member_of f ["__builtin_add_overflow"; "__builtin_sub_overflow"; "__builtin_mul_overflow"]
         && is_fundamental t && is_fundamental u && match pointee_type v with Some w => is_fundamental w | None => false end
      then plain_value truth_type else refused
  | [], [u] =>
      if called "std::make_shared" then plain_value (TyName "std::shared_ptr" [u])
      else if called "std::numeric_limits::max" then plain_value (unqualified u)
      else refused
  | _, _ => refused
  end.
(* The members of the library's classes. One that changes the object needs an
   object that is not const. *)
Definition library_member (t : cty) (c : category) (m : string) (args : list argument) : checked (cty * category) :=
  let called g := String.eqb m g in
  let among l := member_of m l in
  let refused := Refused ("the member " ++ m ++ " of " ++ class_name t) in
  let inner (u : cty) := Fine (part_of t u, match c with Lvalue => Lvalue | _ => Xvalue end) in
  let writable (r : checked (cty * category)) := if is_const t then refused else r in
  let takes (ps : list cty) := Nat.eqb (List.length ps) (List.length args) && forallb (fun x => accepted sc (fst x) (snd x)) (combine ps args) in
  (* T(args), for an element made in place. *)
  let makes (u : cty) (args : list argument) := match args with
    | [] => true
    | [a] => accepted sc u a
    | _ => match constructor_entities (class_name u), fields_typed u with
           | [], Some fs => Nat.leb (List.length args) (List.length fs) && forallb (fun x => accepted sc (fst x) (snd x)) (combine (map snd fs) args)
           | _, _ => named "std::pair" u && Nat.eqb (List.length args) 2 && forallb (fun x => accepted sc (fst x) (snd x)) (combine (arguments_of u) args)
           end
    end in
  let sequence (u : cty) :=
    match element_type t with
    | None => refused
    | Some el =>
        if among ["size"; "empty"] && takes [] then plain_value (if called "size" then size_type else truth_type)
        else if among ["begin"; "end"; "rbegin"; "rend"] && takes [] then plain_value (iterator_to el)
        else if called "front" && takes [] then Fine (el, Lvalue)
        else if among ["clear"; "pop_back"] && takes [] then writable nothing
        else if called "reserve" && takes [size_type] then writable nothing
        else if called "push_back" && takes [u] then writable nothing
        else if called "emplace_back" && makes u args then writable (Fine (u, Lvalue))
        else refused
    end in
  let map_members (k v : cty) (el : cty) :=
    if among ["size"; "empty"] && takes [] then plain_value (if called "size" then size_type else truth_type)
    else if among ["begin"; "end"] && takes [] then plain_value (iterator_to el)
    else if called "find" && takes [k] then plain_value (iterator_to el)
    else if called "erase" && takes [k] then writable (plain_value (if named "std::map" t then size_type else truth_type))
    else if called "erase" && named "std::map" t && takes [iterator_to el] then writable (plain_value (iterator_to el))
    else if (called "emplace" && takes [k; v])
            || (called "try_emplace" && match args with a :: rest => accepted sc k a && makes v rest | [] => false end) then
      writable (plain_value (TyName "std::pair" [iterator_to el; truth_type]))
    else refused in
  if named "std::string" t then sequence (plain "char")
  else if named "std::string_view" t then
    if member_of m ["size"; "empty"; "begin"; "end"; "front"] then sequence (plain "char") else refused
  else match arguments_of t with
  | [u] =>
      if named "std::vector" t || named "FrameBuffer" t then sequence u
      else if named "std::span" t then if member_of m ["size"; "empty"; "begin"; "end"; "front"] then sequence u else refused
      else if named "std::optional" t then
        if called "has_value" && takes [] then plain_value truth_type else if called "reset" && takes [] then writable nothing else refused
      else if named "std::unique_ptr" t || named "std::shared_ptr" t then
        if called "get" && takes [] then plain_value (TyPtr u) else if called "reset" && takes [] then writable nothing else refused
      else if named "std::variant" t then if called "index" && takes [] then plain_value size_type else refused
      else if named "std::allocator" t then
        if called "allocate" && takes [size_type] then writable (plain_value (TyPtr u))
        else if called "deallocate" && takes [TyPtr u; size_type] then writable nothing else refused
      else refused
  | a :: b :: _ =>
      if named "std::expected" t then
        if called "has_value" && takes [] then plain_value truth_type else if called "error" && takes [] then inner b else refused
      else if named "std::variant" t then if called "index" && takes [] then plain_value size_type else refused
      else if named "std::array" t then
        if member_of m ["size"; "empty"; "begin"; "end"; "front"] then sequence a else refused
      else if named "std::map" t || named "detail::OrderedTable" t then
        match element_type t with Some el => map_members a b el | None => refused end
      else refused
  | [] => refused
  end.

(* ------------------------------------------------------------------------ *)
(* Expressions.                                                              *)

Variable constants : dictionary (cty * category).     (* enumerators, variables and static members *)

(* The members of a class of the program, which are the functions it declares.
   Outside their headers the containers are classes of the library. *)
Definition own_members (t : cty) : bool :=
  is_own_class (class_name t) && (negb (is_container (class_name t)) || is_container (sc_class sc)).
Definition operator_of (t : cty) (c : category) (f : string) : checked (cty * category) :=
  e <- resolve_call sc f (bound_by t) (Some (t, c)) [] (members_named t f) ;
  let r := substitute (bound_by t) (en_result e) in Fine (referred r, category_of_type r).
(* Contextually converted to bool ([conv.general]/4). *)
Definition testable (a : argument) : checked unit :=
  match a with
  | Typed t c _ =>
      if is_fundamental t || match pointee_type t with Some _ => true | None => false end
         || member_of (class_name t) ["std::optional"; "std::expected"; "std::unique_ptr"; "std::shared_ptr"] then Fine tt
      else if own_members t then r <- operator_of t c "operator bool" ; require (named "bool" (fst r)) "a condition that is no bool"
      else Refused ("a condition of type " ++ class_name t)
  | Braced _ => Refused "a braced condition"
  end.
Definition object_of (r : expr * argument) : checked (expr * cty * category) :=
  match snd r with Typed t c _ => Fine (fst r, t, c) | Braced _ => Refused "a braced list that is no argument" end.
Definition as_object (e : expr) (r : cty * category) : expr * argument := (e, Typed (fst r) (snd r) false).
Definition number_of (t : cty) : checked positive := known ("the class " ++ class_name t) (intern N (class_name t)).
Definition dereferenced (t : cty) (c : category) : checked (cty * category) :=
  if own_members t then operator_of t c "operator*" else known ("* of " ++ class_name t) (pointed_type t c).
Definition through_arrow (t : cty) (c : category) : checked (cty * category) :=
  if own_members t then
    r <- operator_of t c "operator->" ; u <- known "operator-> gives no pointer" (pointee_type (fst r)) ; Fine (u, Lvalue)
  else u <- known ("-> of " ++ class_name t) (pointed_type t c) ; Fine (fst u, Lvalue).

(* a.m(..) and a->m(..): `object` is what m is called on. *)
Definition member_call (a : expr) (through : bool) (object : cty * category) (m : string) (es : list expr) (args : list argument)
    : checked (expr * argument) :=
  let (t, c) := object in
  if own_members t then
    e <- resolve_call sc m (bound_by t) (Some object) args (members_named t m) ;
    _ <- require (negb (fn_static (en_function e))) ("a static member called on an object: " ++ m) ;
    n <- number_of t ;
    let r := substitute (bound_by t) (en_result e) in
    code <- member_code e args ;
    Fine (as_object (ECall (EMethod a through n code) es) (referred r, category_of_type r))
  else
    r <- library_member t c m args ;
    Fine (as_object (ECall (if through then EArrow a m else EMember a m) es) r).

(* The copy constructor that the class of t writes itself, if it does, and a new
   object of type t from r, which is a call of it where r is an lvalue ([dcl.init]). *)
Definition copied (t : cty) (r : expr * argument) : expr :=
  match snd r with
  | Typed u Lvalue _ =>
      match (if own_members t && same_object t u then copy_constructor t else None) with
      | Some i => ECall (EFunction i) [fst r]
      | None => fst r
      end
  | _ => fst r
  end.

(* [temp.deduct.call]/2: the type a by-value parameter takes from an argument. *)
Definition decayed (u : cty) : cty := if named "char[]" u then TyPtr (TyConst (plain "char")) else unqualified u.
(* A new object of type u from arguments. The class template of `Box(x)` is
   deduced from a constructor that takes its parameter by value, and that of
   `std::pair{a, b}` from its guide, which takes both by value. *)
Definition deduced_class (u : cty) (args : list argument) : cty :=
  if String.eqb (class_name u) "std::pair" then
    match arguments_of u, args with
    | [], [Typed a _ _; Typed b _ _] => TyName "std::pair" [decayed a; decayed b]
    | _, _ => u
    end
  else match own_class (class_name u), arguments_of u, args with
  | Some k, [], [Typed t _ _] =>
      match cls_template k with
      | [x] => if negb (named (cls_name k) t) && existsb (fun e => match en_parameters e with [p] => same p (plain x) | _ => false end)
                                                   (constructor_entities (cls_name k))
               then TyName (cls_name k) [unqualified t] else u
      | _ => u
      end
  | _, _, _ => u
  end.
Definition defaults_empty (u : cty) : bool :=
  existsb (fun e => defaulted_constructor (en_function e) && Nat.eqb (List.length (en_parameters e)) 0) (constructor_entities (class_name u)).
(* The constructor that makes it, where the class declares any. *)
Definition constructor_for (u : cty) (braces : bool) (args : list argument) : checked (option positive) :=
  let cs := if is_own_class (class_name u) then constructor_entities (class_name u) else [] in
  match cs with
  | [] => Fine None
  | _ =>
      if defaults_empty u && Nat.eqb (List.length args) 0 then Fine None
      else
        _ <- require (negb (braces && existsb (fun e => existsb (fun p => named "std::initializer_list" (referred p)) (en_parameters e)) cs))
               "a constructor from a std::initializer_list" ;
        e <- resolve_call sc (class_name u ++ "::constructor") (bound_by u) None args cs ;
        Fine (Some (en_number e))
  end.
Definition new_object (written : cty) (u : cty) (braces : bool) (es : list expr) (args : list argument) : checked (expr * argument) :=
  let u := deduced_class (unqualified u) args in
  _ <- require (match own_class (class_name u) with
                | Some k => Nat.eqb (List.length (cls_template k)) (List.length (arguments_of u)) | None => true end)
         ("the template arguments of " ++ class_name u) ;
  o <- constructor_for u braces args ;
  Fine (match o with
        | Some i => ECall (EFunction i) es
        | None => if braces then EBraced written es
                  else ECall (EId (match written with TyName n _ => n | _ => "" end) (match written with TyName _ ts => ts | _ => [] end)) es
        end, Typed u Prvalue false).

(* [expr.cond]. *)
Definition conditional_object (a b : argument) : checked (cty * category) :=
  match a, b with
  | Typed t c _, Typed u d _ =>
      let refused := Refused ("the arms of a conditional: " ++ class_name t ++ ", " ++ class_name u) in
      if same_object t u && negb (named "char[]" t) then
        if category_eqb c d && negb (category_eqb c Prvalue)
        then Fine (if is_const t || is_const u then constant t else t, c) else plain_value (unqualified t)
      else if is_fundamental t && is_fundamental u then known "arithmetic types" (option_map (fun r => (r, Prvalue)) (arithmetic_result t u))
      else if named "std::nullopt_t" u && named "std::optional" t then plain_value (unqualified t)
      else if named "std::nullopt_t" t && named "std::optional" u then plain_value (unqualified u)
      else if named "std::string" t && named "char[]" u || named "char[]" t && named "std::string" u then plain_value text_type
      else if named "char[]" t && named "char[]" u then plain_value (TyPtr (TyConst (plain "char")))
      else match pointee_type t, pointee_type u with
      | Some v, Some w => if same_object v w then plain_value (TyPtr (if is_const v || is_const w then constant v else v)) else refused
      | Some _, None => if named "std::nullptr_t" u then plain_value (unqualified t) else refused
      | None, Some _ => if named "std::nullptr_t" t then plain_value (unqualified u) else refused
      | None, None => refused
      end
  | _, _ => Refused "a braced arm of a conditional"
  end.
Definition binary_result (o : binop) (a b : argument) : checked (cty * category) :=
  match a, b with
  | Typed t _ _, Typed u _ _ =>
      let refused := Refused ("the operands of an operator: " ++ class_name t ++ ", " ++ class_name u) in
      match o with
      | BLogAnd | BLogOr => _ <- testable a ; _ <- testable b ; plain_value truth_type
      | BEq | BNe | BLt | BLe | BGt | BGe => plain_value truth_type
      | BSpaceship => plain_value (plain "std::strong_ordering")
      | BShl | BShr => if is_fundamental u then known "a shift" (option_map (fun r => (r, Prvalue)) (promoted t)) else refused
      | _ =>
          if is_fundamental t && is_fundamental u then known "arithmetic types" (option_map (fun r => (r, Prvalue)) (arithmetic_result t u))
          else
            let text (x : cty) := named "std::string" x || named "char[]" x || named "char" x in
            match o, pointee_type t with
            | (BAdd | BSub), Some _ => if is_fundamental u then plain_value (unqualified t) else refused     (* [expr.add] *)
            | BAdd, None => if (named "std::string" t && text u) || (text t && named "std::string" u) then plain_value text_type else refused
            | _, _ => refused
            end
      end
  | _, _ => Refused "a braced operand"
  end.
Definition assignable (a b : argument) : checked (cty * category) :=
  match a with
  | Typed t Lvalue _ => _ <- require (negb (is_const t)) "an assignment to a const object" ; Fine (t, Lvalue)
  | _ => Refused "an assignment to no lvalue"
  end.
Definition unary_result (o : unop) (a : argument) : checked (cty * category) :=
  match a with
  | Braced _ => Refused "a braced operand"
  | Typed t c _ =>
      match o with
      | UDeref => dereferenced t c
      | UAddr => match c with Lvalue => plain_value (TyPtr t) | _ => Refused "the address of no lvalue" end
      | UPreInc | UPreDec =>
          if is_fundamental t || named "iterator" t || match pointee_type t with Some _ => true | None => false end
          then assignable a a else Refused ("++ of " ++ class_name t)
      | UNot => _ <- testable a ; plain_value truth_type
      | UNeg | UCompl => known ("an arithmetic operator on " ++ class_name t) (option_map (fun r => (r, Prvalue)) (promoted t))
      end
  end.

(* Placeholder types ([dcl.type.auto.deduct]), of an initializer that is an
   object of type u. *)
Fixpoint has_placeholder (t : cty) : bool :=
  match t with TyAuto => true | TyConst t | TyRef t | TyRRef t | TyPtr t => has_placeholder t | _ => false end.
Definition deduced (t u : cty) (c : category) : option cty :=
  match t with
  | TyAuto => Some (decayed u)
  | TyConst TyAuto => Some (constant (decayed u))
  | TyRef TyAuto => match c with Lvalue => Some (TyRef u) | _ => None end
  | TyRef (TyConst TyAuto) => Some (TyRef (constant u))
  | TyRRef TyAuto => Some (match c with Lvalue => TyRef u | _ => TyRRef u end)
  | TyPtr TyAuto => match decayed u with TyPtr v => Some (TyPtr v) | _ => None end
  | TyPtr (TyConst TyAuto) => match decayed u with TyPtr v => Some (TyPtr (constant v)) | _ => None end
  | TyConst (TyPtr (TyConst TyAuto)) => match decayed u with TyPtr v => Some (TyConst (TyPtr (constant v))) | _ => None end
  | _ => None
  end.
Definition declared_object (env : static_names) (t : cty) (a : argument) : checked cty :=
  if has_placeholder t then
    match a with
    | Typed u c _ => r <- known "a placeholder type" (deduced t u c) ; Fine (referred r)
    | Braced _ => Refused "a placeholder for a braced list"
    end
  else r <- known ("the type " ++ match unqualified (referred t) with TyName n _ => n | _ => "" end) (typed_name sc env t) ; Fine (referred r).
(* [dcl.struct.bind]. *)
Definition parts_of (t : cty) : option (list cty) :=
  if named "std::pair" t then Some (map (part_of t) (arguments_of t))
  else option_map (map (fun f => match snd f with TyRef u | TyRRef u => u | u => part_of t u end)) (fields_typed t).
Fixpoint bind_parts (xs : list string) (ts : list cty) (env : static_names) : checked static_names :=
  match xs, ts with
  | [], [] => Fine env
  | x :: xs, t :: ts => bind_parts xs ts ((x, NObject t) :: env)%list
  | _, _ => Refused "a structured binding"
  end.
Definition structured (t : cty) (xs : list string) (u : cty) (c : category) (env : static_names) : checked static_names :=
  r <- known "a structured binding" (deduced t u c) ;
  ts <- known ("the parts of " ++ class_name u) (parts_of (referred r)) ; bind_parts xs ts env.

Definition parameter (env : static_names) (p : param) : checked cty :=
  known ("the type of the parameter " ++ par_name p) (typed_name sc env (par_type p)).
Fixpoint bind_objects (ps : list param) (ts : list cty) (env : static_names) : static_names :=
  match ps, ts with p :: ps, t :: ts => bind_objects ps ts ((par_name p, NObject (referred t)) :: env)%list | _, _ => env end.
(* An `if constexpr` condition on types. *)
Fixpoint constant_condition (env : static_names) (e : expr) : checked bool :=
  match e with
  | EBool b => Fine b
  | EId x [a; b] =>
      _ <- require (String.eqb x "std::is_same_v") ("the constant " ++ x) ;
      a <- known "a type" (typed_name sc env a) ; b <- known "a type" (typed_name sc env b) ; Fine (same a b)
  | EUn UNot a => a <- constant_condition env a ; Fine (negb a)
  | EBin BLogAnd a b => a <- constant_condition env a ; b <- constant_condition env b ; Fine (a && b)%bool
  | EBin BLogOr a b => a <- constant_condition env a ; b <- constant_condition env b ; Fine (a || b)%bool
  | _ => Refused "a constant condition"
  end.

Definition name_type (env : static_names) (x : string) : checked (cty * category) :=
  match assoc x env with
  | Some (NObject t) => Fine (t, Lvalue)
  | Some _ => Refused ("the name " ++ x ++ " as an object")
  | None =>
      match match assoc "this" env with
            | Some (NObject t) => match own_class (class_name t) with
                | Some k => if existsb (fun f => String.eqb (fld_name f) x) (cls_fields k) then Some t else None | None => None end
            | _ => None end with
      | Some t => known ("the member " ++ x) (member_type t Lvalue x)
      | None => known ("the name " ++ x) (scoped_lookup (look constants) sc x)
      end
  end.

Definition literal_type (z : Z) (s : lit_suffix) : option cty :=
  match literal_value z s with
  | Some (VInt (KI w) _) => Some (plain (if Z.eqb w 32 then "int" else "long"))
  | Some (VInt (KU w) _) => Some (plain (if Z.eqb w 32 then "unsigned" else "unsigned long"))
  | _ => None
  end.

(* The result of a block: the types its `return`s give, for a lambda that
   does not state its result. *)
Definition deduced_result (ts : list cty) : checked cty :=
  match ts with
  | [] => Fine (plain "void")
  | t :: ts => _ <- require (forallb (same t) ts) "the results of a lambda" ; Fine t
  end.

(* a = b ([expr.ass], [over.match.oper]). Where the class of a declares
   assignment operators, overload resolution chooses one. One that the class
   writes itself is called on a. The right operand of an assignment is
   evaluated before the left one, and the arguments of a member call after
   its object: so a has to be an object that is the same whenever it is
   evaluated, a local name or *this. One that the class defaults assigns
   member by member, as the assignment of an object of a class that declares
   none does. *)
Definition fixed_object (env : static_names) (a : expr) : bool :=
  match a with
  | EUn UDeref EThis => true
  | EId x [] => match assoc x env with Some (NObject _) => true | _ => false end
  | _ => false
  end.
Definition assigned (env : static_names) (r q : expr * argument) : checked (expr * argument) :=
  u <- assignable (snd r) (snd q) ;
  let built_in := Fine (as_object (EAssign (fst r) (fst q)) u) in
  match (if own_members (fst u) then members_named (fst u) "operator=" else []) with
  | [] => built_in
  | cs =>
      match snd (best_call sc (bound_by (fst u)) (Some u) [snd q] cs) with
      | Some e =>
          if en_defined e then
            _ <- require (fixed_object env (fst r)) "an assignment operator on an object that is no local name" ;
            member_call (fst r) false u "operator=" [fst q] [snd q]
          else built_in
      | None => Refused ("no assignment operator of " ++ class_name (fst u) ++ " for the operand")
      end
  end.

Fixpoint elaborate_expr (env : static_names) (e : expr) {struct e} : checked (expr * argument) :=
  let all := fix all (es : list expr) : checked (list expr * list argument) := match es with
    | [] => Fine ([], [])
    | e :: es => r <- elaborate_expr env e ; rs <- all es ; Fine (fst r :: fst rs, snd r :: snd rs)%list
    end in
  match e with
  | EInt z s => t <- known "an integer literal" (literal_type z s) ; Fine (e, Typed t Prvalue (Z.eqb z 0))
  | EBool _ => Fine (as_object e (truth_type, Prvalue))
  | EStr _ => Fine (as_object e (TyConst literal_text, Lvalue))
  | EChr _ => Fine (as_object e (plain "char", Prvalue))
  | ENull => Fine (as_object e (null_type, Prvalue))
  | EThis => match assoc "this" env with
             | Some (NObject t) => Fine (as_object e (TyPtr t, Prvalue)) | _ => Refused "this outside a member function" end
  | EId x [] => r <- name_type env x ; Fine (as_object e r)
  | EId x [_] =>
      (* The traits of a static_assert, which the parser passes over. *)
      if member_of x ["std::is_nothrow_move_constructible_v"; "std::is_nothrow_destructible_v"]
      then Fine (as_object e (truth_type, Prvalue))
      else if String.eqb x "sizeof" then Fine (as_object e (size_type, Prvalue)) else Refused ("the name " ++ x)
  | EId x _ => Refused ("the name " ++ x)
  | EMember a f =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ;
      u <- known ("the member " ++ f ++ " of " ++ class_name t) (member_type t c f) ; Fine (as_object (EMember a' f) u)
  | EArrow a f =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ; o <- through_arrow t c ;
      u <- known ("the member " ++ f ++ " of " ++ class_name (fst o)) (member_type (fst o) Lvalue f) ; Fine (as_object (EArrow a' f) u)
  | EIndex a i =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ; i' <- elaborate_expr env i ;
      match arguments_of t with
      | k :: v :: _ =>
          if named "std::map" t || named "detail::OrderedTable" t then
            _ <- require (accepted sc (TyRef (constant k)) (snd i') && negb (is_const t)) "the key of a map" ;
            Fine (as_object (EIndex a' (fst i')) (v, Lvalue))
          else
            u <- known ("[] of " ++ class_name t) (element_type t) ;
            _ <- require (accepted sc size_type (snd i')) "an index" ; Fine (as_object (EIndex a' (fst i')) (u, Lvalue))
      | _ =>
          u <- known ("[] of " ++ class_name t) (match pointee_type t with Some v => Some v | None => element_type t end) ;
          _ <- require (accepted sc size_type (snd i')) "an index" ; Fine (as_object (EIndex a' (fst i')) (u, Lvalue))
      end
  | EList es => rs <- all es ; Fine (EList (fst rs), Braced (snd rs))
  | EBraced t es =>
      u <- known ("the type " ++ class_name t) (typed_name sc env t) ; rs <- all es ; new_object t u true (fst rs) (snd rs)
  | EUn UDeref a =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ;
      if is_container (class_name t) && own_members t then member_call a' false (t, c) "operator*" [] []
      else u <- dereferenced t c ; Fine (as_object (EUn UDeref a') u)
  | EUn o a => r <- elaborate_expr env a ; u <- unary_result o (snd r) ; Fine (as_object (EUn o (fst r)) u)
  | EBin o a b =>
      r <- elaborate_expr env a ; q <- elaborate_expr env b ; u <- binary_result o (snd r) (snd q) ;
      Fine (as_object (EBin o (fst r) (fst q)) u)
  | EAssign a b => r <- elaborate_expr env a ; q <- elaborate_expr env b ; assigned env r q
  | EOpAssign o a b =>
      r <- elaborate_expr env a ; q <- elaborate_expr env b ; _ <- binary_result o (snd r) (snd q) ; u <- assignable (snd r) (snd q) ;
      Fine (as_object (EOpAssign o (fst r) (fst q)) u)
  | ECond c a b =>
      k <- elaborate_expr env c ; _ <- testable (snd k) ;
      r <- elaborate_expr env a ; q <- elaborate_expr env b ; u <- conditional_object (snd r) (snd q) ;
      Fine (as_object (ECond (fst k) (fst r) (fst q)) u)
  | ECast t a =>
      u <- known "the type of a cast" (typed_name sc env t) ; r <- elaborate_expr env a ; _ <- object_of r ;
      Fine (as_object (ECast t (fst r)) (referred u, category_of_type u))
  | ECall (EId f ts) es =>
      match assoc f env with
      | Some (NLambda self ps result) =>
          let given := match self, es with
            | true, EId y _ as me :: es =>
                match assoc y env with Some (NLambda _ _ _) => rs <- all es ; Fine (me :: fst rs, snd rs)%list
                                  | _ => Refused "the lambda that a lambda is given" end
            | true, _ => Refused "the lambda that a lambda is given"
            | false, _ => all es
            end in
          rs <- given ;
          _ <- require (Nat.eqb (List.length ps) (List.length (snd rs)) && forallb (fun x => accepted sc (fst x) (snd x)) (combine ps (snd rs)))
                 ("the arguments of the lambda " ++ f) ;
          Fine (as_object (ECall (EId f ts) (fst rs)) (referred result, category_of_type result))
      | Some _ => Refused ("a call of the object " ++ f)
      | None =>
          if String.eqb f "std::visit" then
            match es with
            | [ELambda cs [p] (Some r) body; a] =>
                result <- known "the result of a lambda" (typed_name sc env r) ;
                q <- elaborate_expr env a ; '(a', t, c) <- object_of q ;
                _ <- require (named "std::variant" t) "std::visit of no variant" ;
                fs <- each (fun u =>
                        v <- known "the parameter of a visitor" (deduced (par_type p) (part_of t u) c) ;
                        s <- elaborate_stmt ((par_name p, NObject (referred v)) :: env)%list body ;
                        Fine (ELambda cs [p] (Some r) (fst (fst s)))) (arguments_of t) ;
                Fine (as_object (ECall (EId f ts) (a' :: fs)%list) (referred result, category_of_type result))
            | _ => Refused "std::visit"
            end
          else if String.eqb f "assert" then
            match es with
            | [a] => r <- elaborate_expr env a ; _ <- testable (snd r) ; u <- nothing ; Fine (as_object (ECall (EId f ts) [fst r]) u)
            | _ => Refused "assert" end
          else if String.eqb f "std::ranges::merge" then
            match es with
            | [a; b; o; ELambda cs ps r body] =>
                a <- elaborate_expr env a ; b <- elaborate_expr env b ; o <- elaborate_expr env o ;
                us <- each (parameter env) ps ; s <- elaborate_stmt (bind_objects ps us env) body ;
                t <- deduced_result (snd s) ; _ <- require (named "bool" t) "the order of a merge" ;
                Fine (as_object (ECall (EId f ts) [fst a; fst b; fst o; ELambda cs ps r (fst (fst s))]) (plain "std::ranges::merge_result", Prvalue))
            | _ => Refused "std::ranges::merge"
            end
          else
            rs <- all es ;
            if is_library f && negb (String.eqb f "std::string") then
              us <- each (fun t => known "a template argument" (typed_name sc env t)) ts ;
              if String.eqb f "std::make_unique" && existsb own_members us then
                (* new T(args..): the constructor is in the call *)
                match us with
                | [u] =>
                    o <- constructor_for u false (snd rs) ;
                    match o with
                    | Some i =>
                        Fine (as_object (ECall (EId f ts) [ECall (EFunction i) (fst rs)]) (TyName "std::unique_ptr" [u], Prvalue))
                    | None =>
                        (* With no declared constructor, make_unique<T>(T{...})
                           forwards the already initialized object. *)
                        match constructor_entities (class_name u), snd rs with
                        | [], [Typed t _ _] =>
                            _ <- require (same_object t u) "the type of a forwarded object" ;
                            r <- library_call f us (snd rs) ; Fine (as_object (ECall (EId f ts) (fst rs)) r)
                        | _, _ => Refused "the constructor of a node"
                        end
                    end
                | _ => Refused "std::make_unique" end
              else
                let usual := fun _ => u <- library_call f us (snd rs) ; Fine (as_object (ECall (EId f ts) (fst rs)) u) in
                match ts, us, rs with
                | [TyName x []], [u], ([a], [Typed t Lvalue _]) =>
                  if String.eqb f "std::forward" && member_of x (sc_templates sc)
                    && match assoc x env with Some (NType _) => true | _ => false end then
                    _ <- require (same (referred u) t) "a forwarding reference" ;
                    match u with
                    | TyRef _ => Fine (as_object a (t,Lvalue))
                    | _ => Fine (as_object (ECall (EId "std::move" []) [a]) (t,Xvalue))
                    end
                  else usual tt
                | _, _, _ => usual tt
                end
            else match typed_name sc env (TyName f ts) with
            | Some u => new_object (TyName f ts) u false (fst rs) (snd rs)
            | None =>
                let found := candidates f (snd rs) in
                if existsb (fun d => negb (String.eqb (fn_class (en_function d)) "") && negb (fn_static (en_function d))) found then
                  (* a member function of this object: this->f(..) *)
                  match assoc "this" env with
                  | Some (NObject t) =>
                      _ <- require (forallb (fun d => String.eqb (fn_class (en_function d)) (class_name t)) found) ("a member of another class: " ++ f) ;
                      d <- resolve_call sc f (bound_by t) (Some (t, Lvalue)) (snd rs) found ;
                      let r := substitute (bound_by t) (en_result d) in
                      n <- number_of t ;
                      code <- member_code d (snd rs) ;
                      Fine (as_object (ECall (if fn_static (en_function d) then EFunction code
                                              else EMethod EThis true n code) (fst rs)) (referred r, category_of_type r))
                  | _ => Refused ("a member function without an object: " ++ f)
                  end
                else
                  d <- resolve_call sc f [] None (snd rs) found ;
                  _ <- require (match class_template (en_function d) with [] => true | _ => false end
                                || (is_container (fn_class (en_function d)) && is_container (sc_class sc))) ("a static member of a template: " ++ f) ;
                  Fine (as_object (ECall (EFunction (en_number d)) (fst rs)) (referred (en_result d), category_of_type (en_result d)))
            end
      end
  | ECall (EMember a m) es =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ; rs <- all es ; member_call a' false (t, c) m (fst rs) (snd rs)
  | ECall (EArrow a m) es =>
      r <- elaborate_expr env a ; '(a', t, c) <- object_of r ; o <- through_arrow t c ; rs <- all es ;
      member_call a' true o m (fst rs) (snd rs)
  | ECall (EBraced (TyName n []) []) [a; b] =>
      (* Less{}(a, b), the order of the keys: its parameters are const references *)
      _ <- require (member_of n (sc_templates sc) && is_container (sc_class sc)) "a call of an expression" ;
      r <- elaborate_expr env a ; '(a', t, _) <- object_of r ; q <- elaborate_expr env b ; '(b', u, _) <- object_of q ;
      _ <- require (is_parameter sc t && is_parameter sc u) "the arguments of an order" ;
      Fine (as_object (ECall (EBraced (TyName n []) []) [a'; b']) (truth_type, Prvalue))
  | ECall _ _ => Refused "a call of an expression"
  | EExpand (ECall (EId f [u]) [EId x _]) =>
      (* std::forward<Args>(args)... of a pack of forwarding references *)
      v <- known "a pack" (typed_name sc env u) ;
      match assoc x env with
      | Some (NObject (TyPack w)) =>
          _ <- require (String.eqb f "std::forward" && same (TyRRef v) w && is_parameter sc v) "a pack" ; Fine (as_object e (TyPack v, Xvalue))
      | _ => Refused "a pack" end
  | EExpand _ => Refused "a pack"
  | ELambda _ _ _ _ => Refused "a lambda as a value"
  | EFunction _ | EMethod _ _ _ _ => Refused "a call that is resolved already"
  end

(* A statement, the names after it, and the types of its `return`s. *)
with elaborate_stmt (env : static_names) (s : stmt) {struct s} : checked (stmt * static_names * list cty) :=
  let inner (s : stmt) := elaborate_stmt env s in
  let all := fix all (es : list expr) : checked (list expr) := match es with
    | [] => Fine []
    | e :: es => r <- elaborate_expr env e ; rs <- all es ; Fine (fst r :: rs)%list
    end in
  match s with
  | SSkip | SStaticAssert | SBreak | SContinue => Fine (s, env, [])
  | SSeq a b =>
      '(a', env', ts) <- elaborate_stmt env a ; '(b', env'', us) <- elaborate_stmt env' b ; Fine (SSeq a' b', env'', (ts ++ us)%list)
  | SBlock a => '(a', _, ts) <- inner a ; Fine (SBlock a', env, ts)
  | SExpr e => r <- elaborate_expr env e ; Fine (SExpr (fst r), env, [])
  | SDecl t x (IEq (ELambda cs ps r body)) =>
      stated <- match r with Some r => u <- known "the result of a lambda" (typed_name sc env r) ; Fine (Some u) | None => Fine None end ;
      let self := match ps with Param (TyRRef TyAuto) y :: _ => String.eqb y "self" | _ => false end in
      let qs := if self then tl ps else ps in
      us <- each (parameter env) qs ;
      env' <- (if self then match stated with Some u => Fine (("self", NLambda true us u) :: env)%list
                                     | None => Refused "the result of a lambda that calls itself" end else Fine env) ;
      '(body', _, ts) <- elaborate_stmt (bind_objects qs us env') body ;
      result <- match stated with Some u => Fine u | None => deduced_result ts end ;
      Fine (SDecl t x (IEq (ELambda cs ps r body')), ((x, NLambda self us result) :: env)%list, [])
  | SDecl t x i =>
      if is_reference t || has_placeholder t then
        match i with
        | IEq e => r <- elaborate_expr env e ; u <- declared_object env t (snd r) ;
                   _ <- require (negb (is_reference t) || has_placeholder t
                                 || match typed_name sc env t with Some v => accepted sc v (snd r) | None => false end) ("the reference " ++ x) ;
                   Fine (SDecl t x (IEq (if is_reference t then fst r else copied u r)), ((x, NObject u) :: env)%list, [])
        | _ => Refused ("the initializer of " ++ x)
        end
      else u <- declared_object env t (Braced []) ; i' <- elaborate_init env u i ; Fine (SDecl t x i', ((x, NObject u) :: env)%list, [])
  | SBind t xs e =>
      r <- elaborate_expr env e ; '(e', u, c) <- object_of r ; env' <- structured t xs u c env ; Fine (SBind t xs e', env', [])
  | SUsing x t => u <- known ("the type " ++ x) (typed_name sc env t) ; Fine (s, ((x, NType u) :: env)%list, [])
  | SReturn None => Fine (s, env, [plain "void"])
  | SReturn (Some e) =>
      r <- elaborate_expr env e ;
      Fine (SReturn (Some (fst r)), env, [match snd r with Typed t _ _ => decayed t | Braced _ => unknown_type end])
  | SReturnList es => es' <- all es ; Fine (SReturnList es', env, [unknown_type])
  | SIf true first c a b =>
      match first, c with
      | SSkip, CExpr e =>
          x <- constant_condition env e ;
          if x then '(a', _, ts) <- inner a ; Fine (SBlock a', env, ts) else '(b', _, ts) <- inner b ; Fine (SBlock b', env, ts)
      | _, _ => Refused "an if constexpr"
      end
  | SIf false first c a b =>
      '(first', env', _) <- elaborate_stmt env first ; '(c', env'') <- elaborate_condition env' c ;
      '(a', _, ts) <- elaborate_stmt env'' a ; '(b', _, us) <- elaborate_stmt env'' b ;
      Fine (SIf false first' c' a' b', env, (ts ++ us)%list)
  | SWhile c a => '(c', env') <- elaborate_condition env c ; '(a', _, ts) <- elaborate_stmt env' a ; Fine (SWhile c' a', env, ts)
  | SFor first c e a =>
      '(first', env', _) <- elaborate_stmt env first ; c' <- elaborate_expr env' c ; _ <- testable (snd c') ;
      e' <- elaborate_expr env' e ; '(a', _, ts) <- elaborate_stmt env' a ; Fine (SFor first' (fst c') (fst e') a', env, ts)
  | SForRange t xs e a =>
      r <- elaborate_expr env e ;
      u <- match snd r with
           | Typed u _ _ => known ("the elements of " ++ class_name u)
               (element_type (if named "std::ranges::reverse_view" u then match arguments_of u with v :: _ => v | [] => u end else u))
           | Braced (Typed u _ _ :: es) =>
               _ <- require (forallb (fun x => match x with Typed v _ _ => same_object u v | Braced _ => false end) es) "the elements of a list" ;
               Fine (constant u)
           | Braced _ => Refused "the elements of a list"
           end ;
      env' <- match xs with
              | [x] => v <- declared_object env t (Typed u Lvalue false) ;
                       _ <- require (has_placeholder t || match typed_name sc env t with Some v => accepted sc v (Typed u Lvalue false) | None => false end)
                              ("the element " ++ x) ;
                       Fine ((x, NObject v) :: env)%list
              | _ => structured t xs u Lvalue env
              end ;
      '(a', _, ts) <- elaborate_stmt env' a ; Fine (SForRange t xs (fst r) a', env, ts)
  | SSwitch e groups =>
      r <- elaborate_expr env e ; _ <- object_of r ;
      gs <- (fix go gs := match gs with
               | [] => Fine ([], [])
               | (ls, a) :: gs => '(a', _, ts) <- elaborate_stmt env a ; rs <- go gs ; Fine ((ls, a') :: fst rs, ts ++ snd rs)%list
               end) groups ;
      Fine (SSwitch (fst r) (fst gs), env, snd gs)
  | SThrow None => Fine (s, env, [])
  | SThrow (Some (EBraced t [])) =>
      u <- known "an exception" (typed_name sc env t) ;
      _ <- require (match constructor_entities (class_name u) with [] => true | _ => false end) "the constructor of an exception" ; Fine (s, env, [])
  | SThrow (Some _) => Refused "a throw"
  | STry a handlers =>
      '(a', _, ts) <- inner a ;
      hs <- (fix go hs := match hs with
               | [] => Fine ([], [])
               | (t, h) :: hs => '(h', _, us) <- elaborate_stmt env h ; rs <- go hs ; Fine ((t, h') :: fst rs, us ++ snd rs)%list
               end) handlers ;
      Fine (STry a' (fst hs), env, (ts ++ snd hs)%list)
  end

(* The initializer of an object of type t. A constructor of the program makes
   the object: T x(args) is T x = T(args), where the prvalue is x itself. *)
with elaborate_init (env : static_names) (t : cty) (i : init) {struct i} : checked init :=
  let all := fix all (es : list expr) : checked (list expr * list argument) := match es with
    | [] => Fine ([], [])
    | e :: es => r <- elaborate_expr env e ; rs <- all es ; Fine (fst r :: fst rs, snd r :: snd rs)%list
    end in
  let made (braces : bool) (es : list expr) (args : list argument) (otherwise : init) : checked init :=
    o <- constructor_for (unqualified t) braces args ; Fine (match o with Some n => IEq (ECall (EFunction n) es) | None => otherwise end) in
  match i with
  | INone => made false [] [] INone
  | IEq e =>
      r <- elaborate_expr env e ;
      _ <- require (match snd r with
                    | Typed u _ _ => same_object t u
                    | Braced _ => false end || negb (is_own_class (class_name t)) || match constructor_entities (class_name t) with [] => true | _ => false end)
             ("a conversion to " ++ class_name t) ;
      Fine (IEq (copied t r))
  | IParen es => rs <- all es ; made false (fst rs) (snd rs) (IParen (fst rs))
  | IBrace es => rs <- all es ; made true (fst rs) (snd rs) (IBrace (fst rs))
  end

with elaborate_condition (env : static_names) (c : condition) {struct c} : checked (condition * static_names) :=
  match c with
  | CExpr e => r <- elaborate_expr env e ; _ <- testable (snd r) ; Fine (CExpr (fst r), env)
  | CDecl t x e =>
      r <- elaborate_expr env e ; u <- declared_object env t (snd r) ; _ <- testable (Typed u Lvalue false) ;
      Fine (CDecl t x (fst r), ((x, NObject u) :: env)%list)
  end.

End Place.

(* ------------------------------------------------------------------------ *)
(* Programs.                                                                 *)

(* The constants that names outside functions stand for. *)
Definition constant_table : dictionary (cty * category) :=
  let one (name file class : string) (t : cty) := match typed_name (file_scope file name class []) [] t with
    | Some u => [(name, (constant u, Lvalue))] | None => [] end in
  dictionary_of (
    map (fun n => (("std::strong_ordering::" ++ n)%string, (TyConst (plain "std::strong_ordering"), Lvalue))) ["less"; "equal"; "greater"] ++
    [("std::nullopt", (TyConst (plain "std::nullopt_t"), Lvalue));
     ("std::piecewise_construct", (TyConst (plain "std::piecewise_construct_t"), Lvalue))] ++
    List.concat (map (fun e => map (fun i => ((enum_name e ++ "::" ++ i)%string, (plain (enum_name e), Prvalue))) (enum_items e)) (prg_enums P)) ++
    List.concat (map (fun v => one (var_name v) (var_file v) "" (var_type v)) (prg_variables P)) ++
    List.concat (map (fun c => List.concat (map (fun f => one (cls_name c ++ "::" ++ fld_name f)%string "" (cls_name c) (fld_type f)) (cls_statics c)))
      (prg_classes P)))%list.
Variable constants : dictionary (cty * category).

Definition within {A} (name : string) (m : checked A) : checked A :=
  match m with Fine a => Fine a | Refused w => Refused (name ++ ": " ++ w) end.

Definition specialize_key (moving : bool) (f : func) (key : cty) :=
  let ty := if moving then TyRRef key else TyRef (constant key) in
  match fn_params f with
  | first :: second :: rest =>
    Func (fn_name f) (fn_file f) (fn_internal f) (fn_class f) (fn_static f) (fn_const f) (fn_noexcept f)
      [] (first :: Param ty (par_name second) :: rest) (fn_defaults f) (fn_return f) (fn_inits f) (fn_body f)
  | _ => f
  end.

Definition elaborate_function (moving : bool) (d : positive * func) : checked func :=
  let original := snd d in
  let sc := scope_of original in
  let (f,types) := match forwarded_key original with
    | None => (original, [])
    | Some (x,k) => (specialize_key moving original k, [(x,NType (if moving then k else TyRef (constant k)))])
    end in
  within (fn_file f ++ ": " ++ fn_name f) (
    let init env t i := elaborate_init sc (fst d) constants env t i in
    ts <- each (parameter sc []) (fn_params f) ;
    let this := TyName (fn_class f) (map plain (class_template f)) in
    let env := bind_objects (fn_params f) ts
      (if String.eqb (fn_class f) "" || fn_static f then types else ("this", NObject (if fn_const f then constant this else this)) :: types) in
    ds <- each (fun x => match snd x with
                         | None => Fine None
                         | Some e => r <- elaborate_expr sc (fst d) constants [] e ;
                                     _ <- require (accepted sc (fst x) (snd r)) "a default argument" ; Fine (Some (fst r))
                         end) (combine ts (fn_defaults f)) ;
    qs <- each (fun x =>
            t <- known ("the member " ++ fst x) (member_type this Lvalue (fst x)) ;
            if existsb (fun g => String.eqb (fld_name g) (fst x) && is_reference (fld_type g)) (fields_of_class N (fn_class f)) then
              match snd x with
              | IParen [e] =>
                  r <- elaborate_expr sc (fst d) constants env e ;
                  _ <- require (accepted sc (TyRef (fst t)) (snd r)) ("the reference " ++ fst x) ; Fine (fst x, IParen [fst r])
              | _ => Refused ("the reference " ++ fst x)
              end
            else i <- init env (fst t) (snd x) ; Fine (fst x, i)) (fn_inits f) ;
    _ <- (if String.eqb (last_component (fn_name f) "") "constructor" && defined f then
            (* the members it does not name *)
            each (fun g => if existsb (fun x => String.eqb (fld_name g) (fst x)) (fn_inits f) then Fine INone
                           else match fld_init g with
                                | INone => _ <- require (negb (is_reference (fld_type g))) ("no object for the reference " ++ fld_name g) ;
                                           t <- known ("the member " ++ fld_name g) (member_type this Lvalue (fld_name g)) ; init [] (fst t) INone
                                | i => Fine i end) (fields_of_class N (fn_class f))
          else Fine []) ;
    body <- match fn_body f with
            | None => Fine None
            | Some b => s <- elaborate_stmt sc (fst d) constants env b ; Fine (Some (fst (fst s)))
            end ;
    Fine (Func (fn_name f) (fn_file f) (fn_internal f) (fn_class f) (fn_static f) (fn_const f) (fn_noexcept f)
      (fn_template f) (fn_params f) ds (fn_return f) qs body)).
(* The initializers of members and variables, which call nothing of their own file.
   A member that nothing initializes, and whose class declares constructors, is
   made by the default one ([class.base.init]/9): that call is its initializer. *)
Definition elaborate_field (sc : scope) (f : field) : checked field :=
  within (sc_class sc ++ "::" ++ fld_name f) (
    t <- known "its type" (typed_name sc [] (fld_type f)) ;
    i <- match fld_init f with
         | INone => if is_reference t then Fine INone
                    else match elaborate_init sc 1 constants [] t INone with
                         | Fine i => Fine i
                         | Refused _ => Fine INone      (* no default constructor: every constructor has to make it *)
                         end
         | i => elaborate_init sc 1 constants [] (referred t) i end ;
    Fine (Field (fld_type f) (fld_name f) i)).
Definition is_made (a b : field) : bool := match fld_init a, fld_init b with INone, INone => false | INone, _ => true | _, _ => false end.
Definition elaborate_class (c : class) : checked class :=
    let sc := class_scope c in
    fs <- each (elaborate_field sc) (cls_fields c) ; ss <- each (elaborate_field sc) (cls_statics c) ;
    (* An aggregate, or a class with defaulted constructors, makes its members from the layout, which calls nothing. *)
    _ <- require (negb (existsb (fun x => is_made (fst x) (snd x)) (combine (cls_fields c) fs))
                  || (negb (match constructor_entities (cls_name c) with [] => true | _ => false end)
                      && forallb (fun e => negb (defaulted_constructor (en_function e))) (constructor_entities (cls_name c))))
           (cls_name c ++ ": a member that a constructor makes") ;
    Fine (Class (cls_name c) (cls_template c) fs ss (cls_defaulted_eq c)).
Definition elaborate_variable (v : global) : checked global :=
  within (var_file v ++ ": " ++ var_name v) (
    let sc := file_scope (var_file v) (var_name v) "" [] in
    t <- known "its type" (typed_name sc [] (var_type v)) ;
    i <- elaborate_init sc 1 constants [] (referred t) (var_init v) ;
    Fine (Global (var_name v) (var_file v) (var_internal v) (var_type v) i)).

End Elaboration.

(* A source position controls declaration visibility. A dispatch number
   indexes the elaborated bodies. Assign the operand helper the next free
   code without changing the source position of any call or declaration.
   Keep overloads in source order. Finish assigning kernel codes before
   numbering any caller translation units appended to the program. *)
Definition appended_name (f : func) := String.eqb (fn_name f) "operands_of".
Definition kernel_codes (fs : list (positive * func)) :=
  (filter (fun d => negb (appended_name (snd d))) fs ++
   filter (fun d => appended_name (snd d)) fs)%list.

Definition kernel_declaration (d : positive * func) := String.prefix "kernel/" (fn_file (snd d)).
Fixpoint kernel_extent (fs : list (positive * func)) : nat :=
  match fs with
  | [] => 0%nat
  | d :: rest => if kernel_declaration d then S (kernel_extent rest) else 0%nat
  end.
Definition code_order (fs : list (positive * func)) :=
  let n := kernel_extent fs in
  (kernel_codes (firstn n fs) ++ skipn n fs)%list.

Fixpoint call_entities P N (fs : list (positive * func)) (code : positive) : list entity :=
  match fs with
  | [] => []
  | (pos, f) :: rest =>
    let e := entity_of N (pos, with_defaults P f) in
    Entity code (en_function e) (en_defined e) (en_parameters e)
      (en_result e) (en_required e) (en_declared e) ::
      call_entities P N rest (Pos.succ code)
  end.

Definition elaborate (D : directives) (P : program) : checked program :=
  let N := names_of P in
  let entries := code_order (numbered (prg_functions P) 1) in
  let n := kernel_extent entries in
  let ks := firstn n entries in let callers := skipn n entries in
  let special := filter (fun d => match forwarded_key N (snd (snd d)) with
     | None => false | Some _ => true end) (combine (seq 0 n) ks) in
  let count := List.length special in
  let codes := combine (map (fun d => Pos.of_succ_nat (fst d)) special)
                       (map Pos.of_succ_nat (seq n count)) in
  let E := group_entities (call_entities P N ks 1 ++ call_entities P N callers (Pos.of_succ_nat (n+count)))%list in
  let constants := constant_table P N in
  let one := elaborate_function P N D E codes constants in
  fs <- each (one false) ks ;
  extra <- each (one true) (map snd special) ;
  rest <- each (one false) callers ;
  cs <- each (elaborate_class P N D E codes constants) (prg_classes P) ;
  vs <- each (elaborate_variable P N D E codes constants) (prg_variables P) ;
  Fine (Program (fs ++ extra ++ rest)%list cs (prg_enums P) vs (prg_aliases P)).

(* The files each file includes, directly or through others, of the set. *)
Definition included_name (line : string) : option string :=
  match strip_prefix "#include """ line with
  | Some rest => match index 0 """" rest with Some n => Some (substring 0 n rest) | None => None end
  | None => None
  end.
Fixpoint ends_with (tail s : string) : bool :=
  String.eqb tail s || match s with EmptyString => false | String _ s => ends_with tail s end.
Definition includes_of (files : list (string * list string)) : list (string * list string) :=
  let direct (lines : list string) : list string :=
    List.concat (map (fun l => match included_name l with
      | Some n => filter (ends_with ("/" ++ n)) (map fst files) | None => [] end) lines) in
  let once := map (fun f => (fst f, direct (snd f))) files in
  let more (t : list (string * list string)) := map (fun f =>
    (fst f, deduplicate (snd f ++ List.concat (map (fun g => match assoc g once with Some l => l | None => [] end) (snd f))) [])%list) t in
  Nat.iter 8 more once.
Definition import_name (line : string) : option string :=
  match strip_prefix "using " line with
  | Some rest => match index 0 ";" rest, index 0 "=" rest, index 0 "::" rest with
                 | Some n, None, Some _ => Some (substring 0 n rest) | _, _, _ => None end
  | None => None
  end.
Definition imports_of (files : list (string * list string)) : list (string * list string) :=
  map (fun f => (fst f, List.concat (map (fun l => match import_name l with Some n => [n] | None => [] end) (snd f)))) files.
Definition directives_of (files : list (string * list string)) : directives :=
  match translation_units files with
  | Some units => Directives (includes_of units) (imports_of units)
  | None => Directives [] []
  end.
(* The program that a set of sources is. *)
Definition source_program (files : list (string * list string)) : checked program :=
  match parse_files files with
  | POk P _ => elaborate (directives_of files) P
  | PErr m _ => Refused m
  end.
