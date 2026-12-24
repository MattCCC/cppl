(* Where the text of a program meets a class whose own text a host runs.

   NativeUnrMachine keeps an object of such a class as a value of its library
   and runs the operations of the library on it. A host that runs the class's
   own text has to see where an object of the class begins, where it ends and
   where a member of it is called: NativeUnrSource makes each of these a call
   of the machine, by the number the member has among the functions of the
   program, and what that number enters is the operation of the library. What
   is read off the text for that is collected here, once for a program:

   - the members of the marked classes, each with what it is to the library
     (`role`) and which of its parameters are rvalue references;
   - the names a function declares of a marked class, as objects or as
     references, by the scope of the function;
   - the functions that take a std::span by value, for which a marked object
     handed over is converted by the callee (`variant`, `spanning`).

   A second class is one more name in `marked_classes`; a member the library
   has no operation for is one more `role`.

   The ordered table of the kernel, detail::OrderedTable, is used in more ways
   than those classes: it is a member of other objects and is moved with them,
   its members are templates, and a loop goes through it by its iterator. What
   is read off the text for it stands beside the rest, in lists of its own
   (`table_marks`):

   - the members a client enters, each with what the text does to enter it
     (`table_use`) and what arguments it takes;
   - where a function names a table, which is x, x.f or x->f (`table_path`);
   - the names a function gives to iterators of a table;
   - the names of the objects with a table in them that a function gives back
     by `return x;`. Such an object leaves by the move of its members
     ([class.copy.elision]/3), so the table in it by its move constructor.

   No type of an expression is known here. A place is found by the type that x
   is declared of, by the members of its class and, where x is declared auto,
   by the name of the member alone. That the kernel has a table at each of
   these places and at no other is proved over its typed text, as is the member
   that every call enters (NativeUnrTableSurvey). *)
From Stdlib Require Import List String Bool Arith PArith NArith FMapPositive Lia.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics.
From CppL Require NativeCxxTyping.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* What a member of a marked class is to the library. *)
Inductive role : Type :=
| Constructs            (* the default constructor: the cell has just begun *)
| Destroys              (* the destructor: the cell is about to end *)
| Method (m : string)   (* a member function, by its name *)
| Index                 (* operator[] *)
| Spans.                (* the conversion to a std::span over the elements *)
Definition role_eqb (a b : role) : bool :=
  match a, b with
  | Constructs, Constructs | Destroys, Destroys | Index, Index | Spans, Spans => true
  | Method m, Method n => String.eqb m n
  | _, _ => false
  end.
Lemma role_eqb_eq : forall a b, role_eqb a b = true -> a = b.
Proof.
  intros [| |m| |] [| |n| |] H; try discriminate H; try reflexivity. apply String.eqb_eq in H. now subst.
Qed.

Record mark := Mark {
  mark_class : string;
  mark_role : role;
  mark_takes : list bool        (* of each parameter: it is an rvalue reference *)
}.

(* What the text does to enter a member of the table or of its iterator. *)
Inductive table_use : Type :=
| Calls (m : string)   (* x.m(..) *)
| Subscripts           (* x[k] *)
| Follows              (* it->f *)
| Reads                (* the element of a turn of a range-based for *)
| Advances             (* the step to its next turn *)
| Gives.               (* return x; the move constructor *)
Definition use_eqb (a b : table_use) : bool :=
  match a, b with
  | Calls m, Calls n => String.eqb m n
  | Subscripts, Subscripts | Follows, Follows | Reads, Reads | Advances, Advances | Gives, Gives => true
  | _, _ => false
  end.
Lemma use_eqb_eq : forall a b, use_eqb a b = true -> a = b.
Proof.
  intros [m| | | | |] [n| | | | |] H; try discriminate H; try reflexivity. apply String.eqb_eq in H. now subst.
Qed.
Record table_member := Member {
  tm_use : table_use;
  tm_takes : list bool;         (* of each parameter but a pack: it takes an rvalue only *)
  tm_rest : bool                (* a pack takes the arguments that are left *)
}.
(* Where a function names a table: x, x.f or x->f. *)
Inductive table_path : Type := Plain (x : string) | Dot (x f : string) | Through (x f : string).
Record table_marks := Tables {
  tb_members : list (positive * table_member);    (* by number *)
  tb_places : list (scope * table_path);          (* where a function of the scope names a table *)
  tb_iterators : list (scope * string);           (* the names of its iterators *)
  tb_given : list (scope * string)                (* the names of what it gives back with a table in it *)
}.
Definition no_tables : table_marks := Tables [] [] [] [].

Record marks := Marked {
  mk_limit : positive;                            (* above the number of every function *)
  mk_classes : list string;                       (* the marked classes *)
  mk_members : list (positive * mark);          (* their members, by number *)
  mk_objects : list (scope * string * string);    (* scope, name, class *)
  mk_spans : list (positive * list bool);         (* of each parameter of a function: a std::span by value *)
  mk_tables : table_marks
}.
(* The marks of a program without a table. *)
Abbreviation Marks limit classes members objects spans := (Marked limit classes members objects spans no_tables).

Definition mark_at (M : marks) (i : positive) : option mark := table_lookup i (mk_members M).
(* The two questions NativeUnrOpaque asks of a number. *)
Definition mark_begins (M : marks) (i : positive) : bool :=
  match mark_at M i with Some mb => role_eqb (mark_role mb) Constructs | None => false end.
Definition mark_member (M : marks) (i : positive) : bool :=
  match mark_at M i with Some mb => negb (role_eqb (mark_role mb) Constructs) | None => false end.

(* ------------------------------------------------------------------------ *)
(* Which member a call names.                                                *)

(* An rvalue reference binds no lvalue ([dcl.init.ref]/5.2), and where it binds
   it is the better of two references ([over.ics.rank]/3.2.3). `forms` says of
   each argument that it is an rvalue; the result counts the rvalues bound to
   rvalue references. *)
Fixpoint binds (takes forms : list bool) : option nat :=
  match takes, forms with
  | [], [] => Some 0
  | t :: takes, f :: forms =>
      match binds takes forms with
      | Some n => if t then (if f then Some (S n) else None) else Some n
      | None => None
      end
  | _, _ => None
  end.
Definition candidate (c : string) (r : role) (forms : list bool) (x : positive * mark) : option (positive * nat) :=
  if String.eqb (mark_class (snd x)) c && role_eqb (mark_role (snd x)) r then
    match binds (mark_takes (snd x)) forms with Some n => Some (fst x, n) | None => None end
  else None.
Definition better (c : string) (r : role) (forms : list bool) (acc : option (positive * nat)) (x : positive * mark)
    : option (positive * nat) :=
  match candidate c r forms x, acc with
  | Some (i, n), Some (_, m) => if Nat.ltb m n then Some (i, n) else acc
  | Some y, None => Some y
  | None, _ => acc
  end.
(* The member of the class c in this role that the arguments choose: the first
   of those that bind the most rvalues to rvalue references. *)
Definition chosen (M : marks) (c : string) (r : role) (forms : list bool) : option positive :=
  match fold_left (better c r forms) (mk_members M) None with
  | Some (i, _) =>
      match mark_at M i with
      | Some mb => if String.eqb (mark_class mb) c && role_eqb (mark_role mb) r then Some i else None
      | None => None
      end
  | None => None
  end.
Lemma chosen_found : forall M c r forms i, chosen M c r forms = Some i ->
  exists mb, mark_at M i = Some mb /\ mark_class mb = c /\ mark_role mb = r.
Proof.
  intros M c r forms i H. unfold chosen in H. destruct (fold_left _ _ _) as [[j n]|]; [|discriminate H].
  destruct (mark_at M j) as [mb|] eqn:E; [|discriminate H].
  destruct (String.eqb (mark_class mb) c && role_eqb (mark_role mb) r) eqn:B; [|discriminate H]. injection H as <-.
  apply andb_prop in B as [C R]. exists mb. split; [exact E|]. split; [now apply String.eqb_eq | now apply role_eqb_eq].
Qed.
(* Of `const T&` and `T&&` an lvalue takes the first and an rvalue the second,
   in whichever order the class declares the two. *)
Lemma chosen_by_category : forall c m i j members, i <> j ->
  members = [(i, Mark c (Method m) [false]); (j, Mark c (Method m) [true])] \/
  members = [(j, Mark c (Method m) [true]); (i, Mark c (Method m) [false])] ->
  chosen (Marks 1 [c] members [] []) c (Method m) [false] = Some i /\
  chosen (Marks 1 [c] members [] []) c (Method m) [true] = Some j.
Proof.
  intros c m i j members D Or.
  assert (Eij : Pos.eqb i j = false) by (apply Pos.eqb_neq; exact D).
  assert (Eji : Pos.eqb j i = false) by (apply Pos.eqb_neq; intros E; apply D; symmetry; exact E).
  destruct Or as [-> | ->]; unfold chosen, mark_at, better, candidate;
    once (repeat (cbn [mk_members fold_left fst snd mark_class mark_role mark_takes binds role_eqb table_lookup Nat.ltb Nat.leb andb];
                  rewrite ?String.eqb_refl, ?Pos.eqb_refl, ?Eij, ?Eji)); split; reflexivity.
Qed.

(* The member of the table with a number, by what the text does to enter it. *)
Definition table_at (M : marks) (i : positive) : option table_use :=
  match table_lookup i (tb_members (mk_tables M)) with Some tm => Some (tm_use tm) | None => None end.
(* Whether a member takes these arguments, of each whether it is an rvalue. *)
Fixpoint fits (takes : list bool) (rest : bool) (forms : list bool) : bool :=
  match takes, forms with
  | [], [] => true
  | [], _ :: _ => rest
  | _ :: _, [] => false
  | t :: takes, f :: forms => if (if t then f else true) then fits takes rest forms else false
  end.
(* The member that is entered in this way with these arguments, if one takes
   them and no other does. *)
Definition table_entry (M : marks) (u : table_use) (forms : list bool) : option positive :=
  match filter (fun x => if use_eqb (tm_use (snd x)) u then fits (tm_takes (snd x)) (tm_rest (snd x)) forms else false)
          (tb_members (mk_tables M)) with
  | [(i, _)] => match table_at M i with Some v => if use_eqb v u then Some i else None | None => None end
  | _ => None
  end.
Lemma table_entry_found : forall M u forms i, table_entry M u forms = Some i -> table_at M i = Some u.
Proof.
  intros M u forms i H. unfold table_entry in H. destruct (filter _ _) as [|[j tm] [|]]; try discriminate H.
  destruct (table_at M j) as [v|] eqn:E; [|discriminate H]. destruct (use_eqb v u) eqn:U; [|discriminate H].
  injection H as <-. rewrite E. f_equal. exact (use_eqb_eq _ _ U).
Qed.

(* ------------------------------------------------------------------------ *)
(* The names of the objects.                                                 *)

(* The marked class a type names: of an object or of a reference to one. *)
Fixpoint named_class (cs : list string) (t : cty) : option string :=
  match t with
  | TyName n _ => if member_of n cs then Some n else None
  | TyConst t | TyRef t | TyRRef t => named_class cs t
  | _ => None
  end.
Fixpoint strings_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => String.eqb x y && strings_eqb a b
  | _, _ => false
  end.
Definition scope_eqb (a b : scope) : bool :=
  strings_eqb (sc_enclosing a) (sc_enclosing b) && String.eqb (sc_class a) (sc_class b)
  && String.eqb (sc_file a) (sc_file b) && strings_eqb (sc_templates a) (sc_templates b).
Fixpoint declared_in (sc : scope) (x : string) (l : list (scope * string * string)) : option string :=
  match l with
  | [] => None
  | (s, y, c) :: l => if String.eqb x y && scope_eqb sc s then Some c else declared_in sc x l
  end.
(* The marked class of which a function of this scope declares the name x. *)
Definition declared_class (M : marks) (sc : scope) (x : string) : option string := declared_in sc x (mk_objects M).

(* Every name a text binds to an object, with the type it is declared of; a
   name bound to a part of an object has none. A lambda is read with the
   function it stands in: it runs in the same scope. *)
Fixpoint expr_binders (e : expr) {struct e} : list (string * cty) :=
  let all := fix all (es : list expr) : list (string * cty) :=
    match es with [] => [] | e :: es => expr_binders e ++ all es end in
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expr_binders a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_binders a ++ expr_binders b
  | ECall f es => expr_binders f ++ all es
  | EBraced _ es | EList es => all es
  | ECond c a b => expr_binders c ++ expr_binders a ++ expr_binders b
  | ELambda _ ps _ body => map (fun p => (par_name p, par_type p)) ps ++ stmt_binders body
  | _ => []
  end
with stmt_binders (s : stmt) {struct s} : list (string * cty) :=
  let all := fix all (es : list expr) : list (string * cty) :=
    match es with [] => [] | e :: es => expr_binders e ++ all es end in
  let of_init (i : init) : list (string * cty) :=
    match i with INone => [] | IEq e => expr_binders e | IParen es | IBrace es => all es end in
  let of_condition (c : condition) : list (string * cty) :=
    match c with CExpr e => expr_binders e | CDecl t x e => (x, t) :: expr_binders e end in
  match s with
  | SSeq a b => stmt_binders a ++ stmt_binders b
  | SBlock a => stmt_binders a
  | SExpr e => expr_binders e
  | SDecl t x i => (x, t) :: of_init i
  | SBind _ xs e => map (fun x => (x, TyAuto)) xs ++ expr_binders e
  | SReturn (Some e) | SThrow (Some e) => expr_binders e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_binders first ++ of_condition c ++ stmt_binders a ++ stmt_binders b
  | SWhile c a => of_condition c ++ stmt_binders a
  | SFor first c e a => stmt_binders first ++ expr_binders c ++ expr_binders e ++ stmt_binders a
  | SForRange t xs e a =>
      match xs with [x] => [(x, t)] | _ => map (fun x => (x, TyAuto)) xs end ++ expr_binders e ++ stmt_binders a
  | SSwitch e groups =>
      expr_binders e ++ (fix cases (gs : list (list label * stmt)) : list (string * cty) :=
        match gs with [] => [] | (_, a) :: gs => stmt_binders a ++ cases gs end) groups
  | STry a handlers =>
      stmt_binders a ++ (fix catches (hs : list (option cty * stmt)) : list (string * cty) :=
        match hs with [] => [] | (_, a) :: hs => stmt_binders a ++ catches hs end) handlers
  | _ => []
  end.
Definition init_binders (i : init) : list (string * cty) :=
  match i with
  | INone => []
  | IEq e => expr_binders e
  | IParen es | IBrace es => flat_map expr_binders es
  end.
Definition function_binders (f : func) : list (string * cty) :=
  map (fun p => (par_name p, par_type p)) (fn_params f)
  ++ flat_map (fun d => match d with Some e => expr_binders e | None => [] end) (fn_defaults f)
  ++ flat_map (fun i => init_binders (snd i)) (fn_inits f)
  ++ match fn_body f with Some body => stmt_binders body | None => [] end.

(* ------------------------------------------------------------------------ *)
(* The marks of a program.                                                   *)

Fixpoint after_prefix (p s : string) : option string :=
  match p, s with
  | EmptyString, _ => Some s
  | String a p, String b s => if Ascii.eqb a b then after_prefix p s else None
  | _, _ => None
  end.
(* A constructor that takes an argument, an assignment and a static member have
   no role: nothing of the library is called by them. *)
Definition function_role (f : func) : option role :=
  let named n := String.eqb (fn_name f) (fn_class f ++ "::" ++ n) in
  if fn_static f then None
  else if named "defaulted constructor" || named "constructor" then
    match fn_params f with [] => Some Constructs | _ => None end
  else if named "~" then Some Destroys
  else if named "operator=" then None
  else if named "operator[]" then Some Index
  else if named "operator std::span" then Some Spans
  else match after_prefix (fn_class f ++ "::") (fn_name f) with Some m => Some (Method m) | None => None end.
Definition takes_rvalue (p : param) : bool := match par_type p with TyRRef _ => true | _ => false end.
Definition program_members (cs : list string) (fs : list (positive * func)) : list (positive * mark) :=
  flat_map (fun x =>
    if member_of (fn_class (snd x)) cs then
      match function_role (snd x) with
      | Some r => [(fst x, Mark (fn_class (snd x)) r (map takes_rvalue (fn_params (snd x))))]
      | None => []
      end
    else []) fs.
Definition function_objects (cs : list string) (f : func) : list (scope * string * string) :=
  flat_map (fun b => match named_class cs (snd b) with Some c => [(scope_of f, fst b, c)] | None => [] end)
    (function_binders f).
Definition program_objects (cs : list string) (fs : list (positive * func)) : list (scope * string * string) :=
  flat_map (fun x => if member_of (fn_class (snd x)) cs then [] else function_objects cs (snd x)) fs.
Fixpoint is_span (t : cty) : bool :=
  match t with TyName n _ => String.eqb n "std::span" | TyConst t => is_span t | _ => false end.
Definition program_spans (fs : list (positive * func)) : list (positive * list bool) :=
  flat_map (fun x =>
    let bs := map (fun p => is_span (par_type p)) (fn_params (snd x)) in
    if existsb (fun b => b) bs then [(fst x, bs)] else []) fs.
Definition marks_of (cs : list string) (fs : list (positive * func)) : marks :=
  Marks (Pos.succ (fold_left (fun m x => Pos.max m (fst x)) fs 1%positive)) cs
    (program_members cs fs) (program_objects cs fs) (program_spans fs).

(* The table of the names is exact where every name a function binds has in it
   the class its own type names. *)
Definition same_class (a b : option string) : bool :=
  match a, b with
  | Some x, Some y => String.eqb x y
  | None, None => true
  | _, _ => false
  end.
Definition uniform (M : marks) (fs : list (positive * func)) : bool :=
  forallb (fun x => member_of (fn_class (snd x)) (mk_classes M) ||
    forallb (fun b => same_class (declared_class M (scope_of (snd x)) (fst b)) (named_class (mk_classes M) (snd b)))
      (function_binders (snd x))) fs.

(* ------------------------------------------------------------------------ *)
(* The marks of the table.                                                   *)

Definition path_of (e : expr) : option table_path :=
  match e with
  | EId x [] => Some (Plain x)
  | EMember (EId x []) f => Some (Dot x f)
  | EArrow (EId x []) f => Some (Through x f)
  | _ => None
  end.
Definition path_eqb (p q : table_path) : bool :=
  match p, q with
  | Plain x, Plain y => String.eqb x y
  | Dot x f, Dot y g | Through x f, Through y g => if String.eqb x y then String.eqb f g else false
  | _, _ => false
  end.
Fixpoint listed {A} (same : A -> A -> bool) (sc : scope) (a : A) (l : list (scope * A)) : bool :=
  match l with
  | [] => false
  | (s, b) :: l => if (if same a b then scope_eqb sc s else false) then true else listed same sc a l
  end.
(* What a function of this scope means by an expression: a table, an iterator
   of one, and by a name it gives back an object with a table in it. *)
Definition table_here (M : marks) (sc : scope) (e : expr) : bool :=
  match path_of e with Some p => listed path_eqb sc p (tb_places (mk_tables M)) | None => false end.
Definition iterator_here (M : marks) (sc : scope) (e : expr) : bool :=
  match e with EId x [] => listed String.eqb sc x (tb_iterators (mk_tables M)) | _ => false end.
Definition given_here (M : marks) (sc : scope) (x : string) : bool := listed String.eqb sc x (tb_given (mk_tables M)).

Definition table_class : string := "detail::OrderedTable".
Definition iterator_class : string := "detail::OrderedTable::const_iterator".
Definition use_of (f : func) : option table_use :=
  if String.eqb (fn_class f) table_class then
    match function_role f with
    | Some (Method m) => Some (Calls m)
    | Some Index => Some Subscripts
    | Some _ => None
    | None =>
        match fn_params f with
        | [Param (TyRRef (TyName c [])) _] =>
            if String.eqb table_class ("detail::" ++ c) then
              if String.eqb (fn_name f) (table_class ++ "::defaulted constructor") then Some Gives
              else if String.eqb (fn_name f) (table_class ++ "::constructor") then Some Gives else None
            else None
        | _ => None
        end
    end
  else if String.eqb (fn_class f) iterator_class then
    match function_role f with
    | Some (Method m) =>
        if String.eqb m "operator->" then Some Follows else if String.eqb m "operator*" then Some Reads
        else if String.eqb m "operator++" then Some Advances else None
    | _ => None
    end
  else None.
(* T&& takes an rvalue only, but for a template parameter T of the member
   itself, where it takes an lvalue as well ([temp.deduct.call]/3). The table
   and its members list the parameters of the class first. *)
Definition only_rvalue (N : names) (f : func) (p : param) : bool :=
  match par_type p with
  | TyRRef (TyName n []) =>
      if member_of n (fn_template f) then
        match look (nm_classes N) (fn_class f) with Some c => member_of n (cls_template c) | None => true end
      else true
  | TyRRef _ => true
  | _ => false
  end.
Definition is_pack (p : param) : bool := match par_type p with TyPack _ => true | _ => false end.
Definition table_members (N : names) (fs : list (positive * func)) : list (positive * table_member) :=
  flat_map (fun x => match use_of (snd x) with
    | Some u => [(fst x, Member u (map (only_rvalue N (snd x)) (filter (fun p => negb (is_pack p)) (fn_params (snd x))))
                    (existsb is_pack (fn_params (snd x))))]
    | None => []
    end) fs.

(* The members of these classes that are tables, by class and name, and those
   of the classes with a table in them, down to the given depth of members. *)
Definition table_fields (classes : list class) : list (string * string) :=
  flat_map (fun k => flat_map (fun x => match named_class [table_class] (fld_type x) with
      | Some _ => [(cls_name k, fld_name x)] | None => [] end) (cls_fields k)) classes.
Fixpoint holders (classes : list class) (depth : nat) : list string :=
  match depth with
  | O => []
  | S depth =>
      let below := table_class :: holders classes depth in
      flat_map (fun k => if existsb (fun x => match fld_type x with TyName c _ => member_of c below | _ => false end) (cls_fields k)
                         then [cls_name k] else []) classes
  end.
(* The statements of a body that no other statement of it holds together:
   those in its blocks, branches, loops and handlers. *)
Fixpoint simple_statements (s : stmt) {struct s} : list stmt :=
  match s with
  | SSeq a b => simple_statements a ++ simple_statements b
  | SBlock a | SWhile _ a | SForRange _ _ _ a => simple_statements a
  | SIf _ first _ a b => simple_statements first ++ simple_statements a ++ simple_statements b
  | SFor first _ _ a => simple_statements first ++ simple_statements a
  | SSwitch _ groups =>
      (fix cases (gs : list (list label * stmt)) : list stmt :=
         match gs with [] => [] | (_, a) :: gs => simple_statements a ++ cases gs end) groups
  | STry a handlers =>
      simple_statements a ++ (fix catches (hs : list (option cty * stmt)) : list stmt :=
        match hs with [] => [] | (_, a) :: hs => simple_statements a ++ catches hs end) handlers
  | _ => [s]
  end.

Definition is_auto (t : cty) : bool :=
  match t with TyAuto | TyConst TyAuto | TyRef TyAuto | TyRef (TyConst TyAuto) | TyRRef TyAuto => true | _ => false end.
Fixpoint referred (t : cty) : cty := match t with TyConst t | TyRef t | TyRRef t | TyPtr t => referred t | _ => t end.
Section Names.
Variable fields : list (string * string).
Variable held : list string.
Variable f : func.
Variable binders : list (string * cty).
Fixpoint field_in (c : option string) (m : string) (l : list (string * string)) : bool :=
  match l with
  | [] => false
  | (d, n) :: l =>
      if (if String.eqb m n then match c with Some c => String.eqb c d | None => true end else false) then true else field_in c m l
  end.
Definition names_table (p : table_path) : bool :=
  match p with
  | Plain x =>
      match assoc x binders with
      | Some t => match named_class [table_class] t with Some _ => true | None => false end
      | None => field_in (Some (fn_class f)) x fields
      end
  | Dot x m | Through x m =>
      if field_in None m fields then
        match assoc x binders with
        | Some t => if is_auto t then true else match referred t with TyName c _ => field_in (Some c) m fields | _ => false end
        | None => false
        end
      else false
  end.
Definition table_named (e : expr) : list table_path :=
  match path_of e with Some p => if names_table p then [p] else [] | None => [] end.
(* A name made by a search of a table is an iterator. *)
Definition searched (s : stmt) : list string :=
  match s with
  | SDecl _ x (IEq (ECall (EMember a m) _)) => if String.eqb m "find" then map (fun _ => x) (table_named a) else []
  | _ => []
  end.
Definition given_back (s : stmt) : list string :=
  match s with
  | SReturn (Some (EId x [])) =>
      match assoc x binders with Some (TyName c _) => if member_of c held then [x] else [] | _ => [] end
  | _ => []
  end.
End Names.
Definition distinct {A} (same : A -> A -> bool) (l : list A) : list A :=
  fold_right (fun a l => if existsb (same a) l then l else a :: l) [] l.
(* The lists of the program are computed once, and of an expression only its
   names are looked at: the marks are evaluated in every run of the machine
   that a proof computes. *)
Definition table_marks_of (N : names) (fs : list (positive * func)) : table_marks :=
  let classes := map snd (PositiveMap.elements (nm_classes N)) in
  let fields := table_fields classes in
  let held := holders classes 2 in
  let found := flat_map (fun x =>
    if member_of (fn_class (snd x)) container_classes then [] else
    let f := snd x in
    let binders := function_binders f in
    let body := match fn_body f with Some b => simple_statements b | None => [] end in
    [(scope_of f, distinct path_eqb (flat_map (table_named fields f binders) (NativeCxxTyping.function_expressions f)),
      flat_map (searched fields f binders) body, flat_map (given_back held binders) body)]) fs in
  Tables (table_members N fs)
    (flat_map (fun y => map (pair (fst (fst (fst y)))) (snd (fst (fst y)))) found)
    (flat_map (fun y => map (pair (fst (fst (fst y)))) (snd (fst y))) found)
    (flat_map (fun y => map (pair (fst (fst (fst y)))) (snd y)) found).

(* The classes marked today, and the table. *)
Definition marked_classes : list string := ["FrameBuffer"].
Definition program_marks (N : names) (fs : list (positive * func)) : marks :=
  let M := marks_of marked_classes fs in
  Marked (mk_limit M) (mk_classes M) (mk_members M) (mk_objects M) (mk_spans M) (table_marks_of N fs).

(* ------------------------------------------------------------------------ *)
(* The entries of a function.                                                *)

(* A function that takes a std::span by value converts what it is handed
   before it binds the parameter. Handed a marked object, the conversion is a
   member of the object's class and so a call; the caller says so by the number
   it enters: i + limit * code, where the digit of the code at a position names
   the conversion that position needs, and no digit is none. The multiples of
   the limit are the number of no function. *)
Definition variant (n i : positive) (code : N) : positive :=
  match code with N0 => i | Npos c => (i + n * c)%positive end.
Definition entry_of (n e : positive) : positive * N :=
  match (Npos e mod Npos n)%N with
  | Npos r => (r, (Npos e / Npos n)%N)
  | N0 => (n, (Npos e / Npos n)%N)
  end.
Lemma entry_variant : forall n i code, (i < n)%positive -> entry_of n (variant n i code) = (i, code).
Proof.
  intros n i code L. unfold entry_of.
  assert (E : Npos (variant n i code) = (Npos n * code + Npos i)%N) by (destruct code; cbn; lia).
  assert (R : (Npos i < Npos n)%N) by lia.
  rewrite <- (N.mod_unique _ _ _ _ R E), <- (N.div_unique _ _ _ _ R E). reflexivity.
Qed.

(* The limit is read off the program, one above its highest number: every
   function and every member lies below it, and an entry other than the first
   is the number of no member. A program that grows moves the limit with it. *)
Lemma lookup_in : forall A i (l : list (positive * A)) a, table_lookup i l = Some a -> In (i, a) l.
Proof.
  intros A i l a. induction l as [|[j b] l IH]; cbn [table_lookup]; intros H; [discriminate H|].
  destruct (Pos.eqb_spec i j) as [->|]; [injection H as ->; left; reflexivity | right; exact (IH H)].
Qed.
Lemma highest_above : forall A (l : list (positive * A)) a, (a <= fold_left (fun m x => Pos.max m (fst x)) l a)%positive.
Proof. intros A l. induction l as [|x l IH]; intros a; cbn [fold_left]; [lia|]. specialize (IH (Pos.max a (fst x))). lia. Qed.
Lemma highest_in : forall A (l : list (positive * A)) a x, In x l ->
  (fst x <= fold_left (fun m x => Pos.max m (fst x)) l a)%positive.
Proof.
  intros A l. induction l as [|y l IH]; intros a x H; [destruct H|]. cbn [fold_left]. destruct H as [->|H]; [|exact (IH _ _ H)].
  pose proof (highest_above A l (Pos.max a (fst x))). lia.
Qed.
Lemma function_below : forall cs fs i f, table_lookup i fs = Some f -> (i < mk_limit (marks_of cs fs))%positive.
Proof.
  intros cs fs i f H. apply lookup_in in H. pose proof (highest_in _ fs 1%positive _ H) as L. cbn [fst] in L.
  unfold marks_of. cbn [mk_limit]. lia.
Qed.
Lemma member_listed : forall cs fs i mk, In (i, mk) (program_members cs fs) -> exists f, In (i, f) fs.
Proof.
  intros cs fs i mk H. unfold program_members in H. apply in_flat_map in H as [[j f] [In0 H]]. cbn [fst snd] in H.
  destruct (member_of (fn_class f) cs); [|destruct H]. destruct (function_role f); [|destruct H].
  destruct H as [E|[]]. injection E as -> _. exists f. exact In0.
Qed.
Lemma member_below : forall cs fs i mk, mark_at (marks_of cs fs) i = Some mk -> (i < mk_limit (marks_of cs fs))%positive.
Proof.
  intros cs fs i mk H. unfold mark_at, marks_of in H. cbn [mk_members] in H. apply lookup_in in H.
  destruct (member_listed _ _ _ _ H) as [f In0]. pose proof (highest_in _ fs 1%positive _ In0) as L. cbn [fst] in L.
  unfold marks_of. cbn [mk_limit]. lia.
Qed.
Lemma variant_unmarked : forall cs fs i c,
  mark_at (marks_of cs fs) (variant (mk_limit (marks_of cs fs)) i (Npos c)) = None.
Proof.
  intros cs fs i c. destruct (mark_at _ _) as [mk|] eqn:E; [|reflexivity]. apply member_below in E. cbn [variant] in E. nia.
Qed.
Lemma variant_no_function : forall cs fs i c, table_lookup (variant (mk_limit (marks_of cs fs)) i (Npos c)) fs = None.
Proof.
  intros cs fs i c. destruct (table_lookup _ fs) as [f|] eqn:E; [|reflexivity]. apply (function_below cs) in E.
  cbn [variant] in E. nia.
Qed.
Lemma table_below : forall N fs i u, table_at (program_marks N fs) i = Some u -> (i < mk_limit (program_marks N fs))%positive.
Proof.
  intros N fs i u H. unfold table_at in H. cbn [program_marks mk_tables table_marks_of tb_members] in H.
  destruct (table_lookup i (table_members N fs)) as [tm|] eqn:E; [|discriminate H]. apply lookup_in in E.
  unfold table_members in E. apply in_flat_map in E as [[j f] [In0 E]]. cbn [fst snd] in E.
  destruct (use_of f); [|destruct E]. destruct E as [E|[]]. injection E as -> _.
  pose proof (highest_in _ fs 1%positive _ In0) as L. cbn [fst] in L. unfold program_marks, marks_of. cbn [mk_limit]. lia.
Qed.
Lemma variant_untabled : forall N fs i c,
  table_at (program_marks N fs) (variant (mk_limit (program_marks N fs)) i (Npos c)) = None.
Proof.
  intros N fs i c. destruct (table_at _ _) as [u|] eqn:E; [|reflexivity]. apply table_below in E. cbn [variant] in E. nia.
Qed.

(* The conversions to a span, in the order of the members; the digit of a class
   is the place of its conversion, counted from one. *)
Definition spanners (M : marks) : list (positive * string) :=
  flat_map (fun x => match mark_role (snd x) with Spans => [(fst x, mark_class (snd x))] | _ => [] end) (mk_members M).
Definition base (M : marks) : N := N.of_nat (S (List.length (spanners M))).
Fixpoint digit_in (c : string) (l : list (positive * string)) (d : nat) : nat :=
  match l with
  | [] => 0
  | (_, c') :: l => if String.eqb c c' then S d else digit_in c l (S d)
  end.
Definition digit_of (M : marks) (c : string) : nat := digit_in c (spanners M) 0.
Fixpoint encode (b : N) (ds : list nat) : N :=
  match ds with [] => 0%N | d :: ds => (N.of_nat d + b * encode b ds)%N end.
Fixpoint digit (b : N) (code : N) (j : nat) : nat :=
  match j with O => N.to_nat (code mod b) | S j => digit b (code / b) j end.
(* The conversion the code names at the position j. *)
Definition spanning (M : marks) (code : N) (j : nat) : option positive :=
  match digit (base M) code j with
  | O => None
  | S d =>
      match nth_error (spanners M) d with
      | Some (i, _) =>
          match mark_at M i with
          | Some mb => match mark_role mb with Spans => Some i | _ => None end
          | None => None
          end
      | None => None
      end
  end.
Lemma spanning_found : forall M code j i, spanning M code j = Some i ->
  exists mb, mark_at M i = Some mb /\ mark_role mb = Spans.
Proof.
  intros M code j i H. unfold spanning in H. destruct (digit _ _ _) as [|d]; [discriminate H|].
  destruct (nth_error _ _) as [[k c]|]; [|discriminate H]. destruct (mark_at M k) as [mb|] eqn:E; [|discriminate H].
  destruct (mark_role mb) eqn:R; try discriminate H. injection H as <-. exists mb. split; [exact E | exact R].
Qed.
Lemma spanning_none : forall M j, spanning M 0 j = None.
Proof.
  intros M j. unfold spanning. assert (D : digit (base M) 0 j = 0); [|rewrite D; reflexivity].
  induction j as [|j IH]; cbn [digit]; [rewrite N.Div0.mod_0_l; reflexivity | rewrite N.Div0.div_0_l; exact IH].
Qed.
(* The positions of a function that take a span. *)
Definition spans_of (M : marks) (i : positive) : list bool :=
  match table_lookup i (mk_spans M) with Some bs => bs | None => [] end.
