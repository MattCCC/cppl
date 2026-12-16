(* Which forms of C++ a program is written in, read from its tree.

   The semantics is validated on the forms the probes use. A form the kernel
   uses and no validated probe does is a form whose meaning rests on the
   semantics alone, so the set of those is computed here and has to be the one
   recorded in tests/formal/semantics/residual.tsv, both ways.

   A form is a name: the constructor of the tree with what selects its
   meaning, an operator, a cast's target, a library name or a member. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeCxxSyntax NativeCxxSemantics.
Import ListNotations.
Local Open Scope string_scope.

Definition unary_form (o : unop) : string :=
  match o with UNot => "!" | UNeg => "-" | UCompl => "~" | UDeref => "*" | UAddr => "&"
  | UPreInc => "++" | UPreDec => "--" end.
Definition binary_form (o : binop) : string :=
  match o with
  | BAdd => "+" | BSub => "-" | BMul => "*" | BDiv => "/" | BRem => "%" | BShl => "<<" | BShr => ">>"
  | BAnd => "&" | BOr => "|" | BXor => "^" | BLogAnd => "&&" | BLogOr => "||" | BEq => "==" | BNe => "!="
  | BLt => "<" | BLe => "<=" | BGt => ">" | BGe => ">=" | BSpaceship => "<=>"
  end.
Definition suffix_form (s : lit_suffix) : string :=
  match s with SufNone => "none" | SufU => "U" | SufL => "L" | SufUL => "UL" end.
Definition from_library (n : string) : bool := String.prefix "std::" n || String.prefix "__builtin_" n.
Definition library (n : string) : list string := if from_library n then ["library " ++ n] else [].

Fixpoint of_type (t : cty) : list string :=
  match t with
  | TyName n args => library n ++ flat_map of_type args
  | TyNum _ => []
  | TyConst t => of_type t
  | TyRef t => "type &" :: of_type t
  | TyRRef t => "type &&" :: of_type t
  | TyPtr t => "type *" :: of_type t
  | TyPack t => "type ..." :: of_type t
  | TyAuto => ["type auto"]
  | TyDecl _ => ["type decltype"]
  end.

(* A member of an object whose class the form does not tell. *)
Definition member_form (m : string) : list string := ["member " ++ m].

Fixpoint of_expr (e : expr) {struct e} : list string :=
  match e with
  | EInt _ s => ["literal " ++ suffix_form s]
  | EBool _ => ["literal bool"]
  | EStr _ => ["literal string"]
  | EChr _ => ["literal char"]
  | ENull => ["literal nullptr"]
  | EThis => ["this"]
  | EId n args => library n ++ flat_map of_type args
  | EFunction _ => ["function"]
  | EMethod e _ _ _ => "method" :: of_expr e
  | EMember e _ => "." :: of_expr e
  | EArrow e _ => "->" :: of_expr e
  | EIndex a b => "[]" :: of_expr a ++ of_expr b
  | ECall f args =>
      match f with
      | EMember e m => "method call" :: member_form m ++ of_expr e
      | EArrow e m => "method call" :: member_form m ++ of_expr e
      | f => "call" :: of_expr f
      end ++ flat_map of_expr args
  | EBraced t l => "T{}" :: of_type t ++ flat_map of_expr l
  | EList l => "{}" :: flat_map of_expr l
  | EUn o e => ("unary " ++ unary_form o) :: of_expr e
  | EBin o a b => ("binary " ++ binary_form o) :: of_expr a ++ of_expr b
  | EAssign a b => "=" :: of_expr a ++ of_expr b
  | EOpAssign o a b => ("assign " ++ binary_form o ++ "=") :: of_expr a ++ of_expr b
  | ECond c a b => "?:" :: of_expr c ++ of_expr a ++ of_expr b
  | ECast t e => "static_cast" :: of_type t ++ of_expr e
  | EExpand e => "..." :: of_expr e
  | ELambda cs ps r s =>
      "lambda" ::
      map (fun c => match c with CapAllRef => "capture &" | CapRef _ => "capture &x" | CapThis => "capture this" end) cs ++
      flat_map (fun p => of_type (par_type p)) ps ++
      match r with Some t => of_type t | None => [] end ++ of_stmt s
  end
with of_stmt (s : stmt) {struct s} : list string :=
  match s with
  | SSkip => []
  | SSeq a b => of_stmt a ++ of_stmt b
  | SBlock s => "block" :: of_stmt s
  | SExpr e => of_expr e
  | SDecl t _ i => "declaration" :: of_type t ++ of_init i
  | SBind t _ e => "structured binding" :: of_type t ++ of_expr e
  | SUsing _ t => "alias" :: of_type t
  | SStaticAssert => ["static_assert"]
  | SReturn e => "return" :: match e with Some e => of_expr e | None => [] end
  | SReturnList l => "return {}" :: flat_map of_expr l
  | SIf static i c a b =>
      (if static then "if constexpr" else "if") ::
      (match i with SSkip => [] | _ => ["if with initializer"] end) ++
      of_stmt i ++ of_condition c ++ of_stmt a ++ of_stmt b
  | SWhile c s => "while" :: (match c with CDecl _ _ _ => ["while with declaration"] | CExpr _ => [] end) ++ of_condition c ++ of_stmt s
  | SFor i c n s => "for" :: of_stmt i ++ of_expr c ++ of_expr n ++ of_stmt s
  | SForRange t names e s =>
      "for range" :: (match names with _ :: _ :: _ => ["for range binding"] | _ => [] end) ++
      of_type t ++ of_expr e ++ of_stmt s
  | SSwitch e cases =>
      "switch" :: of_expr e ++
      flat_map (fun c => (flat_map of_label (fst c) ++ of_stmt (snd c))%list) cases
  | SBreak => ["break"]
  | SContinue => ["continue"]
  | SThrow e => match e with Some e => "throw" :: of_expr e | None => ["rethrow"] end
  | STry s handlers =>
      "try" :: of_stmt s ++
      flat_map (fun h => (match fst h with Some t => "catch" :: of_type t | None => ["catch ..."] end ++ of_stmt (snd h))%list)
        handlers
  end
with of_init (i : init) {struct i} : list string :=
  match i with
  | INone => ["init none"]
  | IEq e => "init =" :: of_expr e
  | IParen l => "init ()" :: flat_map of_expr l
  | IBrace l => "init {}" :: flat_map of_expr l
  end
with of_condition (c : condition) {struct c} : list string :=
  match c with
  | CExpr e => of_expr e
  | CDecl t _ e => "condition declaration" :: of_type t ++ of_expr e
  end
with of_label (l : label) {struct l} : list string :=
  match l with LCase e => "case" :: of_expr e | LDefault => ["default"] end.

Definition is_destructor (n : string) : bool := match index 0 "~" n with Some _ => true | None => false end.
Definition of_function (f : func) : list string :=
  flat_map (fun p => of_type (par_type p)) (fn_params f) ++ of_type (fn_return f) ++
  flat_map (fun d => match d with Some e => "default argument" :: of_expr e | None => [] end) (fn_defaults f) ++
  flat_map (fun i => "member initializer" :: of_init (snd i)) (fn_inits f) ++
  (if fn_noexcept f then ["noexcept"] else []) ++
  (if is_destructor (fn_name f) then ["destructor"] else []) ++
  (match fn_template f with [] => [] | _ => ["template"] end) ++
  match fn_body f with Some s => of_stmt s | None => [] end.
Definition of_field (f : field) : list string := of_type (fld_type f) ++ match fld_init f with INone => [] | i => "default member" :: of_init i end.
Definition of_class (c : class) : list string :=
  (if cls_defaulted_eq c then ["defaulted =="] else []) ++
  flat_map of_field (cls_fields c) ++ flat_map of_field (cls_statics c).

Fixpoint once (l : list string) : list string :=
  match l with
  | [] => []
  | x :: l => let rest := once l in if existsb (String.eqb x) rest then rest else x :: rest
  end.

Definition alias_forms (p : program) : list string := once (flat_map (fun a => of_type (snd a)) (prg_aliases p)).

(* What `keep` refuses, a function or a class by its qualified name, is not
   counted: a probe whose outcome the semantics does not have shows nothing. *)
Definition forms (keep : string -> bool) (p : program) : list string :=
  once (flat_map (fun f => if keep (fn_name f) then once (of_function f) else []) (prg_functions p) ++
        flat_map (fun c => if keep (cls_name c) then once (of_class c) else []) (prg_classes p) ++
        flat_map (fun v => if keep (var_name v) then (of_type (var_type v) ++ of_init (var_init v))%list else []) (prg_variables p) ++
        flat_map (fun e => if keep (enum_name e) then ("enum" :: of_type (enum_underlying e))%list else []) (prg_enums p)).

Definition probe_forms (excluded : list string) (p : program) : list string :=
  forms (fun n => String.prefix "probe::" n && negb (existsb (String.eqb n) excluded)) p ++ alias_forms p.
(* The classes the semantics has as containers are never interpreted, so their
   bodies are not part of what it has to give a meaning to; they are the
   residual dependency `library-primitives`. A call of a member the program
   declares itself is a call of its function and no form of its own, unless
   the library has a member of that name. *)
Definition within (c n : string) : bool := String.eqb c n || String.prefix (c ++ "::") n.
Definition interpreted (n : string) : bool :=
  negb (String.prefix "probe::" n) && negb (existsb (fun c => within c n) container_classes).
Definition own_members (p : program) : list string :=
  flat_map (fun f => if interpreted (fn_name f) && negb (String.eqb (fn_class f) "")
    then ["member " ++ substring (String.length (fn_class f) + 2) (String.length (fn_name f)) (fn_name f)] else []) (prg_functions p).
Definition library_members : list string :=
  map (fun m => "member " ++ m) (["find"; "erase"; "emplace"; "try_emplace"] ++ map fst library_methods)%list.
Definition kernel_forms (p : program) : list string :=
  let own := own_members p in
  once (filter (fun x => negb (existsb (String.eqb x) own) || existsb (String.eqb x) library_members)
    (forms interpreted p ++ alias_forms p)).

Definition missing (used covered : list string) : list string :=
  filter (fun x => negb (existsb (String.eqb x) covered)) used.
Definition same_set (a b : list string) : bool :=
  match missing a b, missing b a with [], [] => true | _, _ => false end.

Theorem missing_sound : forall used covered x, In x used -> In x covered \/ In x (missing used covered).
Proof.
  intros used covered x H. destruct (existsb (String.eqb x) covered) eqn:E.
  - left. apply existsb_exists in E. destruct E as [y [Hy Ey]]. apply String.eqb_eq in Ey. now subst.
  - right. apply filter_In. now rewrite E.
Qed.
