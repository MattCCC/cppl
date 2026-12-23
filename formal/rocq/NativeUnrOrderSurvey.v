(* Which groups of the kernel are taken in every order, by computation over the
   captured text. A group is counted if it is not braced, two of its operands
   have to do with one another and one is moved from: the groups
   NativeUnrLibrary.operands arranges where at most one operand does not rest,
   and runs as written otherwise. An operand is counted as working by its form:
   NativeUnrSource.resting needs a literal, this, a name, a member that is no
   reference, such a name given up, or a braced value of one value; a name is
   taken for an object, and the braced value is decided by resting itself with
   no local name in scope. The operands of an operator always work.

   as_written is the list this leaves to the order of the text; it is what is
   open of the row evaluation-order for the operands of a group. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine NativeCxxSemantics
  NativeCxxOperands NativeKernelProgram.
From CppL Require NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.

(* An expression as it is shown in the list: literals as #, a braced value as
   T{...} whatever its type. *)
Definition commas := String.concat ", ".
Fixpoint se (e : expr) : string :=
  match e with
  | EInt _ _ => "#" | EBool _ => "#b" | EStr _ => "#s" | EChr _ => "#c" | ENull => "null" | EThis => "this"
  | EId x _ => x
  | EMember a f => se a ++ "." ++ f
  | EArrow a f => se a ++ "->" ++ f
  | EIndex a b => se a ++ "[" ++ se b ++ "]"
  | EList es => "{" ++ commas (map se es) ++ "}"
  | EBraced _ es => "T{" ++ commas (map se es) ++ "}"
  | EUn UDeref a => "*" ++ se a
  | EUn UAddr a => "&" ++ se a
  | EUn _ a => "op(" ++ se a ++ ")"
  | EBin _ a b => "(" ++ se a ++ " op " ++ se b ++ ")"
  | EAssign a b => se a ++ " = " ++ se b
  | EOpAssign _ a b => se a ++ " op= " ++ se b
  | ECond c a b => "(" ++ se c ++ " ? " ++ se a ++ " : " ++ se b ++ ")"
  | ECast _ a => "cast(" ++ se a ++ ")"
  | ECall (EFunction i) es =>
      (match nth_error kernel_functions (pred (Pos.to_nat i)) with Some (_, f) => fn_name f | None => "fn?" end) ++ "(" ++ commas (map se es) ++ ")"
  | ECall (EMethod a _ _ i) es =>
      se a ++ "." ++ (match nth_error kernel_functions (pred (Pos.to_nat i)) with Some (_, f) => fn_name f | None => "fn?" end) ++ "(" ++ commas (map se es) ++ ")"
  | ECall f es => se f ++ "(" ++ commas (map se es) ++ ")"
  | EExpand a => se a ++ "..."
  | ELambda _ _ _ _ => "lambda"
  | EFunction i => "fn"
  | EMethod a _ _ _ => se a ++ ".m"
  end.

(* A braced value of one value, as the machine decides it where no local name
   hides the element. *)
Definition braced_rests (sc : scope) (e : expr) : bool :=
  match NativeUnrSource.resting kernel_names kernel_global kernel_layout kernel_tables sc [] e with Some _ => true | None => false end.
(* The form of an operand that may rest. *)
Fixpoint may_rest (sc : scope) (e : expr) : bool :=
  match e with
  | EInt _ _ | EBool _ | EChr _ | ENull | EThis => true
  | EId x _ => negb (String.eqb x "std::is_same_v") && negb (member_of x (reference_fields kernel_tables))
  | EMember a f => negb (member_of f (reference_fields kernel_tables)) && may_rest sc a
  | ECall (EId f []) [a] => gives_up f && may_rest sc a
  | EBraced _ [_] => braced_rests sc e
  | _ => false
  end.

(* The groups of a text. kind: 0 the arguments of a call, 1 a parenthesized
   initializer, 2 the operands of an operator, 3 a braced list. *)
Definition group (kind : nat) (what : string) (es : list expr) : list (nat * string * list expr) := [(kind, what, es)].
Fixpoint ge (e : expr) : list (nat * string * list expr) :=
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a => ge a
  | EIndex a b => ge a ++ ge b
  | EBin _ a b => group 2 "operator" [a; b] ++ ge a ++ ge b
  | EAssign a b => ge a ++ ge b
  | EOpAssign _ a b => ge a ++ ge b
  | ECall f es => group 0 (se (ECall f [])) es ++ ge f ++ flat_map ge es
  | EMethod a _ _ _ => ge a
  | EBraced _ es => group 3 "braced" es ++ flat_map ge es
  | EList es => flat_map ge es
  | ECond c a b => ge c ++ ge a ++ ge b
  | ELambda _ _ _ b => gs b
  | _ => []
  end%list
with gs (s : stmt) : list (nat * string * list expr) :=
  match s with
  | SSeq a b => gs a ++ gs b
  | SBlock a => gs a
  | SExpr e => ge e
  | SDecl _ _ i => gi i
  | SBind _ _ e => ge e
  | SReturn (Some e) => ge e
  | SReturnList es => flat_map ge es
  | SIf _ f c a b => gs f ++ gc c ++ gs a ++ gs b
  | SWhile c a => gc c ++ gs a
  | SFor f c e a => gs f ++ ge c ++ ge e ++ gs a
  | SForRange _ _ e a => ge e ++ gs a
  | SSwitch e grs => ge e ++ flat_map (fun g => gs (snd g)) grs
  | SThrow (Some e) => ge e
  | STry a hs => gs a ++ flat_map (fun h => gs (snd h)) hs
  | _ => []
  end%list
with gi (i : init) : list (nat * string * list expr) :=
  match i with
  | INone => [] | IEq e => ge e
  | IParen es => group 1 "paren" es ++ flat_map ge es
  | IBrace es => group 3 "brace" es ++ flat_map ge es
  end%list
with gc (c : condition) : list (nat * string * list expr) :=
  match c with CExpr e => ge e | CDecl _ _ e => ge e end.

Definition concerned_of (es : list expr) : nat :=
  List.length (filter (fun e => match role_of e with Constant => false | _ => true end) es).
Definition moved_of (es : list expr) : nat := List.length (flat_map moved_names es).
Definition working_of (sc : scope) (kind : nat) (es : list expr) : nat :=
  match kind with 2 => List.length es | _ => List.length (filter (fun e => negb (may_rest sc e)) es) end.
Definition wanted (g : nat * string * list expr) : bool :=
  match g with (k, _, es) => negb (Nat.eqb k 3) && Nat.leb 2 (concerned_of es) && Nat.leb 1 (moved_of es) end.
Definition shown (sc : scope) (g : nat * string * list expr) : string :=
  match g with (k, w, es) => w ++ " <= " ++ String.concat " ; " (map (fun e => (if may_rest sc e then "r:" else "W:") ++ se e) es) end.
(* The functions the machine runs from their text. *)
Definition from_text : list (positive * func) := filter (fun f => negb (at_heap_level (snd f))) kernel_functions.
Definition of_function (f : positive * func) : list (nat * string * list expr) :=
  filter wanted (match fn_body (snd f) with Some b => gs b | None => [] end ++ flat_map (fun i => gi (snd i)) (fn_inits (snd f)))%list.
Definition all_groups : list (positive * func * (nat * string * list expr)) :=
  flat_map (fun f => map (fun g => (fst f, snd f, g)) (of_function f)) from_text.
Definition works (x : positive * func * (nat * string * list expr)) : nat :=
  match x with (_, f, (k, _, es)) => working_of (scope_of f) k es end.
(* The number of the function, its name, the operands that work, and the group
   with r: before an operand that rests and W: before one that works. *)
Definition line (x : positive * func * (nat * string * list expr)) : positive * string * nat * string :=
  match x with (i, f, g) => (i, fn_name f, works x, shown (scope_of f) g) end.

(* The functions run from their text, the groups among them with a moved
   operand, those with at most one working operand and those with more. *)
Theorem counted :
  (List.length from_text, List.length all_groups, List.length (filter (fun x => Nat.leb (works x) 1) all_groups),
   List.length (filter (fun x => Nat.leb 2 (works x)) all_groups)) = (457, 81, 65, 16).
Proof. vm_compute. reflexivity. Qed.

(* No operator has a moved operand beside one it has to do with. *)
Theorem no_operator : filter (fun x => match x with (_, _, (k, _, _)) => Nat.eqb k 2 end) all_groups = [].
Proof. vm_compute. reflexivity. Qed.

(* The groups that run as written. *)
Theorem as_written : map line (filter (fun x => Nat.leb 2 (works x)) all_groups) =
  [(295%positive, "Reader::read", 2, "this.Reader::sum() <= W:std::move(*lhs) ; W:*rhs ; r:T{#}");
   (295%positive, "Reader::read", 3, "this.Reader::sum() <= W:std::move(*lhs) ; W:*rhs ; W:minus_one(type_)");
   (313%positive, "normalize_primitive", 3, "reader.Reader::sum() <= W:std::move(*lhs) ; W:*rhs ; W:minus_one(type)");
   (313%positive, "normalize_primitive", 2, "less() <= r:type ; W:std::move(operands[#]) ; W:std::move(operands[#])");
   (313%positive, "normalize_primitive", 2, "less() <= r:type ; W:std::move(operands[#]) ; W:std::move(operands[#])");
   (313%positive, "normalize_primitive", 2, "less() <= r:type ; W:std::move(operands[#]) ; W:std::move(operands[#])");
   (313%positive, "normalize_primitive", 2, "less() <= r:type ; W:std::move(operands[#]) ; W:std::move(operands[#])");
   (337%positive, "f1", 2, "Term::float_primitive() <= r:op ; W:Type::floating(f) ; W:{std::move(a)}");
   (338%positive, "f2", 2, "Term::float_primitive() <= r:op ; W:Type::floating(f) ; W:{std::move(a), std::move(b)}");
   (418%positive, "all2", 2, "Proposition::for_all() <= W:T{t} ; W:Proposition::for_all(T{t}, std::move(p))");
   (419%positive, "all3", 2, "Proposition::for_all() <= W:T{t} ; W:all2(t, std::move(p))");
   (470%positive, "strip_natural_guard", 2, "Proposition::for_all() <= W:all->binder ; W:std::move(*rest)");
   (470%positive, "strip_natural_guard", 2, "Proposition::implication() <= W:*implication->premise ; W:std::move(*rest)");
   (473%positive, "induction_step", 2,
    "Proposition::for_all() <= W:T{binder} ; W:Proposition::implication(std::move(range), Proposition::implication(body, std::move(next)))");
   (478%positive, "shift", 2, "Term::primitive() <= W:primitive->op ; W:primitive->type ; r:std::move(arguments)");
   (480%positive, "instantiate", 2, "Term::primitive() <= W:primitive->op ; W:primitive->type ; r:std::move(arguments)")].
Proof. vm_compute. reflexivity. Qed.
