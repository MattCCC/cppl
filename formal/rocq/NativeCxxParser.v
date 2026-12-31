(* A recursive-descent parser for the kernel's C++ subset, from tokens to the
   tree of NativeCxxSyntax. Its only job is to say what the pinned bytes
   declare. It refuses, with a message and the remaining tokens, every form
   it does not know, so a construct can never be skipped silently; the three
   forms it does pass over without a tree are attributes, access labels and
   friend class declarations, and a static_assert leaves a marker. *)
From Stdlib Require Import ZArith List String Ascii Bool.
From CppL Require Import NativeCxxSyntax NativeCxxLexer.
Import ListNotations.
Local Open Scope string_scope.

Definition tokens := list token.
Inductive parsed (A : Type) : Type :=
| POk : A -> tokens -> parsed A
| PErr : string -> tokens -> parsed A.
Arguments POk {A} _ _.
Arguments PErr {A} _ _.

Definition parser A := tokens -> parsed A.
Definition ret {A} (a : A) : parser A := POk a.
Definition fail {A} (m : string) : parser A := fun ts => PErr m (firstn 12 ts).
Definition andThen {A B} (p : parser A) (f : A -> parser B) : parser B := fun ts =>
  match p ts with POk a rest => f a rest | PErr m e => PErr m e end.
Notation "x <-- p ;; q" := (andThen p (fun x => q)) (at level 61, p at next level, right associativity).
Notation "p >> q" := (andThen p (fun _ => q)) (at level 61, right associativity).

Definition is_punct (p : string) (ts : tokens) : bool :=
  match ts with TP q :: _ => String.eqb p q | _ => false end.
Definition is_word (w : string) (ts : tokens) : bool :=
  match ts with TId v :: _ => String.eqb w v | _ => false end.
Definition expect (p : string) : parser unit := fun ts =>
  if is_punct p ts then POk tt (tl ts) else fail ("expected " ++ p) ts.
(* If the next token is p, consume it. *)
Definition accept (p : string) : parser bool := fun ts =>
  if is_punct p ts then POk true (tl ts) else POk false ts.
Definition accept_word (w : string) : parser bool := fun ts =>
  if is_word w ts then POk true (tl ts) else POk false ts.
Definition when_punct {A} (p : string) (yes no : parser A) : parser A := fun ts =>
  if is_punct p ts then yes (tl ts) else no ts.
Definition when_word {A} (w : string) (yes no : parser A) : parser A := fun ts =>
  if is_word w ts then yes (tl ts) else no ts.
(* Dispatch on the leading word, which is consumed. *)
Fixpoint on_word {A} (table : list (string * parser A)) (otherwise : parser A) : parser A :=
  match table with
  | [] => otherwise
  | (w, p) :: table => when_word w p (on_word table otherwise)
  end.
Definition identifier : parser string := fun ts =>
  match ts with TId w :: rest => POk w rest | _ => fail "expected an identifier" ts end.

Fixpoint member_of (w : string) (l : list string) : bool :=
  match l with [] => false | x :: l => String.eqb w x || member_of w l end.

(* A `<` after one of these names opens template arguments. *)
Definition template_names : list string :=
  ["std::get_if"; "Box"; "std::expected"; "std::vector"; "std::optional"; "std::is_same_v";
   "std::get"; "std::span"; "std::holds_alternative"; "std::pair"; "std::numeric_limits";
   "std::forward"; "std::unexpected"; "std::is_nothrow_destructible_v"; "std::decay_t";
   "FrameBuffer"; "detail::FrameBuffer"; "detail::OrderedTable"; "OrderedTable"; "std::variant";
   "std::make_unique"; "std::is_nothrow_move_constructible_v"; "std::unique_ptr";
   "std::shared_ptr"; "std::max"; "std::map"; "std::make_shared"; "std::less"; "std::array";
   "std::allocator"; "std::allocator_traits"; "sizeof"].

(* Fundamental types are written as sequences of these words. *)
Definition fundamental_words : list string :=
  ["unsigned"; "signed"; "int"; "char"; "long"; "short"; "bool"; "void"; "__int128"; "double"; "float"].

Definition keywords : list string :=
  ["return"; "if"; "else"; "while"; "for"; "switch"; "case"; "default"; "break"; "continue";
   "throw"; "try"; "catch"; "using"; "static_assert"; "operator"; "const"; "constexpr"; "static";
   "template"; "struct"; "class"; "enum"; "namespace"; "this"; "nullptr"; "true"; "false";
   "noexcept"; "static_cast"; "goto"; "do"; "new"; "delete"; "mutable"; "virtual"].

Fixpoint take_fundamental (ts : tokens) : list string * tokens :=
  match ts with
  | TId w :: rest =>
      if member_of w fundamental_words
      then let (a, b) := take_fundamental rest in (w :: a, b) else ([], ts)
  | _ => ([], ts)
  end.

(* a::b::c. The tail of a name continues only when an identifier follows `::`. *)
Fixpoint take_qualified (acc : string) (ts : tokens) : string * tokens :=
  match ts with
  | TP p :: ((TId w :: rest) as after) =>
      if String.eqb p "::" && negb (String.eqb w "operator")
      then take_qualified (acc ++ "::" ++ w) rest else (acc, ts)
  | _ => (acc, ts)
  end.
Definition qualified : parser string := fun ts =>
  match ts with
  | TId w :: rest => let (n, r) := take_qualified w rest in POk n r
  | _ => fail "expected a name" ts
  end.

(* Balanced skipping, for attributes, noexcept operands and static_assert. *)
Fixpoint skip_balanced (depth : nat) (ts : tokens) : parsed unit :=
  match ts with
  | [] => PErr "unbalanced" []
  | TP p :: rest =>
      if member_of p ["("; "["; "{"] then skip_balanced (S depth) rest
      else if member_of p [")"; "]"; "}"] then
        match depth with
        | O => PErr "unbalanced" ts
        | S O => POk tt rest
        | S d => skip_balanced d rest
        end
      else skip_balanced depth rest
  | _ :: rest => skip_balanced depth rest
  end.

Fixpoint skip_attributes (n : nat) (ts : tokens) : parsed unit :=
  match n, ts with
  | S n, TP a :: TP b :: _ =>
      if String.eqb a "[" && String.eqb b "["
      then match skip_balanced 0 ts with POk _ r => skip_attributes n r | PErr m e => PErr m e end
      else POk tt ts
  | _, _ => POk tt ts
  end.

Fixpoint type_suffix (n : nat) (t : cty) (ts : tokens) : parsed cty :=
  match n with
  | O => fail "fuel: type suffix" ts
  | S n =>
      if is_punct "*" ts then type_suffix n (TyPtr t) (tl ts)
      else if is_punct "&" ts then type_suffix n (TyRef t) (tl ts)
      else if is_punct "&&" ts then type_suffix n (TyRRef t) (tl ts)
      else if is_punct "..." ts then type_suffix n (TyPack t) (tl ts)
      else if is_word "const" ts then type_suffix n (TyConst t) (tl ts)
      else POk t ts
  end.

(* The closing `>` of template arguments; `>>` closes two lists. *)
Definition close_angle : parser unit := fun ts =>
  match ts with
  | TP p :: rest =>
      if String.eqb p ">" then POk tt rest
      else if String.eqb p ">>" then POk tt (TP ">" :: rest)
      else fail "expected >" ts
  | _ => fail "expected >" ts
  end.

Fixpoint p_type (n : nat) : parser cty :=
  match n with
  | O => fail "fuel: type"
  | S n => fun ts => (constant <-- accept_word "const" ;;
      base <-- on_word
        [("auto", ret TyAuto);
         ("decltype", expect "(" >> name <-- qualified ;; expect ")" >> ret (TyDecl name))] (fun ts =>
        match ts with
        | TNum v _ :: rest => POk (TyNum v) rest
        | _ =>
            match take_fundamental ts with
            | (w :: ws, rest) => POk (TyName (String.concat " " (w :: ws)) []) rest
            | ([], _) =>
                (name <-- qualified ;;
                 if member_of name keywords then fail "a keyword is not a type"
                 else if member_of name template_names then
                   when_punct "<"
                     (args <-- p_type_args n ;;
                      fun ts => let (full, rest) := take_qualified name ts in POk (TyName full args) rest)
                     (ret (TyName name []))
                 else ret (TyName name [])) ts
            end
        end) ;;
      type_suffix n (if constant then TyConst base else base)) ts
  end
with p_type_args (n : nat) : parser (list cty) :=
  match n with
  | O => fail "fuel: type arguments"
  | S n => fun ts => (t <-- p_type n ;;
      when_punct "," (ts <-- p_type_args n ;; ret (t :: ts)) (close_angle >> ret [t])) ts
  end.

Definition binary_table : list (string * (nat * binop)) :=
  [("||", (1, BLogOr)); ("&&", (2, BLogAnd)); ("|", (3, BOr)); ("^", (4, BXor)); ("&", (5, BAnd));
   ("==", (6, BEq)); ("!=", (6, BNe)); ("<", (7, BLt)); (">", (7, BGt)); ("<=", (7, BLe)); (">=", (7, BGe));
   ("<=>", (8, BSpaceship)); ("<<", (9, BShl)); (">>", (9, BShr)); ("+", (10, BAdd)); ("-", (10, BSub));
   ("*", (11, BMul)); ("/", (11, BDiv)); ("%", (11, BRem))]%nat.
Definition assign_table : list (string * binop) :=
  [("+=", BAdd); ("-=", BSub); ("*=", BMul); ("/=", BDiv); ("%=", BRem); ("&=", BAnd); ("|=", BOr);
   ("^=", BXor); ("<<=", BShl); (">>=", BShr)].
Definition unary_table : list (string * unop) :=
  [("!", UNot); ("-", UNeg); ("~", UCompl); ("*", UDeref); ("&", UAddr); ("++", UPreInc); ("--", UPreDec)].

Fixpoint assoc {A} (k : string) (l : list (string * A)) : option A :=
  match l with [] => None | (x, a) :: l => if String.eqb k x then Some a else assoc k l end.
Definition punct_in {A} (table : list (string * A)) (ts : tokens) : option (A * tokens) :=
  match ts with TP p :: rest => option_map (fun a => (a, rest)) (assoc p table) | _ => None end.

Fixpoint names_until_close (n : nat) : parser (list string) :=
  match n with
  | O => fail "fuel: names"
  | S n => fun ts => (x <-- identifier ;;
      when_punct "," (xs <-- names_until_close n ;; ret (x :: xs)) (expect "]" >> ret [x])) ts
  end.

Fixpoint captures (n : nat) : parser (list capture) :=
  match n with
  | O => fail "fuel: captures"
  | S n => fun ts => (let more c := when_punct "," (cs <-- captures n ;; ret (c :: cs)) (expect "]" >> ret [c]) in
      when_punct "]" (ret [])
        (when_word "this" (more CapThis)
           (expect "&" >> fun ts =>
              match ts with
              | TId x :: rest => more (CapRef x) rest
              | _ => more CapAllRef ts
              end))) ts
  end.

Fixpoint p_params (n : nat) (p_default : parser expr) : parser (list param * list (option expr)) :=
  match n with
  | O => fail "fuel: parameters"
  | S n => fun ts => (skip_attributes n >>
      t <-- p_type n ;;
      name <-- (fun ts => match ts with TId x :: rest => POk x rest | _ => POk "" ts end) ;;
      d <-- when_punct "=" (e <-- p_default ;; ret (Some e)) (ret None) ;;
      when_punct ","
        (rest <-- p_params n p_default ;; ret (Param t name :: fst rest, d :: snd rest))
        (expect ")" >> ret ([Param t name], [d]))) ts
  end.
Definition params (n : nat) (p_default : parser expr) : parser (list param * list (option expr)) :=
  when_punct ")" (ret ([], [])) (p_params n p_default).

Fixpoint seq_of (l : list stmt) : stmt :=
  match l with [] => SSkip | [s] => s | s :: l => SSeq s (seq_of l) end.

(* [dcl.constexpr]: an object declared constexpr is const. *)
Fixpoint constant_declaration (s : stmt) : stmt :=
  match s with
  | SDecl (TyConst t) x i => SDecl (TyConst t) x i
  | SDecl t x i => SDecl (if match t with TyRef _ | TyRRef _ => true | _ => false end then t else TyConst t) x i
  | SSeq a b => SSeq (constant_declaration a) (constant_declaration b)
  | _ => s
  end.
(* A declarator in statement position: a type followed by a name that an
   initializer or the end follows, or by a structured binding. *)
Definition starts_declaration (n : nat) (ts : tokens) : bool :=
  match p_type n ts with
  | POk _ (TId x :: TP p :: _) => negb (member_of x keywords) && member_of p ["="; "{"; "("; ";"; ":"]
  | POk (TyName _ _) (TP "[" :: _) => false
  | POk (TyPtr _) (TP "[" :: _) => false
  | POk _ (TP "[" :: TId _ :: TP p :: _) => member_of p [","; "]"]
  | _ => false
  end.
(* In a condition only an `=` can follow the declared name. *)
Definition starts_condition_declaration (n : nat) (ts : tokens) : bool :=
  match p_type n ts with
  | POk _ (TId x :: TP p :: _) => negb (member_of x keywords) && String.eqb p "="
  | _ => false
  end.

(* Every body waits for its tokens: an unapplied `p_list n` would otherwise
   unfold through all of its fuel before the first token is looked at. *)
Fixpoint p_expr (n : nat) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: expression"
  | S n => fun ts => (c <-- p_binary n 1 ;;
      when_punct "?"
        (a <-- p_expr n ;; expect ":" >> b <-- p_expr n ;; ret (ECond c a b))
        (when_punct "=" (e <-- p_initializer n ;; ret (EAssign c e))
           (fun ts => match punct_in assign_table ts with
                      | Some (op, rest) => (e <-- p_expr n ;; ret (EOpAssign op c e)) rest
                      | None => POk c ts
                      end))) ts
  end
with p_initializer (n : nat) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: initializer"
  | S n => fun ts => (when_punct "{" (es <-- p_list n "}" ;; ret (EList es)) (p_expr n)) ts
  end
with p_binary (n : nat) (least : nat) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: binary"
  | S n => fun ts => (l <-- p_unary n ;; p_binary_rest n least l) ts
  end
with p_binary_rest (n : nat) (least : nat) (l : expr) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: operators"
  | S n => fun ts =>
      match punct_in binary_table ts with
      | Some ((level, op), rest) =>
          if (least <=? level)%nat
          then (r <-- p_binary n (S level) ;; p_binary_rest n least (EBin op l r)) rest
          else POk l ts
      | None => POk l ts
      end
  end
with p_unary (n : nat) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: unary"
  | S n => fun ts =>
      match punct_in unary_table ts with
      | Some (op, rest) => (e <-- p_unary n ;; ret (EUn op e)) rest
      | None => (e <-- p_primary n ;; p_postfix n e) ts
      end
  end
with p_postfix (n : nat) (e : expr) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: postfix"
  | S n => fun ts => (when_punct "(" (args <-- p_list n ")" ;; p_postfix n (ECall e args))
      (when_punct "[" (i <-- p_expr n ;; expect "]" >> p_postfix n (EIndex e i))
      (when_punct "." (f <-- identifier ;; p_postfix n (EMember e f))
      (when_punct "->" (f <-- identifier ;; p_postfix n (EArrow e f))
      (when_punct "..." (ret (EExpand e))
        (ret e)))))) ts
  end
with p_list (n : nat) (close : string) {struct n} : parser (list expr) :=
  match n with
  | O => fail "fuel: arguments"
  | S n => fun ts => (when_punct close (ret []) (p_items n close)) ts
  end
with p_items (n : nat) (close : string) {struct n} : parser (list expr) :=
  match n with
  | O => fail "fuel: arguments"
  | S n => fun ts => (e <-- p_initializer n ;;
      when_punct ","
        (when_punct close (ret [e]) (es <-- p_items n close ;; ret (e :: es)))
        (expect close >> ret [e])) ts
  end
with p_primary (n : nat) {struct n} : parser expr :=
  match n with
  | O => fail "fuel: primary"
  | S n => fun ts => (when_punct "(" (e <-- p_expr n ;; expect ")" >> ret e)
      (when_punct "["
          (caps <-- captures n ;;
           expect "(" >>
           ps <-- params n (p_initializer n) ;;
           r <-- when_punct "->" (t <-- p_type n ;; ret (Some t)) (ret None) ;;
           expect "{" >>
           body <-- p_stmts n ;;
           ret (ELambda caps (fst ps) r body))
      (on_word
        [("true", ret (EBool true)); ("false", ret (EBool false)); ("nullptr", ret ENull); ("this", ret EThis);
         ("static_cast", expect "<" >> t <-- p_type n ;; close_angle >> expect "(" >> e <-- p_expr n ;; expect ")" >>
                         ret (ECast t e));
         ("sizeof", expect "(" >> t <-- p_type n ;; expect ")" >> ret (EId "sizeof" [t]))]
      (fun ts => match ts with
      | TNum v s :: rest => POk (EInt v s) rest
      | TStr s :: rest => POk (EStr s) rest
      | TChr c :: rest => POk (EChr c) rest
      | TId w :: _ =>
          if member_of w keywords then fail "a keyword is not an expression" ts
          else (name <-- qualified ;;
                args <-- (if member_of name template_names
                          then when_punct "<" (p_type_args n) (ret []) else ret []) ;;
                full <-- (fun ts => let (f, rest) := take_qualified name ts in POk f rest) ;;
                when_punct "{"
                  (es <-- p_list n "}" ;; ret (EBraced (TyName full args) es))
                  (ret (EId full args))) ts
      | _ => fail "expected an expression" ts
      end)))) ts
  end
(* Statements up to and including the closing brace. *)
with p_stmts (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: statements"
  | S n => fun ts => (when_punct "}" (ret SSkip)
             (s <-- p_stmt n ;; rest <-- p_stmts n ;;
              ret (match rest with SSkip => s | _ => SSeq s rest end))) ts
  end
with p_block (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: block"
  | S n => fun ts => (expect "{" >> s <-- p_stmts n ;; ret (SBlock s)) ts
  end
with p_init (n : nat) {struct n} : parser init :=
  match n with
  | O => fail "fuel: declarator"
  | S n => fun ts => (when_punct "=" (e <-- p_initializer n ;; ret (IEq e))
      (when_punct "{" (es <-- p_list n "}" ;; ret (IBrace es))
      (when_punct "(" (es <-- p_list n ")" ;; ret (IParen es))
        (ret INone)))) ts
  end
with p_declaration (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: declaration"
  | S n => fun ts => (t <-- p_type n ;;
      when_punct "["
        (xs <-- names_until_close n ;; expect "=" >> e <-- p_expr n ;; ret (SBind t xs e))
        (p_declarators n t)) ts
  end
with p_declarators (n : nat) (t : cty) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: declarators"
  | S n => fun ts => (x <-- identifier ;; i <-- p_init n ;;
      when_punct "," (rest <-- p_declarators n t ;; ret (SSeq (SDecl t x i) rest)) (ret (SDecl t x i))) ts
  end
with p_condition (n : nat) {struct n} : parser condition :=
  match n with
  | O => fail "fuel: condition"
  | S n => fun ts =>
      if starts_condition_declaration n ts
      then (t <-- p_type n ;; x <-- identifier ;; expect "=" >> e <-- p_expr n ;; ret (CDecl t x e)) ts
      else (e <-- p_expr n ;; ret (CExpr e)) ts
  end
with p_if (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: if"
  | S n => fun ts => (constant <-- accept_word "constexpr" ;;
      expect "(" >>
      c <-- p_condition n ;;
      head <-- when_punct ";"
        (c' <-- p_condition n ;;
         match c with
         | CDecl t x e => ret (SDecl t x (IEq e), c')
         | CExpr _ => fail "an initializer declares"
         end)
        (ret (SSkip, c)) ;;
      expect ")" >>
      a <-- p_stmt n ;;
      b <-- when_word "else" (p_stmt n) (ret SSkip) ;;
      ret (SIf constant (fst head) (snd head) a b)) ts
  end
with p_for (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: for"
  | S n => fun ts => (expect "(" >>
      t <-- p_type n ;;
      names <-- when_punct "[" (names_until_close n) (x <-- identifier ;; ret [x]) ;;
      when_punct ":"
        (e <-- p_initializer n ;; expect ")" >> s <-- p_stmt n ;; ret (SForRange t names e s))
        (i <-- p_init n ;; expect ";" >> c <-- p_expr n ;; expect ";" >> step <-- p_expr n ;; expect ")" >>
         s <-- p_stmt n ;;
         match names with
         | [x] => ret (SFor (SDecl t x i) c step s)
         | _ => fail "a loop counter is one name"
         end)) ts
  end
with p_labels (n : nat) {struct n} : parser (list label) :=
  match n with
  | O => fail "fuel: labels"
  | S n => fun ts => (when_word "case" (e <-- p_expr n ;; expect ":" >> ls <-- p_labels n ;; ret (LCase e :: ls))
      (when_word "default" (expect ":" >> ls <-- p_labels n ;; ret (LDefault :: ls))
        (ret []))) ts
  end
with p_group (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: case"
  | S n => fun ts =>
      if is_word "case" ts || is_word "default" ts || is_punct "}" ts then POk SSkip ts
      else (s <-- p_stmt n ;; rest <-- p_group n ;;
            ret (match rest with SSkip => s | _ => SSeq s rest end)) ts
  end
with p_cases (n : nat) {struct n} : parser (list (list label * stmt)) :=
  match n with
  | O => fail "fuel: cases"
  | S n => fun ts => (when_punct "}" (ret [])
        (ls <-- p_labels n ;;
         match ls with
         | [] => fail "expected a case"
         | _ => s <-- p_group n ;; rest <-- p_cases n ;; ret ((ls, s) :: rest)
         end)) ts
  end
with p_handlers (n : nat) {struct n} : parser (list (option cty * stmt)) :=
  match n with
  | O => fail "fuel: handlers"
  | S n => fun ts => (when_word "catch"
        (expect "(" >>
         t <-- when_punct "..." (ret None) (t <-- p_type n ;; ret (Some t)) ;;
         expect ")" >> s <-- p_block n ;; rest <-- p_handlers n ;; ret ((t, s) :: rest))
        (ret [])) ts
  end
with p_stmt (n : nat) {struct n} : parser stmt :=
  match n with
  | O => fail "fuel: statement"
  | S n => fun ts => (skip_attributes n >>
      when_punct ";" (ret SSkip)
      (on_word
        [("if", p_if n);
         ("while", expect "(" >> c <-- p_condition n ;; expect ")" >> s <-- p_stmt n ;; ret (SWhile c s));
         ("for", p_for n);
         ("switch", expect "(" >> e <-- p_expr n ;; expect ")" >> expect "{" >> cs <-- p_cases n ;;
                    ret (SSwitch e cs));
         ("return", when_punct ";" (ret (SReturn None))
                    (when_punct "{" (es <-- p_list n "}" ;; expect ";" >> ret (SReturnList es))
                      (e <-- p_expr n ;; expect ";" >> ret (SReturn (Some e)))));
         ("break", expect ";" >> ret SBreak);
         ("continue", expect ";" >> ret SContinue);
         ("throw", when_punct ";" (ret (SThrow None)) (e <-- p_expr n ;; expect ";" >> ret (SThrow (Some e))));
         ("try", s <-- p_block n ;; hs <-- p_handlers n ;; ret (STry s hs));
         ("using", x <-- identifier ;; expect "=" >> t <-- p_type n ;; expect ";" >> ret (SUsing x t));
         ("static_assert", skip_balanced 0 >> expect ";" >> ret SStaticAssert);
         ("constexpr", s <-- p_declaration n ;; expect ";" >> ret (constant_declaration s))]
        (fun ts =>
          if is_punct "{" ts then p_block n ts
          else if starts_declaration n ts then (s <-- p_declaration n ;; expect ";" >> ret s) ts
          else (e <-- p_expr n ;; expect ";" >> ret (SExpr e)) ts))
) ts
  end.

(* Declarations. *)
(* Where a declaration stands. *)
Record nesting := Nesting {
  cx_prefix : string;             (* "detail::", "" *)
  cx_file : string;
  cx_internal : bool;             (* inside an unnamed namespace *)
  cx_class : string;              (* the enclosing class, qualified *)
  cx_template : list string
}.

Record specifiers := Specs { sp_static : bool; sp_friend : bool }.
Fixpoint p_specifiers (n : nat) (s : specifiers) : parser specifiers :=
  match n with
  | O => fail "fuel: specifiers"
  | S n => fun ts => (skip_attributes n >>
      when_word "static" (p_specifiers n (Specs true (sp_friend s)))
      (when_word "friend" (p_specifiers n (Specs (sp_static s) true))
      (when_word "inline" (p_specifiers n s)
      (when_word "constexpr" (p_specifiers n s)
      (when_word "explicit" (p_specifiers n s)
      (when_word "__extension__" (p_specifiers n s)
        (ret s))))))) ts
  end.

Fixpoint p_template_params (n : nat) : parser (list string) :=
  match n with
  | O => fail "fuel: template parameters"
  | S n => fun ts => (class_key <-- accept_word "class" ;;
      (if class_key then ret true else accept_word "typename") >>
      accept "..." >>
      x <-- identifier ;;
      when_punct "=" (p_type n >> ret tt) (ret tt) >>
      when_punct "," (xs <-- p_template_params n ;; ret (x :: xs)) (close_angle >> ret [x])) ts
  end.
Fixpoint p_templates (n : nat) (acc : list string) : parser (list string) :=
  match n with
  | O => fail "fuel: template"
  | S n => fun ts => (when_word "template"
             (expect "<" >> xs <-- p_template_params n ;; p_templates n (acc ++ xs))
             (ret acc)) ts
  end.

Fixpoint p_inits (n : nat) : parser (list (string * init)) :=
  match n with
  | O => fail "fuel: member initializers"
  | S n => fun ts => (x <-- identifier ;;
      i <-- when_punct "(" (es <-- p_list n ")" ;; ret (IParen es))
              (expect "{" >> es <-- p_list n "}" ;; ret (IBrace es)) ;;
      when_punct "," (xs <-- p_inits n ;; ret ((x, i) :: xs)) (ret [(x, i)])) ts
  end.

(* The part of a function after its parameter list. *)
Record tail := Tail {
  tl_const : bool; tl_noexcept : bool; tl_inits : list (string * init); tl_body : option stmt;
  tl_defaulted : bool
}.
Definition p_tail (n : nat) : parser tail :=
  constant <-- accept_word "const" ;;
  quiet <-- when_word "noexcept" (when_punct "(" (fail "conditional noexcept") (ret true)) (ret false) ;;
  inits <-- when_punct ":" (p_inits n) (ret []) ;;
  when_punct ";" (ret (Tail constant quiet inits None false))
  (when_punct "="
     (w <-- identifier ;; expect ";" >>
      if member_of w ["default"; "delete"]
      then ret (Tail constant quiet inits None (String.eqb w "default"))
      else fail "expected default or delete")
     (when_word "try"
        (s <-- p_block n ;; hs <-- p_handlers n ;; ret (Tail constant quiet inits (Some (STry s hs)) false))
        (s <-- p_block n ;; ret (Tail constant quiet inits (Some s) false)))).

(* operator followed by its symbol. *)
Definition p_operator_symbol : parser string := fun ts =>
  match ts with
  | TP "(" :: TP ")" :: rest => POk "()" rest
  | TP "[" :: TP "]" :: rest => POk "[]" rest
  | TP p :: rest => POk p rest
  | _ => fail "expected an operator" ts
  end.

Fixpoint p_enum_items (n : nat) : parser (list string) :=
  match n with
  | O => fail "fuel: enumerators"
  | S n => fun ts => (when_punct "}" (ret [])
        (x <-- identifier ;; accept "," >> xs <-- p_enum_items n ;; ret (x :: xs))) ts
  end.

Definition class_qualified (cx : nesting) (name : string) : string :=
  if String.eqb (cx_class cx) "" then cx_prefix cx ++ name else cx_class cx ++ "::" ++ name.

Definition single_function f := Program [f] [] [] [] [].
Definition single_enum e := Program [] [] [e] [] [].
Definition single_alias a := Program [] [] [] [] [a].

(* `, b, c = e;` after the first declarator. *)
Fixpoint p_more_names (n : nat) : parser (list (string * init)) :=
  match n with
  | O => fail "fuel: declarators"
  | S n => fun ts => (when_punct ";" (ret [])
             (expect "," >> x <-- identifier ;; i <-- p_init n ;; xs <-- p_more_names n ;; ret ((x, i) :: xs))) ts
  end.

(* Fields and everything else a class declares. *)
Definition members := (list field * list field * bool * program)%type.
Definition no_members : members := ([], [], false, empty_program).
Definition join_members (a b : members) : members :=
  let '(f, s, e, p) := a in let '(f', s', e', p') := b in
  ((f ++ f')%list, (s ++ s')%list, e || e', append_program p p').
Definition only_program (p : program) : members := ([], [], false, p).

Fixpoint last_component (s : string) (acc : string) : string :=
  match s with
  | EmptyString => acc
  | String a r =>
      last_component r (if Ascii.eqb a ":" then "" else acc ++ String a "")
  end.

(* "Context::define" inside no class names a member of Context. *)
Fixpoint owner_of (s : string) : string :=
  match strip_prefix "::" s with
  | Some _ => ""
  | None => match s with String a r => String a (owner_of r) | EmptyString => "" end
  end.

Definition function_of (cx : nesting) (sp : specifiers) (templates : list string) (name : string)
    (ps : list param * list (option expr)) (r : cty) (t : tail) : func :=
  Func (class_qualified cx name) (cx_file cx) (cx_internal cx)
    (if sp_friend sp then "" else cx_class cx)
    (sp_static sp) (tl_const t) (tl_noexcept t) (cx_template cx ++ templates)%list
    (fst ps) (snd ps) r (tl_inits t) (tl_body t).

Fixpoint p_member (n : nat) (cx : nesting) : parser members :=
  match n with
  | O => fail "fuel: member"
  | S n => fun ts => (templates <-- p_templates n [] ;;
      sp <-- p_specifiers n (Specs false false) ;;
      let self := last_component (cx_class cx) "" in
      on_word
        [("static_assert", skip_balanced 0 >> expect ";" >> ret no_members);
         ("public", expect ":" >> ret no_members);
         ("private", expect ":" >> ret no_members);
         ("class", p_class n cx sp templates);
         ("struct", p_class n cx sp templates);
         ("using", x <-- qualified ;;
                   when_punct "=" (t <-- p_type n ;; expect ";" >>
                                   ret (only_program (single_alias (class_qualified cx x, t))))
                     (expect ";" >>
                      ret (only_program (single_alias (last_component x "", TyName x [])))));
         ("operator", t <-- p_type n ;; expect "(" >> expect ")" >> k <-- p_tail n ;;
                      ret (only_program (single_function (function_of cx sp templates
                        ("operator " ++ match t with TyName w _ => w | _ => "?" end) ([], []) t k))))]
      (when_punct "~"
        (identifier >> expect "(" >> expect ")" >> t <-- p_tail n ;;
         ret (match tl_body t with
              | Some _ => only_program (single_function
                  (function_of cx sp templates "~" ([], []) (TyName "void" []) t))
              | None => no_members
              end))
      (fun ts => if is_word self ts && is_punct "(" (tl ts) then
          (ps <-- params n (p_initializer n) ;; k <-- p_tail n ;;
           ret (only_program (single_function
             (function_of cx sp templates (if tl_defaulted k then "defaulted constructor" else "constructor")
                ps (TyName (cx_class cx) []) k)))) (tl (tl ts))
        else
          (t <-- p_type n ;;
           when_word "operator"
             (op <-- p_operator_symbol ;; expect "(" >> ps <-- params n (p_initializer n) ;; k <-- p_tail n ;;
              ret ([], [], tl_defaulted k && String.eqb op "==",
                   single_function (function_of cx sp templates ("operator" ++ op) ps t k)))
             (name <-- qualified ;;
              when_punct "("
                (ps <-- params n (p_initializer n) ;; k <-- p_tail n ;;
                 ret (only_program (single_function
                   (let outside := owner_of name in
                    let cx' := if String.eqb outside name || negb (String.eqb (cx_class cx) "") then cx
                               else if String.eqb outside "Context"
                               then Nesting (cx_prefix cx) (cx_file cx) (cx_internal cx) outside (cx_template cx) else cx in
                    function_of cx' sp templates (if String.eqb (cx_class cx') (cx_class cx) then name
                                                  else last_component name "") ps t k))))
                (i <-- p_init n ;; more <-- p_more_names n ;;
                 let fields := map (fun x => Field t (fst x) (snd x)) ((name, i) :: more) in
                 ret (if String.eqb (cx_class cx) ""
                      then only_program (Program [] [] [] (map (fun f =>
                             Global (cx_prefix cx ++ fld_name f) (cx_file cx) (cx_internal cx) t (fld_init f)) fields) [])
                      else if sp_static sp then ([], fields, false, empty_program)
                      else (fields, [], false, empty_program))))) ts))) ts
  end
with p_class (n : nat) (cx : nesting) (sp : specifiers) (templates : list string) : parser members :=
  match n with
  | O => fail "fuel: class"
  | S n => fun ts => (name <-- identifier ;;
      when_punct ";" (ret no_members)
        (expect "{" >>
         let full := class_qualified cx name in
         all <-- p_members n (Nesting (cx_prefix cx) (cx_file cx) (cx_internal cx) full (cx_template cx ++ templates)) ;;
         expect ";" >>
         let '(fields, statics, eq, inner) := all in
         ret (only_program (append_program
           (Program [] [Class full (cx_template cx ++ templates) fields statics eq] [] [] []) inner)))) ts
  end
with p_members (n : nat) (cx : nesting) : parser members :=
  match n with
  | O => fail "fuel: members"
  | S n => fun ts => (when_punct "}" (ret no_members)
             (a <-- p_member n cx ;; b <-- p_members n cx ;; ret (join_members a b))) ts
  end.

Fixpoint namespace_path (n : nat) (acc : list string) : parser (list string) :=
  match n with
  | O => fail "fuel: namespace"
  | S n => fun ts => (x <-- identifier ;;
           when_punct "::" (namespace_path n (acc ++ [x])%list) (ret (acc ++ [x])%list)) ts
  end.

(* cppl::kernel itself adds no prefix; namespaces nested in it do. *)
Fixpoint namespace_prefix (path : list string) : string :=
  match path with
  | [] => ""
  | x :: path => if member_of x ["cppl"; "kernel"] then namespace_prefix path
                 else x ++ "::" ++ namespace_prefix path
  end.

(* Declarations to the end of the namespace (nested) or of the file. *)
Fixpoint p_declarations (n : nat) (nested : bool) (file : string) (cx : nesting) : parser program :=
  match n with
  | O => fail "fuel: declarations"
  | S n => fun ts =>
      match ts with
      | [] => if nested then PErr "unclosed namespace" [] else POk empty_program []
      | _ =>
      when_punct "}" (if nested then ret empty_program else fail "unexpected }")
      (when_punct ";" (p_declarations n nested file cx)
      (on_word
        [("namespace",
          when_punct "{"
            (a <-- p_declarations n true file (Nesting (cx_prefix cx) file true "" []) ;;
             b <-- p_declarations n nested file cx ;; ret (append_program a b))
            (path <-- namespace_path n [] ;; expect "{" >>
             a <-- p_declarations n true file
                     (Nesting (cx_prefix cx ++ namespace_prefix path) file (cx_internal cx) "" []) ;;
             b <-- p_declarations n nested file cx ;; ret (append_program a b)));
         ("enum", accept_word "class" >>
          x <-- identifier ;;
          t <-- when_punct ":" (p_type n) (ret (TyName "int" [])) ;;
          expect "{" >> items <-- p_enum_items n ;; expect ";" >>
          rest <-- p_declarations n nested file cx ;;
          ret (append_program (single_enum (Enum (cx_prefix cx ++ x) t items)) rest))]
        (a <-- p_member n cx ;;
         rest <-- p_declarations n nested file cx ;; ret (append_program (snd a) rest)))) ts
      end
  end.

Definition parse_file (file : string) (lines : list string) : parsed program :=
  match lex lines with
  | Some ts => p_declarations 6000 false file (Nesting "" file false "" []) ts
  | None => PErr "not a token" []
  end.

(* An unnamed namespace in a header belongs to the translation unit
   including it. Expand its text at the include, before computing the
   declaration order or looking up imports. The native source profile uses
   each such header directly once. Refuse missing or ambiguous placement. *)
Definition internal_header (f : string * list string) : bool :=
  existsb (String.eqb "#pragma once") (snd f) && existsb (String.eqb "namespace {") (snd f).

Definition place_header (h : string * list string) (files : list (string * list string))
  : option (list (string * list string)) :=
  match strip_prefix "kernel/include/" (fst h) with
  | None => None
  | Some name =>
    let directive := "#include """ ++ name ++ """" in
    let count := fold_left (fun n f => (n + count_occ string_dec (snd f) directive)%nat) files 0%nat in
    if Nat.eqb count 1 then
      Some (map (fun '(file, lines) =>
        (file, flat_map (fun line => if String.eqb line directive then snd h else [line]) lines)) files)
    else None
  end.

Definition translation_units (files : list (string * list string)) :=
  let '(headers, units) := partition internal_header files in
  fold_left (fun acc h => match acc with Some fs => place_header h fs | None => None end)
    headers (Some units).

Fixpoint parse_units (files : list (string * list string)) : parsed program :=
  match files with
  | [] => POk empty_program []
  | (file, lines) :: rest =>
      match parse_file file lines, parse_units rest with
      | POk a _, POk b _ => POk (append_program a b) []
      | PErr m e, _ => PErr (file ++ ": " ++ m) e
      | _, PErr m e => PErr m e
      end
  end.

Definition parse_files (files : list (string * list string)) : parsed program :=
  match translation_units files with
  | Some units => parse_units units
  | None => PErr "unresolved internal header" []
  end.
