(* Abstract syntax of the C++ subset the production kernel is written in.

   The tree is produced by NativeCxxParser from the captured bytes of the 32
   pinned sources, inside Rocq: no host program proposes it. Names are kept as
   written; scopes, overloads, conversions, object lifetimes and the library
   are given their meaning by NativeCxxSemantics. A construct outside this
   subset has no tree, and the parser refuses the file. NativeCxxElaboration
   resolves the calls of a parsed tree and gives a tree again. *)
From Stdlib Require Import ZArith List String Bool.
Import ListNotations.
Local Open Scope string_scope.

(* Types as written. TyDecl carries the spelling of the expression of a
   decltype, which the kernel only applies to a name. *)
#[warnings="-register-all"]
Inductive cty : Type :=
| TyName : string -> list cty -> cty
| TyNum : Z -> cty
| TyConst : cty -> cty
| TyRef : cty -> cty
| TyRRef : cty -> cty
| TyPtr : cty -> cty
| TyPack : cty -> cty
| TyAuto : cty
| TyDecl : string -> cty.

Inductive unop : Type := UNot | UNeg | UCompl | UDeref | UAddr | UPreInc | UPreDec.
Inductive binop : Type :=
| BAdd | BSub | BMul | BDiv | BRem | BShl | BShr | BAnd | BOr | BXor
| BLogAnd | BLogOr | BEq | BNe | BLt | BLe | BGt | BGe | BSpaceship.

(* Integer literal suffixes decide the literal's type. *)
Inductive lit_suffix : Type := SufNone | SufU | SufL | SufUL.

Record param := Param { par_type : cty; par_name : string }.

Inductive capture : Type :=
| CapAllRef                       (* [&] *)
| CapRef : string -> capture      (* [&x] *)
| CapThis.                        (* [this] *)

#[warnings="-register-all"]
Inductive expr : Type :=
| EInt : Z -> lit_suffix -> expr
| EBool : bool -> expr
| EStr : string -> expr
| EChr : Z -> expr
| ENull : expr
| EThis : expr
| EId : string -> list cty -> expr                     (* x, a::b, f<T> *)
| EMember : expr -> string -> expr                     (* e.x *)
| EArrow : expr -> string -> expr                      (* e->x *)
| EIndex : expr -> expr -> expr
| ECall : expr -> list expr -> expr                    (* f(..), T(..) *)
| EBraced : cty -> list expr -> expr                   (* T{..} *)
| EList : list expr -> expr                            (* {..} as an argument or initializer *)
| EUn : unop -> expr -> expr
| EBin : binop -> expr -> expr -> expr
| EAssign : expr -> expr -> expr
| EOpAssign : binop -> expr -> expr -> expr
| ECond : expr -> expr -> expr -> expr
| ECast : cty -> expr -> expr                          (* static_cast<T>(e) *)
| EExpand : expr -> expr                               (* e... *)
| ELambda : list capture -> list param -> option cty -> stmt -> expr
(* What overload resolution found for a call, by the function's number. The
   parser makes neither: NativeCxxElaboration puts them where it resolved a
   call. A member function has the object it is called on, `a` or with `->`
   what `a` points to, and the number of the object's class. *)
| EFunction : positive -> expr
| EMethod (a : expr) (through : bool) (class function : positive) : expr

with stmt : Type :=
| SSkip : stmt
| SSeq : stmt -> stmt -> stmt
| SBlock : stmt -> stmt                                (* { .. }, one scope *)
| SExpr : expr -> stmt
| SDecl : cty -> string -> init -> stmt
| SBind : cty -> list string -> expr -> stmt           (* auto [a, b] = e; *)
| SUsing : string -> cty -> stmt
| SStaticAssert : stmt
| SReturn : option expr -> stmt
| SReturnList : list expr -> stmt                      (* return {..}; *)
| SIf : bool -> stmt -> condition -> stmt -> stmt -> stmt
| SWhile : condition -> stmt -> stmt
| SFor : stmt -> expr -> expr -> stmt -> stmt
| SForRange : cty -> list string -> expr -> stmt -> stmt
| SSwitch : expr -> list (list label * stmt) -> stmt
| SBreak : stmt
| SContinue : stmt
| SThrow : option expr -> stmt
| STry : stmt -> list (option cty * stmt) -> stmt

with init : Type :=
| INone : init
| IEq : expr -> init
| IParen : list expr -> init
| IBrace : list expr -> init

with condition : Type :=
| CExpr : expr -> condition
| CDecl : cty -> string -> expr -> condition

with label : Type :=
| LCase : expr -> label
| LDefault : label.

Record func := Func {
  fn_name : string;              (* qualified inside cppl::kernel *)
  fn_file : string;
  fn_internal : bool;            (* in an unnamed namespace: only its own file sees it *)
  fn_class : string;             (* the class of a member, "" for a free function *)
  fn_static : bool;
  fn_const : bool;
  fn_noexcept : bool;
  fn_template : list string;     (* template parameters in scope *)
  fn_params : list param;
  fn_defaults : list (option expr);
  fn_return : cty;
  fn_inits : list (string * init);    (* constructor member initializers *)
  fn_body : option stmt               (* None: declared, defaulted or deleted *)
}.

Record field := Field { fld_type : cty; fld_name : string; fld_init : init }.

Record class := Class {
  cls_name : string;
  cls_template : list string;
  cls_fields : list field;
  cls_statics : list field;
  cls_defaulted_eq : bool
}.

Record enum := Enum { enum_name : string; enum_underlying : cty; enum_items : list string }.

#[warnings="-register-all"]
Record global := Global { var_name : string; var_file : string; var_internal : bool; var_type : cty; var_init : init }.

(* Everything one set of sources declares, in source order. *)
Record program := Program {
  prg_functions : list func;
  prg_classes : list class;
  prg_enums : list enum;
  prg_variables : list global;
  prg_aliases : list (string * cty)
}.

Definition empty_program := Program [] [] [] [] [].
Definition append_program (a b : program) : program :=
  Program (prg_functions a ++ prg_functions b) (prg_classes a ++ prg_classes b)
    (prg_enums a ++ prg_enums b) (prg_variables a ++ prg_variables b)
    (prg_aliases a ++ prg_aliases b).
