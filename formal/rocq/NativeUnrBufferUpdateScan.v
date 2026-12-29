(* Record local objects only where a following assignment can use
   them. Calls and expressions without such a write keep the ordinary
   source inspection. Closures start with no assumptions about aliases. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations
  NativeUnrBufferUpdateExpr NativeUnrBufferUpdateLocals NativeUnrBufferUpdateDeclaration.
From CppL Require NativeUnrArgumentPositions NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Definition fields := ["value_";"revision_";"proposition_";"valid_";"definitions_";
  "variables_";"ranges_";"divisions_"].
Definition writes_name x :=
  existsb (String.eqb x)
    ["overflowed";"product";"sum";"equal";"text";"body";"value";"format";"truncated";"low";"high";"term"].

Section Scan.
Variables (writable : updates) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable (fun _ => false).
Local Instance record : monitor := update_watch base.

Definition selected_name (clean : bool) sc a b :=
  match a with
  | SDecl t x i =>
      if data_init i && negb (is_reference t) &&
        (if String.eqb x "key" then clean && term_key sc t i
         else writes_name x && (if clean then tracks sc true t i b else string_object t i))
      then Some x else None
  | _ => None end.
Definition following clean sc xs a b :=
  match selected_name clean sc a b with Some x => x::xs | None => xs end.
Definition inserted xs e := insert_expression writable (fun _ => false) base xs e.
Definition tested_value xs e :=
  numbers e || match e with
  | EUn UNot (EMember a _) => inserted xs a
  | _ => false end.
Definition testing xs c :=
  (match c with CExpr e => tested_value xs e | CDecl _ _ e => numbers e end) && match c with
    | CDecl _ x _ => separate_names xs [x] | _ => true end.
Definition statement_value clean sc xs e :=
  match e with
  | EAssign a b =>
      (clean || namedb a) && update_site writable (fun _ => false) base sc xs a b
  | _ => numbers e || inserted xs e end.

Fixpoint scan clean sc xs s :=
  match s with
  | SSkip | SStaticAssert | SBreak | SContinue => true
  | SSeq a b => scan clean sc xs a && scan clean sc (following clean sc xs a b) b
  | SBlock a => scan clean sc xs a
  | SExpr e => statement_value clean sc xs e
  | SDecl t x i => if data_init i then decl_ok writable (fun _ => false) base xs t x i
      else negb (existsb (String.eqb x) xs) && init_ok i
  | SBind _ ys e => (numbers e || inserted xs e) && separate_names xs ys
  | SUsing x t => negb clean && separate_names xs [x] &&
      match declared_like t with Some _ => true | None => false end
  | SReturn _ | SReturnList _ | SThrow _ => instructions s
  | SIf _ first c a b =>
      scan clean sc xs first && testing xs c && scan clean sc xs a && scan clean sc xs b
  | SWhile c a => testing xs c && scan clean sc xs a
  | SFor first c e a => scan clean sc xs first && numbers c && numbers e && scan clean sc xs a
  | SForRange _ ys e a => numbers e && separate_names xs ys && scan clean sc xs a
  | SSwitch e gs => numbers e && forallb (fun g => scan clean sc xs (snd g)) gs
  | STry _ _ => false
  end.
Definition alternative s := scan false check_scope [] s.
End Scan.

Section Capture.
Variables (writable : updates) (base : nat + (place -> value -> Prop)).
Local Instance captured : traversal := TraceUpdates writable (alternative writable base).
Local Instance trace : monitor := update_watch base.
Definition assigned_body f s :=
  negb (String.eqb (fn_name f) (fn_class f ++ "::constructor")%string) &&
  separate_names fields (map par_name (fn_params f)) &&
  scan writable base true (scope_of f) fields s.
Definition approved f s := instructions s || assigned_body f s.
Definition captured_row (row : positive * func) :=
  at_heap_level (snd row) || match fn_body (snd row) with
    | Some s => approved (snd row) s | None => true end.
Lemma captured_assignments : forallb captured_row kernel_functions = true.
Proof. unfold captured_row, approved, assigned_body, trace, captured. destruct base;vm_compute;reflexivity. Qed.
End Capture.
