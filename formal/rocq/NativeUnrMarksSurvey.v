(* The marks of the kernel's text, read off it.

   NativeUnrSource decides on the text alone where an object of a marked class
   is constructed, where a member of it is called and to which entry of a
   function it is handed. The decisions are repeated here over the syntax of
   every function, with the functions of NativeUnrMarks that NativeUnrSource
   uses (declared_class, chosen, spanning), and each place is listed with the
   number that the translation calls there (handed_listed, of the entry of a
   function). What the survey cannot repeat is the form of an evaluated
   argument, on which the choice between two members of one name rests: it
   takes the form the expression has as it is written (`written_rvalue`). That
   the value of an argument has the form of its text is not proved here; the
   arguments that occur are listed by their form (kernel_arguments_plain).

   A name of a marked object anywhere else is listed as `Unmarked`, and so is
   what a parameter of the class is given that is no such name: the kernel has
   none (kernel_all_marked).

   The shapes of the marks are stated first, for every program: what a
   declaration of a marked object is to the machine, on the way out of its
   scope and on unwinding (declared_shape), a call of a member (method_shape,
   index_shape) and a parameter that is handed a marked object (handed_shape).
   They are the commands NativeUnrOpaque types. That the text of a function
   comes to them is stated next (declaration_text to call_text), and what the
   numbers enter that it calls (number_text to handed_entered). *)
From Stdlib Require Import List String Bool Arith PArith NArith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrMarks.
From CppL Require NativeUnrLibrary NativeUnrSource.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The shapes of the marks.                                                  *)

Section Shapes.
Variable T : tables.
Variable M : marks.

(* An object of a marked class whose type has no destructor of the program's
   own: its cell begins, the constructor is called on the whole place, and the
   destructor is called on the whole place before the cell ends, in a frame
   that lets no exception out on the way out of the scope, and as what the
   machine runs for the `Destructor` frame on unwinding. *)
Theorem declared_shape : forall A c t v (k : place -> L.prog A) (k0 : A -> command) i j,
  Text.constructor_of M (Some c) = Some i -> destructor T t = None -> Text.destructor_of M (Some c) = Some j ->
  Text.with_object T M (Some c) t v k k0 =
    Begin v (fun p => Invoke i [RLoc p] (fun _ =>
      Enter (Destructor (Invoke j [RLoc p] (fun _ => Cleaned)))
        (k p (fun a => Leave (Enter Noexcept (Invoke j [RLoc p] (fun _ => Leave (Leave (k0 a))))))))).
Proof. intros A c t v k k0 i j C D E. unfold Text.with_object. rewrite C, D, E. reflexivity. Qed.
(* Unwinding through that frame calls the destructor, and goes on when it has
   returned. *)
Theorem unwinding_calls : forall E enter open pick e j p K s,
  step E enter open pick (Unwound e (Destructor (Invoke j [RLoc p] (fun _ => Cleaned)) :: K) s)
    = Some (NativeUnrTarget.Action Destroy, Running (Invoke j [RLoc p] (fun _ => Cleaned)) (Unwinding e :: K) s).
Proof. reflexivity. Qed.

(* A member is called with the object first. *)
Theorem method_shape : forall layout c m object args i (k : rv -> command),
  chosen M c (Method m) (Text.forms args) = Some i ->
  Text.marked_method layout T M c m object args k = Invoke i (object :: args) k.
Proof. intros layout c m object args i k C. unfold Text.marked_method. rewrite C. reflexivity. Qed.
Theorem index_shape : forall layout c object j f (k : rv -> command),
  chosen M c Index (Text.forms [j]) = Some f ->
  Text.marked_index layout T M c object j k = Invoke f [object; j] k.
Proof. intros layout c object j f k C. unfold Text.marked_index. rewrite C. reflexivity. Qed.

(* A parameter that takes a std::span by value, handed a marked object: the
   conversion is called on the object, and the span that comes back is the
   parameter's cell. *)
Theorem handed_shape : forall N layout sc i t x p env A k (k0 : A -> command),
  resolved N sc t = Some RSpan -> is_reference t = false ->
  Text.declare_handed N layout M sc (Some i) t x (RLoc p) env k k0 =
    Invoke i [RLoc p] (fun r =>
      match r with
      | RVal v => L.with_cell v (fun q => k ((x, LObj RSpan q) :: env))
      | _ => L.fault Construct
      end k0).
Proof. intros N layout sc i t x p env A k k0 R F. unfold Text.declare_handed. rewrite R, F. reflexivity. Qed.
End Shapes.

(* The text of a function comes to these shapes, whatever its names, its tables
   and its marks are: where it declares an object of a marked class
   (declaration_text) or a reference to one (reference_text), where it calls a
   member function or operator[] on a name of one (method_text, index_text),
   and where it calls a function, which it enters by the number that says at
   which positions a marked object is handed over as a std::span (call_text).
   Realization does not ask for any of this: a text that ran the operations of
   the library in place would be realized as well. *)
Section Texts.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable M : marks.
Variable sc : scope.
Variable env : links.
Local Abbreviation eval := (Text.eval N global layout T M sc env).
Definition call_arguments (es : list expr) (k : list rv -> L.prog rv) : L.prog rv :=
  L.operands false (Text.roles_in (Text.drops_self env) (Text.rests N global layout T sc env) eval es) k.

Theorem declaration_text : forall kind current t x i c u k (k0 : control -> command),
  named_class (mk_classes M) t = Some c -> is_reference t = false -> i = INone \/ i = IBrace [] ->
  local_type N sc (Text.declared env) t = Some u ->
  Text.exec_stmt N global layout T M sc kind current env (SDecl t x i) k k0 =
  Text.init_value N global layout T M sc env u i (fun v =>
    Text.with_object T M (Some c) u v
      (fun p => k ((x, LObj (declared_type N global T sc (Text.declared env) u i) p) :: env)) k0).
Proof.
  intros kind current t x i c u k k0 C F [-> | ->] Ty; cbn [Text.exec_stmt]; rewrite F, Ty; unfold Text.constructed_class; rewrite C;
    reflexivity.
Qed.
(* A reference: the machine asks that the object is there, does not look at its
   value, and binds the place as it was given. The premise on the type leaves
   out the one the evaluator knows nothing of, whose reference it binds without
   a look; no name of the kernel is of it (kernel_typed). *)
Theorem reference_text : forall t x r p c u (k : links -> L.prog control) (k0 : control -> command),
  named_class (mk_classes M) t = Some c -> is_reference t = true -> resolved N sc t = Some u -> u <> RAny ->
  r = RLoc p \/ r = RMove p ->
  Text.declare N layout M sc t x r env k k0 = Anchor p (fun _ => k ((x, LRef u p) :: env) k0).
Proof.
  intros t x r p c u k k0 C F R Ty [-> | ->]; unfold Text.declare, Text.bind_present; rewrite R, F, C; destruct u;
    first [reflexivity | contradiction Ty; reflexivity].
Qed.
(* So it has no meaning to bind a reference to an object that is gone, or by a
   place that a change of the object has ended: the step is the Fault it is
   where the text looks at the object. *)
Theorem reference_gone : forall E enter open pick t x r p c u (k : links -> L.prog control) (k0 : control -> command) K s,
  named_class (mk_classes M) t = Some c -> is_reference t = true -> resolved N sc t = Some u -> u <> RAny ->
  r = RLoc p \/ r = RMove p ->
  (forall cell, lookup (root p) (memory s) = Some cell -> current p cell = false) ->
  step E enter open pick (Running (Text.declare N layout M sc t x r env k k0) K s)
    = Some (NativeUnrTarget.Fault Access, Stopped Undefined).
Proof.
  intros E enter open pick t x r p c u k k0 K s C F R Ty Rp G. rewrite (reference_text t x r p c u k k0 C F R Ty Rp).
  cbn [step perform]. destruct (lookup (root p) (memory s)) as [cell|]; [rewrite (G cell eq_refl)|]; reflexivity.
Qed.
(* On the place of a whole cell that is all a look at the object asks. *)
Theorem whole_there : forall m p, path p = [] ->
  fetch m p = None <-> forall cell, lookup (root p) m = Some cell -> current p cell = false.
Proof.
  intros m p W. unfold fetch. rewrite W. destruct (lookup (root p) m) as [cell|]; [|split; [discriminate | reflexivity]].
  destruct (current p cell) eqn:C; split; intros H; try reflexivity; try discriminate H.
  - specialize (H cell eq_refl). congruence.
  - intros d D. injection D as <-. exact C.
Qed.
Theorem method_text : forall a m es c (k : rv -> command), Text.object_class M sc env a = Some c ->
  eval (ECall (EMember a m) es) k = eval a (fun r => call_arguments es (Text.marked_method layout T M c m r) k).
Proof. intros a m es c k C. cbn [Text.eval]. unfold L.sequel. rewrite C. reflexivity. Qed.
Theorem index_text : forall a i c (k : rv -> command), Text.object_class M sc env a = Some c ->
  eval (EIndex a i) k = eval a (fun r => eval i (fun j => Text.marked_index layout T M c r j k)).
Proof. intros a i c k C. cbn [Text.eval]. unfold L.sequel. rewrite C. reflexivity. Qed.
Definition direct_arguments (i : positive) (es : list expr) (k : list rv -> L.prog rv) :=
  Text.parameter_units layout M (Text.conversion_code M sc env i es)
    (modes_for (param_kinds T) i (filter (fun e => negb (Text.drops_self env e)) es))
    (Text.roles_in (Text.drops_self env) (Text.rests N global layout T sc env) eval es) k.
Theorem call_text : forall i es (k : rv -> command),
  eval (ECall (EFunction i) es) k = direct_arguments i es (Text.call (variant (mk_limit M) i (Text.handed M sc env i es))) k.
Proof. reflexivity. Qed.
(* The marks give a meaning to three kinds of numbers that have none without
   them: those of the members of a marked class, those of the members of the
   table, and those past the functions of the program. Every other number
   enters what it enters without the marks: its function, or the Fault where
   there is none. The kernel calls a function by no other number
   (kernel_types_plain, kernel_operators_plain, and numbers_untabled and
   operators_untabled in NativeUnrTableSurvey). *)
Definition plain_number (i : positive) : bool :=
  match mark_at M i with None => Pos.ltb i (mk_limit M) | Some _ => false end.
Theorem number_text : forall function i args, plain_number i = true -> table_at M i = None ->
  Text.function_program N global layout T M function i args =
  match function i with Some f => Text.run_function N global layout T M 0%N f args | None => L.fault Control end.
Proof.
  intros function i args P Un. unfold plain_number in P. unfold Text.function_program. rewrite Un. destruct (mark_at M i); [discriminate P|].
  apply Pos.ltb_lt in P. pose proof (entry_variant (mk_limit M) i 0%N P) as E. cbn [variant] in E. rewrite E. reflexivity.
Qed.
(* The number of a member enters the operation that the text runs in place on
   an object of a class that is not marked, with every step of it that can have
   no meaning. Realization says so only where the evaluator has an outcome. *)
Theorem method_entered : forall function c m object args i, chosen M c (Method m) (Text.forms args) = Some i ->
  Text.function_program N global layout T M function i (object :: args) = Text.library_method layout (functors T) m object args.
Proof.
  intros function c m object args i C. destruct (chosen_found _ _ _ _ _ C) as (mk & At & Cl & Ro).
  unfold Text.function_program. rewrite At. unfold Text.member_program. rewrite Ro, Cl, C, Pos.eqb_refl. reflexivity.
Qed.
Theorem index_entered : forall function c object j i, chosen M c Index (Text.forms [j]) = Some i ->
  Text.function_program N global layout T M function i [object; j] = Text.index_any layout (functors T) object j.
Proof.
  intros function c object j i C. destruct (chosen_found _ _ _ _ _ C) as (mk & At & _ & Ro).
  unfold Text.function_program. rewrite At. unfold Text.member_program. rewrite Ro. reflexivity.
Qed.
Theorem handed_entered : forall function code n object i, spanning M code n = Some i ->
  Text.function_program N global layout T M function i [object] = L.sequel (L.into layout RSpan object) (fun v => L.done (RVal v)).
Proof.
  intros function code n object i C. destruct (spanning_found _ _ _ _ C) as (mk & At & Ro).
  unfold Text.function_program. rewrite At. unfold Text.member_program. rewrite Ro. reflexivity.
Qed.
End Texts.

(* ------------------------------------------------------------------------ *)
(* The places of a program.                                                  *)

Inductive site : Type :=
(* A declaration: the constructor where the cell has begun, and the destructor
   before it ends, at the end of the scope and on unwinding. *)
| Declared (c : string) (constructor destructor : option positive)
(* A member called on the object, by the number chosen. *)
| Called (i : positive)
(* The object bound to a reference: a parameter of a function, or a name. *)
| Bound (callee : option positive) (position : nat)
(* The object handed where a function takes a std::span: the entry called, and
   the conversion that entry calls at the position. *)
| Handed (callee : positive) (position : nat) (entry : positive) (conversion : option positive)
(* Anything else. *)
| Unmarked (what : string).

(* An expression that is an rvalue as it is written: not a name, a member, an
   element or what a pointer points to. *)
Definition written_rvalue (e : expr) : bool :=
  match e with
  | EId _ _ | EMember _ _ | EArrow _ _ | EIndex _ _ | EUn UDeref _ => false
  | _ => true
  end.

Section Survey.
Variable M : marks.
Variable functions : list (positive * func).
Variable sc : scope.
Definition object_of (e : expr) : option string :=
  match e with EId x _ => declared_class M sc x | _ => None end.
Definition parameters (i : positive) : list param :=
  match table_lookup i functions with Some f => fn_params f | None => [] end.
(* The code a call of i with these arguments enters, as NativeUnrSource.handed
   computes it. *)
Definition code_of (i : positive) (es : list expr) : N :=
  encode (base M)
    ((fix digits (es : list expr) (bs : list bool) : list nat :=
        match es, bs with
        | e :: es, b :: bs =>
            (if b then match object_of e with Some c => digit_of M c | None => 0 end else 0) :: digits es bs
        | _, _ => []
        end) es (spans_of M i)).
(* An object of a marked class where the translation calls no constructor: a
   name in a condition or in a range-for, or a temporary. *)
Definition begun (what : string) (t : cty) : list site :=
  match named_class (mk_classes M) t with Some _ => [Unmarked what] | None => [] end.
(* The parameters of a function called by its number: a reference to a marked
   class is bound when the object is there, without a look at its value and so
   without the comparison of the type that the evaluator makes (reference_text;
   the type is the one C++ gives the name: kernel_types_plain, kernel_uniform);
   an object taken by value would begin without a call. *)
Definition parameter_sites (ps : list param) : list site :=
  flat_map (fun p => if is_reference (par_type p)
                     then match named_class (mk_classes M) (par_type p) with Some _ => [Bound None 0] | None => [] end
                     else begun "parameter" (par_type p)) ps.
(* The parameters of a lambda or a member function, which are also called where
   the text shows no number: what they are handed there is not seen. *)
Definition hidden_sites (what : string) (ps : list param) : list site := flat_map (fun p => begun what (par_type p)) ps.
Fixpoint expr_sites (e : expr) {struct e} : list site :=
  let all := fix all (es : list expr) : list site :=
    match es with [] => [] | e :: es => expr_sites e ++ all es end in
  (* The arguments of a call of the function i, entered by the number n. *)
  let arguments := fix arguments (i n : positive) (code : N) (ps : list param) (j : nat) (es : list expr) : list site :=
    match es with
    | [] => []
    | e :: es =>
        (match object_of e with
         | Some c =>
             match ps with
             | p :: _ =>
                 if match named_class (mk_classes M) (par_type p) with Some _ => is_reference (par_type p) | None => false end
                 then [Bound (Some i) j]
                 else if is_span (par_type p) then [Handed i j n (spanning M code j)]
                 else [Unmarked "argument"]
             | [] => [Unmarked "argument"]
             end
         (* Given to a parameter of the class, it would be a temporary. *)
         | None => match ps with p :: _ => begun "temporary" (par_type p) | [] => [] end ++ expr_sites e
         end) ++ arguments i n code (tl ps) (S j) es
    end in
  match e with
  | EId x _ => match declared_class M sc x with Some _ => [Unmarked "name"] | None => [] end
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expr_sites a
  | EIndex a i =>
      match object_of a with
      | Some c => match chosen M c Index [written_rvalue i] with Some f => [Called f] | None => [Unmarked "subscript"] end
      | None => expr_sites a
      end ++ expr_sites i
  | ECall (EMember a m) es =>
      match object_of a with
      | Some c =>
          match chosen M c (Method m) (map written_rvalue es) with Some f => [Called f] | None => [Unmarked "member"] end
      | None => expr_sites a
      end ++ all es
  | ECall (EFunction i) es =>
      let code := code_of i es in
      arguments i (variant (mk_limit M) i code) code (parameters i) 0 es
  | ECall (EMethod a _ _ i) es => expr_sites a ++ arguments i i 0%N (parameters i) 0 es
  | ECall f es => expr_sites f ++ all es
  | EBraced _ es | EList es => all es
  | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_sites a ++ expr_sites b
  | ECond c a b => expr_sites c ++ expr_sites a ++ expr_sites b
  | ELambda _ ps _ body => hidden_sites "lambda" ps ++ stmt_sites body
  | _ => []
  end
with stmt_sites (s : stmt) {struct s} : list site :=
  let all := fix all (es : list expr) : list site :=
    match es with [] => [] | e :: es => expr_sites e ++ all es end in
  let init_sites (i : init) : list site :=
    match i with INone => [] | IEq e => expr_sites e | IParen es | IBrace es => all es end in
  let condition_sites (c : condition) : list site :=
    match c with CExpr e => expr_sites e | CDecl t _ e => begun "condition" t ++ expr_sites e end in
  match s with
  | SSeq a b => stmt_sites a ++ stmt_sites b
  | SBlock a => stmt_sites a
  | SExpr e | SBind _ _ e => expr_sites e
  | SDecl t x i =>
      match named_class (mk_classes M) t with
      | Some c =>
          if is_reference t then
            match i with
            | IEq e => match object_of e with Some _ => [Bound None 0] | None => Unmarked "reference" :: expr_sites e end
            | _ => [Unmarked "reference"]
            end
          else match i with
               | INone | IBrace [] => [Declared c (chosen M c Constructs []) (chosen M c Destroys [])]
               | _ => Unmarked "initialized" :: init_sites i
               end
      | None => init_sites i
      end
  | SReturn (Some e) | SThrow (Some e) => expr_sites e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_sites first ++ condition_sites c ++ stmt_sites a ++ stmt_sites b
  | SWhile c a => condition_sites c ++ stmt_sites a
  | SFor first c e a => stmt_sites first ++ expr_sites c ++ expr_sites e ++ stmt_sites a
  | SForRange t _ e a => begun "range" t ++ expr_sites e ++ stmt_sites a
  | SSwitch e groups =>
      expr_sites e ++ (fix cases (gs : list (list label * stmt)) : list site :=
        match gs with
        | [] => []
        | (ls, a) :: gs =>
            (fix labels (ls : list label) : list site :=
               match ls with [] => [] | LCase e :: ls => expr_sites e ++ labels ls | LDefault :: ls => labels ls end) ls
            ++ stmt_sites a ++ cases gs
        end) groups
  | STry a handlers =>
      stmt_sites a ++ (fix catches (hs : list (option cty * stmt)) : list site :=
        match hs with [] => [] | (_, a) :: hs => stmt_sites a ++ catches hs end) handlers
  | _ => []
  end.
(* An expression written outside a body: a default argument, or in the
   initializer of a member. *)
Definition default_sites (d : option expr) : list site := match d with Some e => expr_sites e | None => [] end.
Definition member_sites (i : init) : list site :=
  match i with INone => [] | IEq e => expr_sites e | IParen es | IBrace es => flat_map expr_sites es end.
(* The arguments of the members called on a marked object, as they are written. *)
Fixpoint expr_arguments (e : expr) {struct e} : list expr :=
  let all := fix all (es : list expr) : list expr :=
    match es with [] => [] | e :: es => expr_arguments e ++ all es end in
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expr_arguments a
  | EIndex a i => match object_of a with Some _ => [i] | None => [] end ++ expr_arguments a ++ expr_arguments i
  | ECall (EMember a m) es => match object_of a with Some _ => es | None => [] end ++ expr_arguments a ++ all es
  | ECall f es => expr_arguments f ++ all es
  | EBraced _ es | EList es => all es
  | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_arguments a ++ expr_arguments b
  | ECond c a b => expr_arguments c ++ expr_arguments a ++ expr_arguments b
  | ELambda _ _ _ body => stmt_arguments body
  | _ => []
  end
with stmt_arguments (s : stmt) {struct s} : list expr :=
  let all := fix all (es : list expr) : list expr :=
    match es with [] => [] | e :: es => expr_arguments e ++ all es end in
  let init_arguments (i : init) : list expr :=
    match i with INone => [] | IEq e => expr_arguments e | IParen es | IBrace es => all es end in
  let condition_arguments (c : condition) : list expr :=
    match c with CExpr e | CDecl _ _ e => expr_arguments e end in
  match s with
  | SSeq a b => stmt_arguments a ++ stmt_arguments b
  | SBlock a => stmt_arguments a
  | SExpr e | SBind _ _ e => expr_arguments e
  | SDecl _ _ i => init_arguments i
  | SReturn (Some e) | SThrow (Some e) => expr_arguments e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_arguments first ++ condition_arguments c ++ stmt_arguments a ++ stmt_arguments b
  | SWhile c a => condition_arguments c ++ stmt_arguments a
  | SFor first c e a => stmt_arguments first ++ expr_arguments c ++ expr_arguments e ++ stmt_arguments a
  | SForRange _ _ e a => expr_arguments e ++ stmt_arguments a
  | SSwitch e groups =>
      expr_arguments e ++ (fix cases (gs : list (list label * stmt)) : list expr :=
        match gs with
        | [] => []
        | (ls, a) :: gs =>
            (fix labels (ls : list label) : list expr :=
               match ls with [] => [] | LCase e :: ls => expr_arguments e ++ labels ls | LDefault :: ls => labels ls end) ls
            ++ stmt_arguments a ++ cases gs
        end) groups
  | STry a handlers =>
      stmt_arguments a ++ (fix catches (hs : list (option cty * stmt)) : list expr :=
        match hs with [] => [] | (_, a) :: hs => stmt_arguments a ++ catches hs end) handlers
  | _ => []
  end.
Definition default_arguments (d : option expr) : list expr := match d with Some e => expr_arguments e | None => [] end.
Definition member_arguments (i : init) : list expr :=
  match i with INone => [] | IEq e => expr_arguments e | IParen es | IBrace es => flat_map expr_arguments es end.
End Survey.

(* When a parameter is initialized, some of the other actuals may still
   be unevaluated. Only the class at this position affects its conversion. *)
Lemma digit_bound : forall M (name : option string) (take : bool),
  let d := if take then match name with Some c => digit_of M c | None => 0 end else 0 in
  (N.of_nat d < base M)%N.
Proof.
  intros M name take d. unfold d, base, digit_of.
  assert (B : forall c xs i, digit_in c xs i <= i + List.length xs).
  { intros c xs. induction xs as [|[a x] xs IH]; intros i; cbn [digit_in List.length].
    - lia.
    - destruct (String.eqb c x); [lia|]. specialize (IH (S i)). lia. }
  destruct take, name as [c|]; try lia. specialize (B c (spanners M) 0). lia.
Qed.

Lemma digit_cons : forall M (b : bool) (c : option string) ds n,
  let d := if b then match c with Some x => digit_of M x | None => 0 end else 0 in
  digit (base M) (encode (base M) (d::ds)) n =
    match n with 0 => d | S j => digit (base M) (encode (base M) ds) j end.
Proof.
  intros M b c ds n d. pose proof (digit_bound M c b) as B. fold d in B.
  set (q := encode (base M) ds).
  assert (E : encode (base M) (d::ds) = (base M * q + N.of_nat d)%N)
    by (cbn [encode]; apply N.add_comm).
  destruct n; cbn [digit]; [rewrite <- (N.mod_unique _ _ _ _ B E), Nat2N.id | rewrite <- (N.div_unique _ _ _ _ B E)];
    reflexivity.
Qed.

Lemma handed_position : forall M sc env i es n e,
  filter (fun e => negb (Text.drops_self env e)) es = es ->
  nth_error es n = Some e -> Text.object_class M sc env e = object_of M sc e ->
  spanning M (Text.handed M sc env i es) n = spanning M (code_of M sc i es) n.
Proof.
  intros M sc env i es n e Kept At Class.
  unfold spanning. enough (Eq : digit (base M) (Text.handed M sc env i es) n =
    digit (base M) (code_of M sc i es) n) by now rewrite Eq.
  unfold Text.handed, code_of. rewrite Kept. clear Kept.
  revert n At. generalize (spans_of M i). induction es as [|a es IH]; intros [|b bs] [|n] At;
    try reflexivity; try discriminate At.
  - rewrite !digit_cons. injection At as ->. now rewrite Class.
  - rewrite !digit_cons. exact (IH bs n At).
Qed.

(* The entry listed for a call is the one the text calls (call_text), where the
   names among its arguments are bound to objects or references. *)
Lemma handed_listed : forall M sc env i es,
  (forall e, In e es -> Text.drops_self env e = false /\ Text.object_class M sc env e = object_of M sc e) ->
  Text.handed M sc env i es = code_of M sc i es.
Proof.
  intros M sc env i es H. unfold Text.handed, code_of. f_equal.
  assert (F : filter (fun e => negb (Text.drops_self env e)) es = es).
  { induction es as [|e es IH]; [reflexivity|]. cbn [filter]. rewrite (proj1 (H e (or_introl eq_refl))). cbn [negb].
    f_equal. apply IH. intros a A. apply H. right. exact A. }
  rewrite F. clear F. generalize (spans_of M i). induction es as [|e es IH]; intros [|b bs]; try reflexivity.
  rewrite (proj2 (H e (or_introl eq_refl))). f_equal. apply IH. intros a A. apply H. right. exact A.
Qed.

(* The places of a function: its parameters, their default arguments (one for a
   marked object would be a temporary), the member initializers of a
   constructor, and the body. *)
Definition function_sites (M : marks) (functions : list (positive * func)) (f : func) : list site :=
  let sc := scope_of f in
  (if String.eqb (fn_class f) "" then parameter_sites M (fn_params f) else hidden_sites M "member" (fn_params f))
  ++ flat_map (fun x => match snd x with Some _ => begun M "default" (par_type (fst x)) | None => [] end)
       (combine (fn_params f) (fn_defaults f))
  ++ flat_map (default_sites M functions sc) (fn_defaults f)
  ++ flat_map (fun i => member_sites M functions sc (snd i)) (fn_inits f)
  ++ match fn_body f with Some body => stmt_sites M functions sc body | None => [] end.
Definition function_arguments (M : marks) (f : func) : list expr :=
  let sc := scope_of f in
  flat_map (default_arguments M sc) (fn_defaults f)
  ++ flat_map (fun i => member_arguments M sc (snd i)) (fn_inits f)
  ++ match fn_body f with Some body => stmt_arguments M sc body | None => [] end.
Definition program_sites (M : marks) (functions : list (positive * func)) : list (positive * site) :=
  flat_map (fun x => if member_of (fn_class (snd x)) (mk_classes M) then []
                     else map (fun s => (fst x, s)) (function_sites M functions (snd x))) functions.
Definition program_arguments (M : marks) (functions : list (positive * func)) : list expr :=
  flat_map (fun x => if member_of (fn_class (snd x)) (mk_classes M) then [] else function_arguments M (snd x)) functions.

(* ------------------------------------------------------------------------ *)
(* The kernel.                                                               *)

Definition kernel_marks : marks := program_marks kernel_names kernel_functions.
Definition kernel_sites : list (positive * site) := Eval vm_compute in program_sites kernel_marks kernel_functions.
Lemma kernel_sites_are : kernel_sites = program_sites kernel_marks kernel_functions.
Proof. vm_cast_no_check (eq_refl kernel_sites). Qed.

(* A place that the translation marks in full: a declaration with the
   constructor and the destructor of its class, a call of a member, a reference
   bound, an object handed to an entry that calls the conversion. *)
Definition marked (s : site) : bool :=
  match s with
  | Declared _ (Some _) (Some _) | Called _ | Bound _ _ | Handed _ _ _ (Some _) => true
  | _ => false
  end.
Theorem kernel_all_marked : forallb (fun x => marked (snd x)) kernel_sites = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* Every name a function of the kernel binds has in the table the class its
   own type names, so the name says whether an object is marked. *)
Theorem kernel_uniform : uniform kernel_marks kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* The evaluator knows the type of each as a sequence, so a reference to an
   object of it is bound only where the object is there (reference_text). *)
Theorem kernel_typed :
  forallb (fun x => member_of (fn_class (snd x)) (mk_classes kernel_marks) ||
    forallb (fun b =>
      match named_class (mk_classes kernel_marks) (snd b), resolved kernel_names (scope_of (snd x)) (snd b) with
      | None, _ => true
      | Some _, Some (RVec _) => true
      | _, _ => false
      end) (function_binders (snd x))) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* That is a type of the library and not a class of the program, so it has no
   destructor of the program's own: the destructor called for a marked object
   is the member of its class (declared_shape). *)
Theorem kernel_undestroyed :
  forallb (fun x => member_of (fn_class (snd x)) (mk_classes kernel_marks) ||
    forallb (fun b =>
      match named_class (mk_classes kernel_marks) (snd b), resolved kernel_names (scope_of (snd x)) (snd b) with
      | None, _ => true
      | Some _, Some u => match destructor kernel_tables u with None => true | Some _ => false end
      | Some _, None => false
      end) (function_binders (snd x))) kernel_functions = true.
Proof.
  apply forallb_forall. intros x X. pose proof (proj1 (forallb_forall _ _) kernel_typed x X) as H. cbv beta in H |- *.
  apply orb_prop in H as [H|H]; [rewrite H; reflexivity|]. apply orb_true_intro. right.
  apply forallb_forall. intros b B. pose proof (proj1 (forallb_forall _ _) H b B) as D. cbv beta in D |- *.
  destruct (named_class _ _); [|reflexivity]. destruct (resolved _ _ _) as [[]|]; try discriminate D; reflexivity.
Qed.
(* Where an object is handed over, the function is no constructor (one binds
   its parameters without an entry), and the parameter is to the translation
   what it is as written: a std::span by value. So the entry listed calls the
   conversion there (handed_shape). *)
Definition converts (s : site) : bool :=
  match s with
  | Handed i j _ _ =>
      match table_lookup i kernel_functions with
      | Some f =>
          negb (String.eqb (fn_name f) (fn_class f ++ "::constructor")) &&
          match nth_error (fn_params f) j with
          | Some p => negb (is_reference (par_type p)) &&
                      match resolved kernel_names (scope_of f) (par_type p) with Some RSpan => true | _ => false end
          | None => false
          end
      | None => false
      end
  | _ => true
  end.
Theorem kernel_handed : forallb (fun x => converts (snd x)) kernel_sites = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition count (p : site -> bool) : nat := List.length (filter (fun x => p (snd x)) kernel_sites).
Definition is_declared (s : site) : bool := match s with Declared _ _ _ => true | _ => false end.
Definition is_called (s : site) : bool := match s with Called _ => true | _ => false end.
Definition is_bound (s : site) : bool := match s with Bound _ _ => true | _ => false end.
Definition is_handed (s : site) : bool := match s with Handed _ _ _ _ => true | _ => false end.
(* How many places there are of each kind at this text of the kernel:
   declarations, calls of a member, references bound, objects handed to a
   std::span. They are computed with every build, and a change of the text that
   moves one stops here. *)
Theorem kernel_census : (count is_declared, count is_called, count is_bound, count is_handed) = (3, 23, 70, 6).
Proof. vm_cast_no_check (eq_refl (3, 23, 70, 6)). Qed.

(* The members of the marked classes in the order of the program, each with
   what it is to the library and which of its parameters are rvalue
   references. A constructor that takes an argument and an assignment are not
   among them: no text of the kernel copies or moves an object of the class
   (kernel_all_marked, kernel_types_plain). *)
Theorem kernel_members :
  map (fun x => (mark_class (snd x), mark_role (snd x), mark_takes (snd x))) (mk_members kernel_marks) =
  [("FrameBuffer", Constructs, []); ("FrameBuffer", Destroys, []); ("FrameBuffer", Method "size", []);
   ("FrameBuffer", Method "capacity", []); ("FrameBuffer", Method "data", []); ("FrameBuffer", Spans, []);
   ("FrameBuffer", Index, [false]); ("FrameBuffer", Method "reserve", [false]);
   ("FrameBuffer", Method "push_back", [false]); ("FrameBuffer", Method "push_back", [true]);
   ("FrameBuffer", Method "pop_back", []); ("FrameBuffer", Method "clear", []);
   ("FrameBuffer", Method "allocate", [false]); ("FrameBuffer", Method "relocate", [false; false]);
   ("FrameBuffer", Method "append", [true])].
Proof. vm_compute. reflexivity. Qed.
(* The members the text of the kernel calls on a marked object, and how often;
   it calls no other. The constructor and the destructor are called at the
   declarations, and the conversion where an object is handed over
   (kernel_census). *)
Definition calls_of (i : positive) : nat :=
  count (fun s => match s with Called j => Pos.eqb i j | _ => false end).
Definition members_called : list (role * list bool * nat) :=
  filter (fun x => Nat.ltb 0 (snd x))
    (map (fun x => (mark_role (snd x), mark_takes (snd x), calls_of (fst x))) (mk_members kernel_marks)).
Theorem kernel_calls : members_called =
  [(Method "size", [], 7); (Index, [false], 1); (Method "reserve", [false], 1); (Method "push_back", [false], 6);
   (Method "push_back", [true], 1); (Method "pop_back", [], 6); (Method "clear", [], 1)].
Proof. vm_compute. reflexivity. Qed.

(* Of the two members named push_back an lvalue takes the one whose parameter
   is no rvalue reference and an rvalue the other, as C++ chooses
   ([over.ics.rank]/3.2.3). *)
Definition taken_by (c m : string) (forms : list bool) : option (list bool) :=
  match chosen kernel_marks c (Method m) forms with
  | Some i => match mark_at kernel_marks i with Some mk => Some (mark_takes mk) | None => None end
  | None => None
  end.
Theorem kernel_push_back :
  taken_by "FrameBuffer" "push_back" [false] = Some [false] /\ taken_by "FrameBuffer" "push_back" [true] = Some [true].
Proof. vm_compute. split; reflexivity. Qed.

(* The arguments of the members called on a marked object, as written: a
   member of what a pointer points to or of a named object, which is a place,
   or a call of size(), an arithmetic result or a braced temporary, which is a
   value. Any other call stops here: one that returns a reference is a place. *)
Definition kernel_arguments : list expr := Eval vm_compute in program_arguments kernel_marks kernel_functions.
Definition plain_argument (e : expr) : bool :=
  match e with
  | EArrow _ _ | EMember (EId _ _) _ => negb (written_rvalue e)
  | ECall (EMember _ m) [] => String.eqb m "size" && written_rvalue e
  | EBin _ _ _ | EBraced _ _ => written_rvalue e
  | _ => false
  end.
Theorem kernel_arguments_plain : forallb plain_argument kernel_arguments = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ------------------------------------------------------------------------ *)
(* Where a marked class is named.                                            *)

(* The places above are found by the names of the objects and by the parameters
   that take one. An object that has no such name would be missed: a temporary
   made for no parameter, the result of a function, a member of another object,
   a global, one behind an alias, a pointer or a container. The text of the
   kernel has none: it names a marked class only as the type of a name it
   declares, of the class or of a reference to it. And a marked class is found
   by its name as it is written: the text of the kernel writes it in no other
   way (with a namespace in front), and calls nothing else by it (a parameter of
   a template, an alias, another class or an enumeration). Nor does it call a
   member of the class by its number, which only a mark does (number_text). *)
Fixpoint ends_with (s p : string) : bool :=
  String.eqb s p || match s with EmptyString => false | String _ s => ends_with s p end.
Section Types.
Variable M : marks.
Variable sc : scope.
(* A name that is a marked class, also with namespaces in front. *)
Definition names_marked (n : string) : bool :=
  existsb (fun c => String.eqb n c || ends_with n ("::" ++ c)) (mk_classes M).
(* A type that has a marked class in it, or the type of a marked name. *)
Fixpoint mentions (t : cty) {struct t} : bool :=
  match t with
  | TyName n args =>
      names_marked n ||
      (fix any (l : list cty) : bool := match l with [] => false | a :: l => mentions a || any l end) args
  | TyConst t | TyRef t | TyRRef t | TyPtr t | TyPack t => mentions t
  | TyDecl y => match declared_class M sc y with Some _ => true | None => false end
  | TyNum _ | TyAuto => false
  end.
Definition foreign (t : cty) : bool := negb (mentions t).
(* The type of a name: a marked class whose arguments have none in them, a
   reference to one, or a type without one. *)
Fixpoint binder_plain (t : cty) {struct t} : bool :=
  match t with
  | TyName n args => if member_of n (mk_classes M) then forallb foreign args else foreign t
  | TyConst t | TyRef t | TyRRef t => binder_plain t
  | _ => foreign t
  end.
Fixpoint expr_plain (e : expr) {struct e} : bool :=
  let all := fix all (es : list expr) : bool :=
    match es with [] => true | e :: es => expr_plain e && all es end in
  match e with
  | EId x targs => negb (names_marked x) && forallb foreign targs
  | EFunction i => plain_number M i
  | EMethod a _ _ i => plain_number M i && expr_plain a
  | EMember a _ | EArrow a _ | EUn _ a | EExpand a => expr_plain a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_plain a && expr_plain b
  | ECall f es => expr_plain f && all es
  | EBraced t es => foreign t && all es
  | EList es => all es
  | ECond c a b => expr_plain c && expr_plain a && expr_plain b
  | ECast t a => foreign t && expr_plain a
  | ELambda _ ps r body =>
      forallb (fun p => binder_plain (par_type p)) ps && match r with Some t => foreign t | None => true end
      && stmt_plain body
  | _ => true
  end
with stmt_plain (s : stmt) {struct s} : bool :=
  let all := fix all (es : list expr) : bool :=
    match es with [] => true | e :: es => expr_plain e && all es end in
  let init_plain (i : init) : bool :=
    match i with INone => true | IEq e => expr_plain e | IParen es | IBrace es => all es end in
  let condition_plain (c : condition) : bool :=
    match c with CExpr e => expr_plain e | CDecl t _ e => binder_plain t && expr_plain e end in
  match s with
  | SSeq a b => stmt_plain a && stmt_plain b
  | SBlock a => stmt_plain a
  | SExpr e => expr_plain e
  | SDecl t _ i => binder_plain t && init_plain i
  | SBind t _ e => foreign t && expr_plain e
  | SUsing x t => negb (names_marked x) && foreign t
  | SReturn (Some e) | SThrow (Some e) => expr_plain e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_plain first && condition_plain c && stmt_plain a && stmt_plain b
  | SWhile c a => condition_plain c && stmt_plain a
  | SFor first c e a => stmt_plain first && expr_plain c && expr_plain e && stmt_plain a
  | SForRange t _ e a => binder_plain t && expr_plain e && stmt_plain a
  | SSwitch e groups =>
      expr_plain e && (fix cases (gs : list (list label * stmt)) : bool :=
        match gs with
        | [] => true
        | (ls, a) :: gs =>
            (fix labels (ls : list label) : bool :=
               match ls with [] => true | LCase e :: ls => expr_plain e && labels ls | LDefault :: ls => labels ls end) ls
            && stmt_plain a && cases gs
        end) groups
  | STry a handlers =>
      stmt_plain a && (fix catches (hs : list (option cty * stmt)) : bool :=
        match hs with
        | [] => true
        | (t, a) :: hs => match t with Some t => foreign t | None => true end && stmt_plain a && catches hs
        end) handlers
  | _ => true
  end.
Definition init_plain (i : init) : bool :=
  match i with INone => true | IEq e => expr_plain e | IParen es | IBrace es => forallb expr_plain es end.
End Types.
Definition function_plain (M : marks) (f : func) : bool :=
  let sc := scope_of f in
  forallb (fun x => negb (names_marked M x)) (sc_templates sc)
  && forallb (fun p => binder_plain M sc (par_type p)) (fn_params f) && foreign M sc (fn_return f)
  && forallb (fun d => match d with Some e => expr_plain M sc e | None => true end) (fn_defaults f)
  && forallb (fun i => init_plain M sc (snd i)) (fn_inits f)
  && match fn_body f with Some body => stmt_plain M sc body | None => true end.
(* A scope that declares nothing: for the types written outside a function. *)
Definition nowhere : scope := Scope [] "" "" [].
Definition program_plain (M : marks) (P : program) (functions : list (positive * func)) : bool :=
  forallb (fun x => member_of (fn_class (snd x)) (mk_classes M) || function_plain M (snd x)) functions
  && forallb (fun c => member_of (cls_name c) (mk_classes M) ||
       negb (names_marked M (cls_name c)) && forallb (fun x => negb (names_marked M x)) (cls_template c) &&
       forallb (fun x => foreign M nowhere (fld_type x) && init_plain M nowhere (fld_init x)) (cls_fields c ++ cls_statics c))
       (prg_classes P)
  && forallb (fun e => negb (names_marked M (enum_name e))) (prg_enums P)
  && forallb (fun g => foreign M nowhere (var_type g) && init_plain M nowhere (var_init g)) (prg_variables P)
  && forallb (fun a => negb (names_marked M (fst a)) && foreign M nowhere (snd a)) (prg_aliases P).
Theorem kernel_types_plain : program_plain kernel_marks kernel_program kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* The functions called where the text names none: the operators of its classes
   and their destructors. *)
Theorem kernel_operators_plain :
  forallb (fun x => plain_number kernel_marks (snd x))
    (functors kernel_tables ++ stars kernel_tables ++ arrows kernel_tables ++ casts kernel_tables ++ destructors kernel_tables)
  = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
