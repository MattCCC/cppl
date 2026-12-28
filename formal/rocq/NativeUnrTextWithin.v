(* How many calls nest in one call of a function, counted on its text, and the
   proof that the machine nests no more: NativeUnrProgram's induction over the
   syntax, with a bound (NativeUnrProgramWithin has the parts).

   The machine calls a function by its number, a member of a marked class by its
   number too, and a lambda. What c bounds is a call of a function and all below
   it. stmt_calls counts the others that may wait for their end at the same time
   in one run of a statement, the last of them possibly calling a function:
   - a member of a marked class is one (member_calls), an object of such a class
     has a constructor and a destructor (SDecl), an entry of a function may
     convert an argument to a std::span (function_calls);
   - a member of the ordered table is one, wherever the text enters it
     (here_calls, given_calls_of);
   - a lambda is one more than its body (ELambda). Where it is given a name, a
     call of that name counts it (ECall). So a lambda that calls another one
     counts one more than that one, and lambdas that do not call each other take
     turns. What follows a declaration finds the name and its count
     (names_after). Of a name that is given twice the larger one is taken
     (calls_named);
   - operands, branches, loops and handlers take turns: the largest counts.

   A lambda that is given to itself has no such number, so the texts of
   realizes_run_function have none (selfless_function). For a function that
   declares one, realizes_run_given counts it once for every unrolling
   (given_calls); NativeUnrValid says how many are needed. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations NativeCxxDepth
  NativeCxxProgramDepth NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrNesting NativeUnrWithin NativeUnrOrderWithin
  NativeUnrProgramWithin.
From CppL Require NativeUnrLibrary NativeUnrMarks NativeUnrSource NativeUnrOrder NativeUnrTurns.
Module Marks := NativeUnrMarks.
Module Order := NativeUnrOrder.
Module Base := NativeUnrProgram.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The count.                                                                *)

Fixpoint largest (ns : list nat) : nat := match ns with [] => 0 | n :: ns => Nat.max n (largest ns) end.
Definition one_of {A} (o : option A) : nat := match o with Some _ => 1 | None => 0 end.

(* The lambdas that have a name, and what each counts. *)
Local Abbreviation counted := (list (string * nat)).
Fixpoint calls_named (ns : counted) (x : string) : nat :=
  match ns with [] => 0 | (y, n) :: ns => if String.eqb y x then Nat.max n (calls_named ns x) else calls_named ns x end.

(* A name that the function declares of a marked class, or a table. *)
Definition here_calls (here : bool) : nat := if here then 1 else 0.
Definition member_calls (Mk : Marks.marks) (sc : scope) (e : expr) : nat :=
  Nat.max (here_calls (Marks.table_here Mk sc e)) match e with EId x _ => one_of (Marks.declared_class Mk sc x) | _ => 0 end.
(* An object that leaves by the move constructor of the table in it. *)
Definition given_calls_of (Mk : Marks.marks) (sc : scope) (e : expr) : nat :=
  match e with EId x _ => here_calls (Marks.given_here Mk sc x) | _ => 0 end.
Fixpoint expr_calls (Mk : Marks.marks) (sc : scope) (ns : counted) (e : expr) {struct e} : nat :=
  match e with
  | EArrow a _ => Nat.max (here_calls (Marks.iterator_here Mk sc a)) (expr_calls Mk sc ns a)
  | EMember a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expr_calls Mk sc ns a
  | EIndex a b => Nat.max (member_calls Mk sc a) (Nat.max (expr_calls Mk sc ns a) (expr_calls Mk sc ns b))
  | EAssign a b | EOpAssign _ a b | EBin _ a b => Nat.max (expr_calls Mk sc ns a) (expr_calls Mk sc ns b)
  | ECall f es => Nat.max (match f with EMember a _ => member_calls Mk sc a | EId x _ => calls_named ns x
                              | EFunction i => here_calls (existsb (fun b => b) (Marks.spans_of Mk i)) | _ => 0 end)
      (Nat.max (expr_calls Mk sc ns f) (largest (map (expr_calls Mk sc ns) es)))
  | EBraced _ es | EList es => largest (map (expr_calls Mk sc ns) es)
  | ECond x a b => Nat.max (expr_calls Mk sc ns x) (Nat.max (expr_calls Mk sc ns a) (expr_calls Mk sc ns b))
  | ELambda _ _ _ b => S (stmt_calls Mk sc ns b)
  | _ => 0
  end
with stmt_calls (Mk : Marks.marks) (sc : scope) (ns : counted) (s : stmt) {struct s} : nat :=
  match s with
  | SSeq a b => Nat.max (stmt_calls Mk sc ns a) (stmt_calls Mk sc (names_after Mk sc ns a) b)
  | SBlock a => stmt_calls Mk sc ns a
  | SExpr e | SBind _ _ e => expr_calls Mk sc ns e
  | SReturn (Some e) => Nat.max (given_calls_of Mk sc e) (expr_calls Mk sc ns e)
  | SDecl t _ i => Nat.max (one_of (Text.constructed_class Mk t i)) (init_calls Mk sc ns i)
  | SReturnList es => largest (map (expr_calls Mk sc ns) es)
  | SIf _ f x a b => Nat.max (stmt_calls Mk sc ns f) (Nat.max (condition_calls Mk sc (names_after Mk sc ns f) x)
      (Nat.max (stmt_calls Mk sc (names_after Mk sc ns f) a) (stmt_calls Mk sc (names_after Mk sc ns f) b)))
  | SWhile x a => Nat.max (condition_calls Mk sc ns x) (stmt_calls Mk sc ns a)
  | SFor f x e a => Nat.max (stmt_calls Mk sc ns f) (Nat.max (expr_calls Mk sc (names_after Mk sc ns f) x)
      (Nat.max (expr_calls Mk sc (names_after Mk sc ns f) e) (stmt_calls Mk sc (names_after Mk sc ns f) a)))
  | SForRange _ _ e a => Nat.max (here_calls (Marks.table_here Mk sc e)) (Nat.max (expr_calls Mk sc ns e) (stmt_calls Mk sc ns a))
  | SSwitch e gs => Nat.max (expr_calls Mk sc ns e) (largest (map (fun g => stmt_calls Mk sc ns (snd g)) gs))
  | STry a hs => Nat.max (stmt_calls Mk sc ns a) (largest (map (fun h => stmt_calls Mk sc ns (snd h)) hs))
  | _ => 0
  end
(* The names where ns are found and the statement has run, in the scope it
   stands in. *)
with names_after (Mk : Marks.marks) (sc : scope) (ns : counted) (s : stmt) {struct s} : counted :=
  match s with
  | SSeq a b => names_after Mk sc (names_after Mk sc ns a) b
  | SDecl _ x (IEq (ELambda _ _ _ b)) => (x, S (stmt_calls Mk sc ns b)) :: ns
  | _ => ns
  end
with init_calls (Mk : Marks.marks) (sc : scope) (ns : counted) (i : init) {struct i} : nat :=
  match i with INone => 0 | IEq e => expr_calls Mk sc ns e | IParen es | IBrace es => largest (map (expr_calls Mk sc ns) es) end
with condition_calls (Mk : Marks.marks) (sc : scope) (ns : counted) (x : condition) {struct x} : nat :=
  match x with CExpr e | CDecl _ _ e => expr_calls Mk sc ns e end.
(* Default arguments and the initializers of members find no such name. *)
Definition default_calls (Mk : Marks.marks) (sc : scope) (o : option expr) : nat :=
  match o with Some e => expr_calls Mk sc [] e | None => 0 end.

(* The bound of a lambda, by its name: b, and what the names count for it. *)
Definition beyond (b : nat) (ns : counted) (x : string) : nat := b + calls_named ns x.
Lemma beyond_more : forall b b' ns x, b <= b' -> beyond b ns x <= beyond b' ns x.
Proof. intros b b' ns x Le. unfold beyond. lia. Qed.
Lemma names_kept : forall Mk sc s b ns x, beyond b ns x <= beyond b (names_after Mk sc ns s) x.
Proof.
  intros Mk sc s. induction s as [|a IHa a' IHa'| | |t y i| | | | | | | | | | | | | |]; intros ? ? ?; try exact (le_n _); cbn [names_after].
  - eapply Nat.le_trans; [apply IHa | apply IHa'].
  - destruct i as [|e| |]; try exact (le_n _). destruct e; try exact (le_n _).
    unfold beyond. cbn [calls_named]. destruct (String.eqb _ _); lia.
Qed.

(* No lambda is given to itself: none is declared whose first parameter is
   `self`, which is how the evaluator and the machine tell one. *)
Definition given_to_itself (i : init) : bool :=
  match i with IEq (ELambda _ (Param _ y :: _) _ _) => String.eqb y "self" | _ => false end.
Fixpoint selfless_expr (e : expr) : bool :=
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => selfless_expr a
  | EIndex a b | EAssign a b | EOpAssign _ a b | EBin _ a b => selfless_expr a && selfless_expr b
  | ECall f es => selfless_expr f && forallb selfless_expr es
  | EBraced _ es | EList es => forallb selfless_expr es
  | ECond x a b => selfless_expr x && selfless_expr a && selfless_expr b
  | ELambda _ _ _ b => selfless_stmt b
  | _ => true
  end
with selfless_stmt (s : stmt) : bool :=
  match s with
  | SSeq a b => selfless_stmt a && selfless_stmt b
  | SBlock a => selfless_stmt a
  | SExpr e | SBind _ _ e | SReturn (Some e) => selfless_expr e
  | SDecl _ _ i => negb (given_to_itself i) && selfless_init i
  | SReturnList es => forallb selfless_expr es
  | SIf _ f x a b => selfless_stmt f && selfless_condition x && selfless_stmt a && selfless_stmt b
  | SWhile x a => selfless_condition x && selfless_stmt a
  | SFor f x e a => selfless_stmt f && selfless_expr x && selfless_expr e && selfless_stmt a
  | SForRange _ _ e a => selfless_expr e && selfless_stmt a
  | SSwitch e gs => selfless_expr e && forallb (fun g => selfless_stmt (snd g)) gs
  | STry a hs => selfless_stmt a && forallb (fun h => selfless_stmt (snd h)) hs
  | _ => true
  end
with selfless_init (i : init) : bool :=
  match i with INone => true | IEq e => selfless_expr e | IParen es | IBrace es => forallb selfless_expr es end
with selfless_condition (x : condition) : bool := match x with CExpr e | CDecl _ _ e => selfless_expr e end.
Definition selfless_default (o : option expr) : bool := match o with Some e => selfless_expr e | None => true end.
(* The parts of a function besides its body: the default arguments, and the
   initializers of the members where it is a constructor. *)
Definition selfless_around (N : names) (f : func) : bool :=
  forallb selfless_default (fn_defaults f) && forallb (fun i => selfless_init (snd i)) (fn_inits f)
  && forallb (fun x => selfless_init (fld_init x)) (fields_of_class N (fn_class f)).
Definition selfless_function (N : names) (f : func) : bool :=
  match fn_body f with Some b => selfless_stmt b | None => true end && selfless_around N f.

(* A function whose body counts n: an entry of it may convert an argument, one
   call. *)
Definition around_calls (N : names) (Mk : Marks.marks) (n : nat) (f : func) : nat :=
  let sc := scope_of f in
  Nat.max 1 (Nat.max n (Nat.max (largest (map (default_calls Mk sc) (fn_defaults f)))
    (Nat.max (largest (map (fun i => init_calls Mk sc [] (snd i)) (fn_inits f)))
      (largest (map (fun x => init_calls Mk sc [] (fld_init x)) (fields_of_class N (fn_class f))))))).
Definition function_calls (N : names) (Mk : Marks.marks) (f : func) : nat :=
  around_calls N Mk (match fn_body f with Some b => stmt_calls Mk (scope_of f) [] b | None => 0 end) f.

(* A function whose body declares objects, then a lambda that is given to
   itself, and then goes on (NativeUnrTurns.run_given); n unrollings of the
   lambda are n times the calls of one. *)
Definition given_function (N : names) (f : func) : bool :=
  match fn_body f with
  | Some (SBlock (SSeq first (SSeq (SDecl _ _ (IEq (ELambda _ (Param _ y :: _) _ body))) last))) =>
      String.eqb y "self" && selfless_stmt first && selfless_stmt body && selfless_stmt last
  | _ => false
  end && selfless_around N f && String.eqb (fn_class f) "" && negb (fn_noexcept f).
Definition given_calls (N : names) (Mk : Marks.marks) (n : nat) (f : func) : nat :=
  let sc := scope_of f in
  around_calls N Mk (match fn_body f with
    | Some (SBlock (SSeq first (SSeq (SDecl _ _ (IEq (ELambda _ (_ :: _) _ body))) last))) =>
        let ns := names_after Mk sc [] first in
        Nat.max (stmt_calls Mk sc [] first) (n * S (stmt_calls Mk sc ns body) + stmt_calls Mk sc ns last)
    | _ => 0 end) f.

(* ------------------------------------------------------------------------ *)
(* The induction.                                                            *)

Section Program.
(* As in NativeUnrProgram. *)
Variables platform_ evaluator : platform.
Hypothesis alike : forall op i ds, serve evaluator op i ds = serve platform_ op i ds.
Variable most : nat.
Hypothesis two : 2 <= most.
Hypothesis skips : forall n, most <= turn evaluator n.
Hypothesis ordered_alike : forall X m (xs : list X) n, m <= most ->
  ordered m (turn evaluator n) xs = ordered m (turn platform_ n) xs.
Variable enter : positive -> list rv -> command.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable Mk : Marks.marks.
Local Abbreviation open := (Text.lambda_body N global layout T Mk).
Variable near : nat.
Local Abbreviation realizes := (realizes_in platform_ enter open near).
Variable call : positive -> list rv -> exec rv.
Variable c : nat.
Hypothesis calls : forall i code args, realizes c (call i args) (Text.call (Marks.variant (Marks.mk_limit Mk) i code) args).
Hypothesis marked : forall i mk args, Marks.mark_at Mk i = Some mk ->
  enter i args = Text.member_program layout T Mk i mk args Return.
Hypothesis tabled : forall i u args, Marks.table_at Mk i = Some u ->
  enter i args = Text.table_program layout T Mk i u args Return.

Local Abbreviation links_in b ns := (linked platform_ enter N global layout T Mk near (beyond b ns)).
Local Abbreviation continues_in w b ns := (continues platform_ enter N global layout T Mk near w (beyond b ns)).
Local Abbreviation operands_in := (same_operands platform_ enter N global layout T Mk near).
Local Abbreviation operand_in := (same_operand platform_ enter N global layout T Mk near).
Local Abbreviation eval := (eval N global layout evaluator T call).
Local Abbreviation exec_stmt := (exec_stmt N global layout evaluator T call).
Local Abbreviation init_value := (init_value N global layout evaluator T call).
Local Abbreviation test := (test N global layout evaluator T call).
Local Abbreviation closure := (closure N global layout evaluator T call).
Local Abbreviation eval' := (Text.eval N global layout T Mk).
Local Abbreviation exec_stmt' := (Text.exec_stmt N global layout T Mk).
Local Abbreviation init_value' := (Text.init_value N global layout T Mk).
Local Abbreviation test' := (Text.test N global layout T Mk).
Hint Resolve realizes_field_access : nested.

(* What a part needs is said once for all bounds and all names: where a lambda
   is realized within b and what ns counts for its name, and c is no more than b,
   the part is realized within b and what it counts under ns. What follows a
   statement finds the names that the statement leaves (names_after). *)
Definition evaluates (e : expr) : Prop := plain_expr most e = true -> selfless_expr e = true -> forall sc env ls ns b w,
  links_in b ns env ls -> c <= b -> b + expr_calls Mk sc ns e <= w -> realizes w (eval sc env e) (eval' sc ls e).
Definition executes (s : stmt) : Prop := plain_stmt most s = true -> selfless_stmt s = true -> forall sc kind current env ls k k' ns b w,
  links_in b ns env ls -> c <= b -> b + stmt_calls Mk sc ns s <= w -> continues_in w b (names_after Mk sc ns s) k k' ->
  realizes w (exec_stmt sc kind current env s k) (exec_stmt' sc kind current ls s k').
Definition initializes (i : init) : Prop := plain_init most i = true -> selfless_init i = true -> forall sc env ls t ns b w,
  links_in b ns env ls -> c <= b -> b + init_calls Mk sc ns i <= w -> realizes w (init_value sc env t i) (init_value' sc ls t i).
Definition tests (x : condition) : Prop := plain_condition most x = true -> selfless_condition x = true -> forall sc env ls k k' ns b w,
  links_in b ns env ls -> c <= b -> b + condition_calls Mk sc ns x <= w -> (forall env ls y, links_in b ns env ls -> realizes w (k env y) (k' ls y)) ->
  realizes w (test sc env x k) (test' sc ls x k').
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\ match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (x : condition) : Prop := tests x /\ match x with CExpr e => evaluates e | _ => True end.

Ltac split_plain :=
  repeat match goal with
  | H : _ && _ = true |- _ => let A := fresh "C" in let B := fresh "C" in apply andb_prop in H as [A B]
  end.
Ltac count := cbn [expr_calls stmt_calls names_after init_calls condition_calls default_calls largest map] in *.
Ltac close := first [eassumption | lia].
(* A part, by what is known of it. *)
Ltac part H := eapply H; [close | close | close | close | lia].

Lemma all_evaluate : forall es sc env ls ns b w, Forall evaluates es -> forallb (plain_expr most) es = true -> forallb selfless_expr es = true ->
  links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) es) <= w -> Forall (fun e => realizes w (eval sc env e) (eval' sc ls e)) es.
Proof.
  intros es sc env ls ns b w F. induction F as [|e es He F IH]; intros C Sf SE Low Fits; [constructor|]. cbn [forallb map largest] in *. split_plain.
  constructor; [part He | apply IH; close].
Qed.
Lemma operand_realized : forall e sc env ls w m, realizes w m (eval' sc ls e) ->
  operand_in w (operand_of N global T sc env e m) (Text.operand_of e (Text.rests N global layout T sc ls e) (eval' sc ls e)).
Proof.
  intros e sc env ls w m M. split; [reflexivity|]. split; [exact M|]. cbn [operand_of spent Text.operand_of L.spends]. split; [|split].
  - apply Forall_forall. intros x H. apply in_map_iff in H as [y [<- _]]. apply silent_object.
  - destruct (moved_names e); reflexivity.
  - exact (Order.rests_settled N global layout T Mk sc ls e).
Qed.
Lemma roles_realized : forall es sc env ls ns b w, Forall evaluates es -> forallb (plain_expr most) es = true -> forallb selfless_expr es = true ->
  links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) es) <= w ->
  operands_in w (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es)
    (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es).
Proof.
  intros es sc env ls ns b w F. induction F as [|e es He F IH]; intros C Sf SE Low Fits; [constructor|]. cbn [forallb map largest] in *. split_plain.
  cbn [roles_in Text.roles_in]. rewrite (Base.linked_drops _ _ _ _ _ _ _ _ _ _ e (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE)).
  destruct (drops_self env e); [apply IH; close|]. constructor; [apply operand_realized; part He | apply IH; close].
Qed.
Lemma initial_roles_realized : forall es sc env ls ns b w, Forall evaluates es -> forallb (plain_expr most) es = true ->
  forallb selfless_expr es = true -> links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) es) <= w ->
  operands_in w (initial_roles (fun e => operand_of N global T sc env e (eval sc env e)) es)
    (Text.roles_in (fun _ => false) (Text.rests N global layout T sc ls) (eval' sc ls) es).
Proof.
  intros es sc env ls ns b w F. induction F as [|e es He F IH]; intros C Sf SE Low Fits; [constructor|]. cbn [forallb map largest] in *. split_plain.
  cbn [initial_roles Text.roles_in]. constructor; [apply operand_realized; part He | apply IH; close].
Qed.
Lemma operands_realized : forall w A b us vs, operands_in w us vs -> List.length us <= most -> forall (k : list rv -> exec A) k',
  (forall rs, realizes w (k rs) (k' rs)) -> realizes w (operands evaluator b us k) (L.operands b vs k').
Proof. intros. eapply realizes_operands; eassumption. Qed.
Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.

Lemma realizes_inner : forall sc kind current env ls s ns b w, executes s -> plain_stmt most s = true -> selfless_stmt s = true ->
  links_in b ns env ls -> c <= b -> b + stmt_calls Mk sc ns s <= w ->
  realizes w (exec_stmt sc kind current env s (fun _ => ret CNext)) (exec_stmt' sc kind current ls s (fun _ => L.done CNext)).
Proof. intros sc kind current env ls s ns b w H C Sf SE Low Fits. eapply H; [close.. |]. intros ? ? ?. apply realizes_ret. Qed.
Lemma realizes_body : forall sc kind s env ls ns b w, executes s -> plain_stmt most s = true -> selfless_stmt s = true ->
  links_in b ns env ls -> c <= b -> b + stmt_calls Mk sc ns s <= w ->
  realizes w (x <- exec_stmt sc kind None env s (fun _ => ret CNext) ; returned kind x) (Text.body_in N global layout T Mk sc kind s ls).
Proof.
  intros sc kind s env ls ns b w H C Sf SE Low Fits. unfold Text.body_in.
  apply realizes_sequel; [eapply realizes_inner; close | intros x; apply realizes_returned].
Qed.
Lemma realizes_closure : forall s sc kind ps args env ls ns b w, executes s -> plain_stmt most s = true -> selfless_stmt s = true ->
  links_in b ns env ls -> c <= b -> b + S (stmt_calls Mk sc ns s) <= w ->
  realizes w (closure sc kind ps s env args) (Text.apply (Lambda false sc kind ps s ls) args).
Proof.
  intros s sc kind ps args env ls ns b w H C Sf SE Low Fits. apply (realizes_more _ _ _ _ (S (b + stmt_calls Mk sc ns s))); [lia|].
  apply (realizes_apply _ _ _ _ _ _ _ _ (Text.lambda_program N global layout T Mk (Lambda false sc kind ps s ls) args)); [|reflexivity].
  eapply realizes_bind_params; [exact alike | exact SE |]. intros e e' He. eapply realizes_body; close.
Qed.
(* A lambda that is passed to itself, unrolled n times: each time one call and
   the calls of its body. *)
Lemma realizes_turns : forall s sc kind ps env ls ns b, executes s -> plain_stmt most s = true -> selfless_stmt s = true ->
  links_in b ns env ls -> c <= b -> forall n args,
  realizes (b + n * S (stmt_calls Mk sc ns s)) (unrolled n (fun self => closure sc kind ps s (("self"%string, BFun self) :: env)) args)
    (Text.apply (Lambda true sc kind ps s ls) args).
Proof.
  intros s sc kind ps env ls ns b H C Sf SE Low. apply (realizes_unrolled _ _ _ _ b (stmt_calls Mk sc ns s)
    (fun self => closure sc kind ps s (("self"%string, BFun self) :: env)) (Text.apply (Lambda true sc kind ps s ls))).
  intros d self Le Same args.
  apply (realizes_apply _ _ _ _ _ _ _ _ (Text.lambda_program N global layout T Mk (Lambda true sc kind ps s ls) args)); [|reflexivity].
  eapply realizes_bind_params with (b := beyond d ns); [exact alike | |].
  - apply linked_cons; [intros bs; eapply realizes_more; [|exact (Same bs)]; unfold beyond; lia|].
    eapply linked_more; [|exact SE]. intros x. exact (beyond_more _ _ ns x Le).
  - intros e e' He. eapply realizes_body; close.
Qed.

Ltac no_rule := try lazymatch goal with |- realizes_in _ _ _ _ _ undefined _ => apply realizes_undefined end.
Ltac piece :=
  match goal with
  | IH : evaluates ?e |- realizes_in _ _ _ _ _ (NativeCxxSemantics.eval _ _ _ _ _ _ ?sc ?env ?e) _ => part IH
  | IH : expression ?e |- realizes_in _ _ _ _ _ (NativeCxxSemantics.eval _ _ _ _ _ _ ?sc ?env ?e) _ => part (proj1 IH)
  | |- realizes_in _ _ _ _ _ (take_arm _ _ _ _) _ => apply realizes_take_arm
  | |- realizes_in _ _ _ _ _ (then_ _ _) _ => apply realizes_then
  | |- realizes_in _ _ _ _ _ (repeat _ _ _) _ => apply realizes_repeat
  end.
Ltac pieces := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with nested] | piece | realize_step]).
Ltac begin_expression :=
  let C := fresh "C" in let Sf := fresh "C" in
  intros C Sf sc env ls ns b w SE Low Fits; cbn [plain_expr] in C; cbn [selfless_expr] in Sf; count; split_plain;
  assert (Wide : c <= w) by lia.
Ltac begin_statement :=
  let C := fresh "C" in let Sf := fresh "C" in
  intros C Sf sc kind current env ls k k' ns b w SE Low Fits K;
  assert (K0 : continues_in w b ns k k') by (intros ? ? ?; apply K; eapply linked_more; [|eassumption]; intros ?; apply names_kept);
  cbn [plain_stmt plain_init plain_expr plain_condition] in C;
  cbn [selfless_stmt selfless_init selfless_expr selfless_condition] in Sf; count; split_plain;
  assert (Wide : c <= w) by lia.
Ltac look_up H :=
  let A := fresh "A" in
  match type of H with linked _ _ _ _ _ _ _ _ ?b ?env ?ls =>
    match goal with |- context [assoc ?x ls] =>
      pose proof (linked_assoc _ _ _ _ _ _ _ _ _ _ _ H x) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x ls) as [[]|]; cbn [matched] in A;
      try contradiction; try (destruct A); subst
    end
  end.

Lemma instances_realized : forall fs sc env ls ns b w, Forall expression fs -> forallb (plain_expr most) fs = true -> forallb selfless_expr fs = true ->
  links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) fs) <= w ->
  Forall2 (fun f f' => forall p, realizes w (f p) (f' p)) (instances N global layout evaluator T call sc env fs) (map (Text.instance N sc ls) fs).
Proof.
  intros fs sc env ls ns b w He. induction He as [|f fs Hf He IH]; intros C Sf SE Low Fits; [constructor|]. cbn [forallb map largest] in *. split_plain.
  specialize (IH ltac:(assumption) ltac:(assumption) SE Low ltac:(lia)).
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r s| |]; cbn [instances map]; (constructor; [|exact IH]);
    try (intros ?; apply realizes_undefined).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. cbn [plain_expr selfless_expr] in *. count. cbn [Text.instance]. unfold Text.lambda_result.
  change (match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end) with (result_of N sc r).
  destruct (result_of N sc r) as [rk|]; intros p; [|apply realizes_undefined].
  eapply realizes_closure; close.
Qed.
Lemma visit_realized : forall es sc env ls ns b w, Forall expression es -> forallb (plain_expr most) es = true -> forallb selfless_expr es = true ->
  links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) es) <= w ->
  realizes w (visit_call N global layout evaluator T call sc env es) (match es with
    | a :: fs => L.sequel (eval' sc ls a) (fun x => Text.visit_instances (map (Text.instance N sc ls) fs) x)
    | [] => L.fault Library end).
Proof.
  intros es sc env ls ns b w He C Sf SE Low Fits. unfold visit_call. destruct es as [|a fs]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. cbn [forallb map largest] in *. split_plain. apply realizes_sequel; [part (proj1 Ha)|]. intros x.
  apply realizes_visit. eapply instances_realized; close.
Qed.
Lemma merge_realized : forall es sc env ls ns b w, Forall expression es -> forallb (plain_expr most) es = true -> forallb selfless_expr es = true ->
  links_in b ns env ls -> c <= b -> b + largest (map (expr_calls Mk sc ns) es) <= w ->
  realizes w (merge_call N global layout evaluator T call sc env es) (match es with
    | [a; a'; o; ELambda _ ps _ body] =>
        L.sequel (eval' sc ls a) (fun x => L.sequel (eval' sc ls a') (fun y => L.sequel (eval' sc ls o) (fun z =>
          L.merge (fun p q => L.sequel (Text.apply (Lambda false sc (ByValue (RInt KBool)) ps body ls) [RLoc p; RLoc q])
            (fun r => Text.truth (casts T) r)) x y z)))
    | _ => L.fault Library end).
Proof.
  intros es sc env ls ns b w He C Sf SE Low Fits. unfold merge_call. destruct es as [|a [|a' [|o [|[] [|e es]]]]]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl. cbn [forallb plain_expr selfless_expr] in *. count. split_plain.
  assert (Wide : c <= w) by lia.
  apply realizes_sequel; [part (proj1 Ha)|]. intros x. apply realizes_sequel; [part (proj1 Hb)|]. intros y.
  apply realizes_sequel; [part (proj1 Ho)|]. intros z.
  apply (realizes_merge platform_ evaluator alike). intros p q. apply realizes_sequel; [eapply realizes_closure; close|].
  intros r. eapply realizes_truth; eassumption.
Qed.
(* A name of a marked class is counted where the machine finds one. *)
Lemma object_counted : forall sc ls o k, Text.object_class Mk sc ls o = Some k -> member_calls Mk sc o = 1.
Proof.
  intros sc ls o k H. destruct o; try discriminate H. unfold member_calls. cbn [Text.object_class] in *.
  destruct (assoc _ ls) as [[]|]; try discriminate H; rewrite H; destruct (Marks.table_here _ _ _); reflexivity.
Qed.
(* A table, an iterator of one and an object with one in it are counted where
   the machine finds one. *)
Lemma here_counted : forall here b n w, b + Nat.max (here_calls here) n <= w -> here = true -> S b <= w.
Proof. intros here b n w Fits ->. cbn [here_calls] in Fits. lia. Qed.
Lemma member_counted : forall sc o b n w, b + Nat.max (member_calls Mk sc o) n <= w -> Marks.table_here Mk sc o = true -> S b <= w.
Proof. intros sc o b n w Fits H. unfold member_calls in Fits. rewrite H in Fits. cbn [here_calls] in Fits. lia. Qed.
Lemma call_realized : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He. begin_expression.
  assert (Args : forall (k : list rv -> exec rv) k', (forall rs, realizes w (k rs) (k' rs)) ->
    realizes w (operands evaluator false (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es) k)
      (L.operands false (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es) k')).
  { intros k k' K. apply operands_realized; [eapply roles_realized; [exact (all_expressions _ He) | close.. | lia] | apply roles_short; assumption | exact K]. }
  assert (Units : forall code modes, forall (k : list rv -> exec rv) k', (forall n, code = Some n -> 1 <= w) -> (forall rs, realizes w (k rs) (k' rs)) ->
    realizes w (argument_units evaluator layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es) k)
      (Text.parameter_units layout Mk code modes (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es) k')).
  { intros code modes k k' B K.
    apply (corresponding_units platform_ evaluator alike most two skips ordered_alike enter N global layout T Mk near marked w);
      [exact B | eapply roles_realized; [exact (all_expressions _ He) | close.. | lia] | apply roles_short; assumption | exact K]. }
  assert (Kept : filter (fun e => negb (Text.drops_self ls e)) es =
                 filter (fun e => negb (drops_self env e)) es)
    by (apply filter_ext_in; intros e _; rewrite (Base.linked_drops _ _ _ _ _ _ _ _ _ _ e (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE)); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through k i]; try exact (realizes_undefined _ _ _ _ _ _ _); count.
  - rewrite eval_call. cbn [Text.eval]. look_up SE; no_rule; [apply Args; intros rs; eapply realizes_more; [|apply A]; unfold beyond; lia|].
    destruct (String.eqb x "std::visit"); [eapply visit_realized; [exact He | close.. | lia]|].
    destruct (String.eqb x "std::ranges::merge"); [eapply merge_realized; [exact He | close.. | lia]|].
    destruct (is_library x && negb (String.eqb x "std::string")).
    { eapply realizes_type_arguments; [exact SE|]. intros us. apply Args. intros rs. apply realizes_library_function; exact alike. }
    destruct (resolved N sc (TyName x targs)); no_rule. apply Args; intros rs. apply realizes_sequel; [apply realizes_constructed; exact alike | intros v; apply realizes_ret].
  - rewrite eval_method. cbn [Text.eval]. apply realizes_sequel; [part Ff|]. intros r.
    destruct (Text.object_class Mk sc ls o) as [k|] eqn:Ob; apply Args; intros rs.
    + rewrite (object_counted _ _ _ _ Ob) in Fits. eapply realizes_marked_method; first [eassumption | lia].
    + eapply realizes_table_method; first [eassumption | intros Here; pose proof (member_counted _ _ _ _ _ Fits Here); lia].
  - rewrite eval_arrow_method. apply realizes_sequel; [part Ff|].
    intros r. apply realizes_sequel; [eapply realizes_arrow; eassumption|]. intros q. apply Args. intros rs. eapply realizes_library_method; eassumption.
  - rewrite eval_function, <- Kept. apply (Units (Text.conversion_code Mk sc ls i es) (modes_for (param_kinds T) i (filter (fun e => negb (Text.drops_self ls e)) es))).
    + unfold Text.conversion_code. unfold here_calls in Fits.
      destruct (existsb (fun b => b) (Marks.spans_of Mk i)); intros j X; [lia | discriminate].
    + intros rs. eapply realizes_more; [exact Wide | apply calls].
  - rewrite eval_member_function, <- Kept. apply realizes_sequel; [part Ff|]. intros r.
    destruct through; [apply realizes_sequel; [eapply realizes_arrow; eassumption|]; intros q|];
      apply (Units None (modes_for (param_kinds T) i (filter (fun e => negb (Text.drops_self ls e)) es))).
    all: first [intros j X; discriminate | intros rs; eapply realizes_call_member; eassumption].
Qed.

Lemma declaration_realized : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii]. begin_statement. rewrite exec_declaration.
  assert (Plain : realizes w (plain_declaration N global layout evaluator T call sc env k t x i)
    (if is_reference t then match i with
       | IEq e => L.sequel (eval' sc ls e) (fun r => Text.declare N layout Mk sc t x r ls k') | _ => L.fault Construct end
     else match local_type N sc (Text.declared ls) t with
       | None => L.fault Construct
       | Some u => L.sequel (init_value' sc ls u i) (fun v =>
           Text.with_object T Mk (Text.constructed_class Mk t i) u v
             (fun p => k' ((x, LObj (declared_type N global T sc (Text.declared ls) u i) p) :: ls))) end)).
  { pose proof (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE) as SP. unfold plain_declaration. destruct (is_reference t).
    - destruct i; no_rule. cbn [plain_init selfless_init] in *. count. apply realizes_sequel; [part (proj1 Ii)|].
      intros r. eapply realizes_declare; [exact alike | exact SE | exact K0].
    - rewrite (Base.linked_local_type _ _ _ _ _ _ _ _ sc _ _ t SP). destruct (local_type N sc env t) as [u|]; [|apply realizes_undefined].
      apply realizes_sequel; [part Hi|]. intros v. eapply realizes_with_object; [eassumption.. | |].
      + intros Cl. destruct (Text.constructed_class Mk t i); [cbn [one_of] in Fits; lia | contradiction Cl; reflexivity].
      + intros p. apply K0. rewrite (Base.linked_declared_type _ _ _ _ _ _ _ _ sc _ _ u i SP). apply linked_cons; [split; reflexivity | exact SE]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain.
  destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb. cbn [plain_init plain_expr selfless_init selfless_expr given_to_itself] in *. count.
  unfold lambda_declaration. cbn [Text.exec_stmt]. unfold Text.lambda_result.
  change (match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end) with (result_of N sc r).
  destruct (result_of N sc r) as [rk|]; [|apply realizes_undefined].
  assert (Run : forall ps, links_in b ((x, S (stmt_calls Mk sc ns body)) :: ns)
    ((x, BFun (closure sc rk ps body env)) :: env) ((x, LFun (Lambda false sc rk ps body ls)) :: ls)).
  { intros qs. apply linked_cons; [|eapply linked_more; [|exact SE]; intros y; exact (names_kept Mk sc (SDecl t x (IEq (ELambda cs qs r body))) b ns y)].
    intros args. eapply realizes_closure; [exact Hb | close.. | unfold beyond; cbn [calls_named]; rewrite String.eqb_refl; lia]. }
  destruct ps as [|[u y] qs]; [apply K, Run|]. destruct (String.eqb y "self"); [discriminate | apply K, Run].
Qed.

Lemma range_realized : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha. begin_statement. rewrite exec_range. apply realizes_then; [|apply K0, SE].
  set (body := element_body N global layout evaluator T call sc env kind current t xs a).
  set (body' := fun p => match xs with
    | [x] => Text.declare N layout Mk sc t x (RLoc p) ls (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext))
    | _ => Text.declare_names layout sc t xs (RLoc p) ls (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext)) end).
  assert (B : forall p, realizes w (body p) (body' p)).
  { assert (Ka : continues_in w b ns (fun env => exec_stmt sc kind current env a (fun _ => ret CNext)) (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext)))
      by (intros ? ? ?; eapply realizes_inner; close).
    intros p. unfold body, body', element_body.
    destruct xs as [|x [|y xs]]; [| eapply realizes_declare; [exact alike | exact SE | exact Ka] |]; (eapply realizes_declare_names; [exact alike | exact SE | exact Ka]). }
  assert (O : forall r, realizes w (ps <- elements r ; for_each ps body) (L.sequel (L.elements r) (fun ps => L.for_each ps body')))
    by (intros r; apply realizes_sequel; [eauto with nested | intros ps; apply realizes_for_each, B]).
  assert (Forwards : realizes w (forwards N global layout evaluator T call sc env e body) (L.sequel (eval' sc ls e) (fun r => Text.range_from Mk sc e r body'))).
  { apply realizes_sequel; [part He|]. intros r. eapply realizes_range_from; [eassumption.. | | exact B |];
      [intros Here; pose proof (here_counted _ _ _ _ Fits Here); lia|].
    unfold range_over, Text.range_over. destruct r as [v|p|p]; [destruct v|..]; cbv beta iota zeta;
      lazymatch goal with |- realizes_in _ _ _ _ _ (with_cell _ _) _ => apply realizes_cell; intros ? | _ => idtac end; apply O. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie. cbn [plain_expr selfless_expr forallb] in *. count. split_plain.
  apply realizes_sequel; [part Ie|]. intros r. apply realizes_sequel; [eauto with nested|]. intros ps. apply realizes_for_each, B.
Qed.
Lemma groups_realized : forall gs sc kind current env ls ns b w v, Forall (fun g => executes (snd g)) gs ->
  forallb (fun g => plain_stmt most (snd g)) gs = true -> forallb (fun g => selfless_stmt (snd g)) gs = true -> links_in b ns env ls -> c <= b ->
  b + largest (map (fun g => stmt_calls Mk sc ns (snd g)) gs) <= w ->
  same_groups platform_ enter open near w (switch_groups N global layout evaluator T call sc env kind current v gs)
    (Text.switch_groups N sc (fun s => exec_stmt' sc kind current ls s (fun _ => L.done CNext)) v gs).
Proof.
  intros gs sc kind current env ls ns b w v Hg. unfold same_groups. induction Hg as [|[ls0 a] gs Ha Hg IH]; intros C Sf SE Low Fits; [constructor|].
  cbn [forallb snd map largest switch_groups Text.switch_groups] in *. split_plain.
  constructor; [|apply IH; close]. split; [reflexivity|]. cbn [snd]. eapply realizes_inner; close.
Qed.
Lemma switch_realized : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg. begin_statement. rewrite exec_switch.
  apply realizes_sequel; [part He|]. intros r. apply realizes_sequel; [eauto with nested|]. intros v.
  apply realizes_then; [|apply K0, SE]. apply realizes_switch. eapply groups_realized; close.
Qed.
Lemma try_realized : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh. begin_statement. rewrite exec_try. apply realizes_then; [|apply K0, SE].
  apply realizes_catching; [eapply realizes_inner; close|]. intros ex.
  assert (Hs : forallb (fun h => plain_stmt most (snd h)) hs = true -> forallb (fun h => selfless_stmt (snd h)) hs = true ->
    b + largest (map (fun h => stmt_calls Mk sc ns (snd h)) hs) <= w ->
    match handler N global layout evaluator T call sc env kind ex hs, Text.handler ex (fun s => exec_stmt' sc kind (Some ex) ls s (fun _ => L.done CNext)) hs with
    | Some m, Some p => realizes w m p | None, None => True | _, _ => False end).
  { clear K K0. induction Hh as [|[t h] hs Hs Hh IH]; intros C' Sf' Fits'; [exact I|]. cbn [forallb snd map largest handler Text.handler] in *. split_plain.
    destruct (catches t ex); [|apply IH; close]. eapply realizes_inner; close. }
  apply Hs; close.
Qed.
Lemma return_realized : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H; begin_statement; [|apply realizes_ret]. destruct H as [He _]. rewrite exec_return.
  assert (Plain : realizes w (r <- eval sc env e ; finish layout evaluator kind r) (L.sequel (eval' sc ls e) (fun r => Text.finish layout kind r)))
    by (apply realizes_sequel; [part He | intros r; apply realizes_finish; exact alike]).
  destruct e; try exact Plain. destruct kind; [|exact Plain]. cbn [Text.exec_stmt]. look_up SE; try exact Plain.
  apply realizes_sequel; [eapply realizes_leaving; [eassumption|]; intros Here; pose proof (here_counted _ _ _ _ Fits Here); lia|]. intros v. apply realizes_sequel; [eauto with nested | realize].
Qed.
Lemma throw_realized : forall o, executes (SThrow o).
Proof.
  intros [e|]; begin_statement; [|discriminate].
  destruct e as [| | | | | | | | | | |t es| | | | | | | | | | |]; try exact (realizes_undefined _ _ _ _ _ _ _).
  destruct t; try exact (realizes_undefined _ _ _ _ _ _ _). destruct es; [|exact (realizes_undefined _ _ _ _ _ _ _)].
  apply realizes_throw. cbn [plain_stmt] in *. match goal with H : negb _ = true |- _ => apply negb_true_iff in H; exact H end.
Qed.
Lemma using_realized : forall x t, executes (SUsing x t).
Proof.
  intros x t. begin_statement.
  change (realizes w
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env) | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env) | None => undefined end end)
    (match declared_like t with Some y => match assoc y ls with Some (LObj _ p) | Some (LRef _ p) => k' ((x, LTypeOf p) :: ls) | _ => L.fault Control end
     | None => match resolved N sc t with Some u => k' ((x, LType u) :: ls) | None => L.fault Control end end)).
  destruct (declared_like t) as [y|]; [look_up SE; no_rule | destruct (resolved N sc t); no_rule]; apply K0, linked_cons;
    first [reflexivity | exact SE].
Qed.
Lemma conditional_realized : forall x a a', expression x -> expression a -> expression a' -> evaluates (ECond x a a').
Proof.
  intros x a a' [Hc _] [Ha _] [Hb _]. begin_expression. pose proof (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE) as SP.
  rewrite eval_conditional. cbn [Text.eval]. cbv zeta.
  rewrite !(Base.linked_arm_type _ _ _ _ _ _ _ _ sc _ _ _ _ SP), !(Base.linked_category _ _ _ _ _ _ _ _ sc _ _ _ SP).
  apply realizes_sequel; [part Hc|]. intros r. apply realizes_sequel; [eapply realizes_truth; eassumption|].
  intros []; apply realizes_take_arm; first [exact alike | part Ha | part Hb].
Qed.
Lemma binary_realized : forall o a a', expression a -> expression a' -> evaluates (EBin o a a').
Proof.
  intros o a a' Ha Hb. begin_expression. rewrite eval_binary. cbv zeta.
  assert (Sa : operand_in w (operand_of N global T sc env a (eval sc env a)) (Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a)))
    by (apply operand_realized; part (proj1 Ha)).
  assert (Sb : operand_in w (operand_of N global T sc env a' (eval sc env a')) (Text.operand_of a' (Text.rests N global layout T sc ls a') (eval' sc ls a')))
    by (apply operand_realized; part (proj1 Hb)).
  assert (Free : forall e, keeps e = true -> spent (operand_of N global T sc env e (eval sc env e)) = [])
    by (intros e H; unfold keeps in H; cbn [operand_of spent]; destruct (moved_names e); [reflexivity | discriminate]).
  assert (Truth : forall r, realizes w (truth call (casts T) r) (Text.truth (casts T) r)) by (intros r; eapply realizes_truth; eassumption).
  assert (In : realizes w (r <- eval sc env a ; x <- read r ; r <- eval sc env a' ; y <- read r ; v <- binary evaluator o x y ; ret (RVal v))
    (L.sequel (eval' sc ls a) (fun r => L.sequel (L.read r) (fun x => L.sequel (eval' sc ls a') (fun r => L.sequel (L.read r) (fun y =>
       L.sequel (L.binary o x y) (fun v => L.done (RVal v)))))))) by pieces.
  assert (Un : match o with BLogAnd | BLogOr | BShl | BShr => true | _ => keeps a && keeps a' end = true ->
    match o with BLogAnd | BLogOr | BShl | BShr => True | _ =>
    realizes w (if interfere [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env a' (eval sc env a')]
        then operands evaluator false (map (operator_operand (calls_only T env a a')) [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env a' (eval sc env a')])
          (fun rs => match rs with [r; q] => x <- read r ; y <- read q ; v <- binary evaluator o x y ; ret (RVal v) | _ => undefined end)
        else r <- eval sc env a ; x <- read r ; r <- eval sc env a' ; y <- read r ; v <- binary evaluator o x y ; ret (RVal v))
      (if L.interfere [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of a' (Text.rests N global layout T sc ls a') (eval' sc ls a')]
        then L.operands false (map (L.operator_operand (calls_only T (Text.declared ls) a a')) [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of a' (Text.rests N global layout T sc ls a') (eval' sc ls a')])
          (fun rs => match rs with
             | [r; q] => L.sequel (L.read r) (fun x => L.sequel (L.read q) (fun y => L.sequel (L.binary o x y) (fun v => L.done (RVal v))))
             | _ => L.fault Control end)
        else L.sequel (eval' sc ls a) (fun r => L.sequel (L.read r) (fun x => L.sequel (eval' sc ls a') (fun r => L.sequel (L.read r) (fun y =>
          L.sequel (L.binary o x y) (fun v => L.done (RVal v))))))) end).
  { assert (Mode : calls_only T (Text.declared ls) a a' = calls_only T env a a').
    { eapply same_operator_mode. exact (Base.linked_declared _ _ _ _ _ _ _ _ _ _ (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE)). }
    rewrite Mode. intros H. assert (Both : operands_in w [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env a' (eval sc env a')]
        [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of a' (Text.rests N global layout T sc ls a') (eval' sc ls a')]) by (constructor; [exact Sa | constructor; [exact Sb | constructor]]).
    destruct o; try exact I; apply andb_prop in H as [Ka Kb];
      rewrite <- (Base.same_interfere _ _ _ _ _ _ _ _ _ _ (same_plain _ _ _ _ _ _ _ _ _ _ _ Both)); (destruct (interfere _); [|exact In]);
      (apply operands_realized; [constructor; [apply realizes_operator; [exact Sa | exact (Free a Ka)] |
         constructor; [apply realizes_operator; [exact Sb | exact (Free a' Kb)] | constructor]] | cbn [map List.length]; exact two | realize]). }
  destruct o; try exact (Un ltac:(assumption)); cbn [Text.eval]; pieces.
Qed.

(* A part's clauses that its own form does not need. *)
Ltac simple_form := split; [begin_expression | split; [exact I | exact I]].
Lemma syntax_realized : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall x, condition_ x).
Proof.
  apply syntax_induction.
  - intros z s. simple_form. apply realizes_sequel; [eauto with nested | realize].
  - intros y. simple_form. apply realizes_ret.
  - intros s. simple_form. apply realizes_sequel; [apply (realizes_acquire platform_ evaluator alike) | intros _; apply realizes_ret].
  - intros z. simple_form. apply realizes_ret.
  - simple_form. apply realizes_ret.
  - simple_form. cbn [Text.eval]. rewrite (Base.linked_this _ _ _ _ _ _ _ _ _ _ (linked_plain _ _ _ _ _ _ _ _ _ _ _ SE)).
    change (realizes w (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end)
      (match this_place env with Some p => L.done (RVal (VPtr (Some p))) | None => L.fault Access end)). realize.
  - intros x ts. simple_form. rewrite eval_name. cbn [Text.eval].
    destruct (String.eqb x "std::is_same_v"); [|eapply realizes_variable; exact SE].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|t [|t' ts]]]; no_rule. look_up SE; no_rule. destruct (resolved N sc t); no_rule. realize.
  - intros a f [Ha _]. split; [begin_expression; rewrite eval_member; cbn [Text.eval]; pieces | split; [exact I | exact Ha]].
  - intros a f [Ha _]. split; [begin_expression; rewrite eval_arrow; cbn [Text.eval] | split; [exact I | exact Ha]].
    apply realizes_sequel; [part Ha|]. intros r. apply realizes_sequel; [|intros q; pieces].
    eapply realizes_table_arrow; first [eassumption | intros Here; pose proof (here_counted _ _ _ _ Fits Here); lia].
  - intros a a' Ha Hb. simple_form. rewrite eval_index. cbn [Text.eval].
    apply realizes_sequel; [part (proj1 Ha)|]. intros r. apply realizes_sequel; [part (proj1 Hb)|]. intros j.
    destruct (Text.object_class Mk sc ls a) as [k|] eqn:Ob.
    + rewrite (object_counted _ _ _ _ Ob) in Fits. eapply realizes_marked_index; first [eassumption | lia].
    + eapply realizes_table_index; first [eassumption | intros Here; pose proof (member_counted _ _ _ _ _ Fits Here); lia].
  - intros f es Hf He. split; [exact (call_realized f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  - intros t es He. simple_form. rewrite eval_braced. cbn [Text.eval]. destruct (resolved N sc t); [|apply realizes_undefined].
    apply operands_realized; [eapply roles_realized; [exact (all_expressions _ He) | close.. | lia] | apply roles_short; assumption |].
    intros rs. apply realizes_sequel; [apply realizes_constructed; exact alike | intros v; apply realizes_ret].
  - intros es He. simple_form. rewrite eval_list. cbn [Text.eval]. apply realizes_sequel; [|realize].
    apply realizes_argument_list; [exact alike|]. eapply all_evaluate; [exact (all_expressions _ He) | close.. | lia].
  - intros o a Ha. simple_form. rewrite eval_unary.
    assert (Truth : forall r, realizes w (truth call (casts T) r) (Text.truth (casts T) r)) by (intros r; eapply realizes_truth; eassumption).
    assert (Star : forall r, realizes w (dereference call (stars T) r) (Text.dereference (stars T) r)) by (intros r; eapply realizes_dereference; eassumption).
    destruct o; cbn [Text.eval]; pieces.
  - intros o a a' Ha Hb. split; [exact (binary_realized o a a' Ha Hb) | split; exact I].
  - intros a a' Ha Hb. simple_form. rewrite eval_assign. cbn [Text.eval]. pieces.
  - intros o a a' Ha Hb. simple_form. rewrite eval_compound. cbn [Text.eval]. pieces.
  - intros x a a' Hc Ha Hb. split; [exact (conditional_realized x a a' Hc Ha Hb) | split; exact I].
  - intros t a Ha. simple_form. rewrite eval_cast. cbn [Text.eval]. pieces.
  - intros a Ha. simple_form. apply realizes_undefined.
  - intros cs ps r s Hb. split; [begin_expression; apply realizes_undefined | split; [exact Hb | exact I]].
  - intros i. simple_form. apply realizes_undefined.
  - intros a t k i [Ha _]. split; [begin_expression; apply realizes_undefined | split; [exact I | exact Ha]].
  - begin_statement. apply K0, SE.
  - intros a a' Ha Hb. begin_statement.
    eapply Ha; [close | close | exact SE | close | lia |]. intros e e' He. eapply Hb; [close | close | exact He | lia | lia |].
    intros i i' Hi. exact (K i i' Hi).
  - intros a Ha. begin_statement. apply realizes_then; [eapply realizes_inner; close | apply K0, SE].
  - intros e He. begin_statement. apply realizes_sequel; [part (proj1 He) | intros _; apply K0, SE].
  - exact declaration_realized.
  - intros t xs e He. begin_statement. apply realizes_sequel; [part (proj1 He) | intros r; eapply realizes_declare_names; [exact alike | exact SE | exact K0]].
  - exact using_realized.
  - begin_statement. apply K0, SE.
  - exact return_realized.
  - intros es He. begin_statement. rewrite exec_return_list. cbn [Text.exec_stmt]. destruct kind; [|apply realizes_undefined].
    apply realizes_sequel; [|realize]. apply realizes_argument_list; [exact alike|]. eapply all_evaluate; [exact (all_expressions _ He) | close.. | lia].
  - intros y f x s s' Hf [Hc _] Hs Hs'. begin_statement. rewrite exec_if. apply realizes_then; [|apply K0, SE].
    eapply Hf; [close | close | exact SE | close | lia |]. intros e e' He. eapply Hc; [close | close | exact He | lia | lia |].
    intros i i' [] Hi; eapply realizes_inner; close.
  - intros [e|t x e] s [Hc Ic] Hs; begin_statement.
    + rewrite exec_while. apply realizes_then; [|apply K0, SE]. apply realizes_repeat;
        [apply realizes_sequel; [part Ic | intros r; eapply realizes_truth; eassumption] | eapply realizes_inner; close | apply realizes_ret].
    + rewrite exec_while_declaring. apply realizes_then; [|apply K0, SE]. apply realizes_repeat; [apply realizes_ret | | apply realizes_ret].
      eapply Hc; [close | close | exact SE | close | cbn [condition_calls]; lia |]. intros i i' [] Hi; [eapply realizes_inner; close | apply realizes_ret].
  - intros f x e s Hf [Hc _] [He _] Hs. begin_statement. rewrite exec_for. apply realizes_then; [|apply K0, SE].
    eapply Hf; [close | close | exact SE | close | lia |]. intros i i' Hi. apply realizes_repeat.
    + apply realizes_sequel; [part Hc | intros r; eapply realizes_truth; eassumption].
    + eapply realizes_inner; close.
    + apply realizes_sequel; [part He | intros _; apply realizes_ret].
  - exact range_realized.
  - exact switch_realized.
  - begin_statement. apply realizes_ret.
  - begin_statement. apply realizes_ret.
  - intros o _. exact (throw_realized o).
  - exact try_realized.
  - split; [|exact I]. intros C Sf sc env ls t ns b w SE Low Fits.
    change (realizes w (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)
      (if aggregate T t 0 then L.given Construct (fresh layout 8 t) else L.fault Construct)).
    destruct (aggregate T t 0); realize.
  - intros e He. split; [|exact He]. intros C Sf sc env ls t ns b w SE Low Fits. count. apply realizes_sequel; [part (proj1 He)|].
    intros r. apply realizes_into; exact alike.
  - intros es He. split; [|exact (all_expressions es He)]. intros C Sf sc env ls t ns b w SE Low Fits. count. cbn [plain_init selfless_init] in *. split_plain.
    apply (operands_realized w value); [eapply initial_roles_realized; [exact (all_expressions _ He) | close.. | lia] | apply initial_roles_short; assumption |].
    intros rs. apply realizes_constructed; exact alike.
  - intros es He. split; [|exact I]. intros C Sf sc env ls t ns b w SE Low Fits. count. cbn [plain_init selfless_init] in *. split_plain.
    apply (operands_realized w value); [eapply initial_roles_realized; [exact (all_expressions _ He) | close.. | lia] | apply initial_roles_short; assumption |].
    intros rs. apply realizes_constructed; exact alike.
  - intros e [He _]. split; [|exact He]. intros C Sf sc env ls k k' ns b w SE Low Fits K. count.
    apply realizes_sequel; [part He|]. intros r. apply realizes_sequel; [eapply realizes_truth; close | intros y; apply K, SE].
  - intros t x e [He _]. split; [|exact I]. intros C Sf sc env ls k k' ns b w SE Low Fits K. count. assert (Wide : c <= w) by lia.
    rewrite test_declaration. apply realizes_sequel; [part He|]. intros r. eapply realizes_declare; [exact alike | exact SE|]. intros i i' Hi.
    pose proof Hi as Hj. destruct Hj as [|[y v] [y' l] i i' [E B] Hj]; [apply realizes_undefined|]. cbn [fst snd] in E, B. subst y'.
    destruct v, l; cbn [matched] in B; try contradiction; try apply realizes_undefined; destruct B as [_ <-];
      (apply realizes_sequel; [eapply realizes_truth; eassumption | intros z; apply K, Hi]).
Qed.

(* ------------------------------------------------------------------------ *)
(* Whole functions.                                                          *)

Lemma evaluation_realized : forall e, evaluates e.
Proof. intros e. exact (proj1 (proj1 syntax_realized e)). Qed.
Lemma initialization_realized : forall i, initializes i.
Proof. intros i. exact (proj1 (proj1 (proj2 (proj2 syntax_realized)) i)). Qed.
Lemma execution_realized : forall s, executes s.
Proof. exact (proj1 (proj2 syntax_realized)). Qed.
Lemma links_none : links_in c [] [] [].
Proof. constructor. Qed.

Lemma realizes_complete : forall A sc f args w (k : list rv -> exec A) k', forallb (plain_default most) (fn_defaults f) = true ->
  forallb selfless_default (fn_defaults f) = true -> c + largest (map (default_calls Mk sc) (fn_defaults f)) <= w ->
  (forall rs, realizes w (k rs) (k' rs)) ->
  realizes w (complete N global layout evaluator T call sc f args k) (Text.complete N global layout T Mk sc f args k').
Proof.
  intros A sc f args w k k' C Sf Fits. unfold complete, Text.complete. revert args k k'.
  induction (fn_defaults f) as [|d ds IH]; intros [|a args] k k' K.
  - apply K.
  - apply realizes_undefined.
  - cbn [forallb map largest] in *. split_plain. destruct d as [e|]; [|apply realizes_undefined].
    apply realizes_sequel; [eapply evaluation_realized; [close | close | exact links_none | lia | count; lia]|]. intros r.
    apply (IH ltac:(assumption) ltac:(assumption) ltac:(lia) [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))). intros rs. apply K.
  - cbn [forallb map largest] in *. split_plain.
    destruct d; apply (IH ltac:(assumption) ltac:(assumption) ltac:(lia) args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); intros rs; apply K.
Qed.
Lemma member_given : forall inits x i sc, assoc x inits = Some i -> forallb (fun i => plain_init most (snd i)) inits = true ->
  forallb (fun i => selfless_init (snd i)) inits = true ->
  plain_init most i = true /\ selfless_init i = true /\ init_calls Mk sc [] i <= largest (map (fun i => init_calls Mk sc [] (snd i)) inits).
Proof.
  intros inits x i sc E C Sf. induction inits as [|[y j] inits IH]; cbn [assoc forallb snd map largest] in *; [discriminate E|]. split_plain.
  destruct (String.eqb _ _); [injection E as <-; repeat split; [assumption | assumption | lia]|].
  destruct (IH E ltac:(assumption) ltac:(assumption)) as (P & S & L). repeat split; [exact P | exact S | lia].
Qed.
Lemma realizes_init_members : forall sc env ls this inits fields w, links_in c [] env ls ->
  forallb (fun i => plain_init most (snd i)) inits = true -> forallb (fun i => selfless_init (snd i)) inits = true ->
  c + largest (map (fun i => init_calls Mk sc [] (snd i)) inits) <= w ->
  forallb (fun x => plain_init most (fld_init x)) fields = true -> forallb (fun x => selfless_init (fld_init x)) fields = true ->
  c + largest (map (fun x => init_calls Mk sc [] (fld_init x)) fields) <= w ->
  realizes w (init_members N global layout evaluator T call sc env this inits fields) (Text.init_members N global layout T Mk sc ls this inits fields).
Proof.
  intros sc env ls this inits fields w SE Ci Si Fi. induction fields as [|f fields IH]; intros Cf Sf Ff; cbn [init_members Text.init_members]; [apply realizes_ret|].
  cbn [forallb map largest] in Cf, Sf, Ff. split_plain.
  destruct (intern N (fld_name f)); [|apply realizes_undefined]. destruct (resolved N sc (fld_type f)); [|apply realizes_undefined].
  apply realizes_sequel; [|intros v; apply realizes_sequel; [eauto with nested | intros _; apply IH; close]].
  destruct (assoc (fld_name f) inits) as [i|] eqn:A; [|eapply initialization_realized; [close | close | exact links_none | lia | lia]].
  destruct (member_given _ _ _ sc A Ci Si) as (P & S & L).
  destruct (is_reference (fld_type f)); [|eapply initialization_realized; [exact P | exact S | exact SE | lia | lia]].
  destruct i as [| |es|]; try apply realizes_undefined. destruct es as [|e [|e' es]]; try apply realizes_undefined.
  cbn [plain_init selfless_init forallb] in P, S. count. split_plain. apply realizes_sequel; [part evaluation_realized | realize].
Qed.

Ltac around H := unfold around_calls in H; cbv zeta in H.
(* Every entry of a function nests as many calls as its text counts, and those
   of the functions it calls. *)
Theorem realizes_run_function : forall code f args w, plain_function most N f = true -> selfless_function N f = true ->
  c + function_calls N Mk f <= w ->
  realizes w (run_function N global layout evaluator T call f args) (Text.run_function N global layout T Mk code f args).
Proof.
  intros code f args w C Sf Fits. unfold plain_function in C. unfold selfless_function, selfless_around in Sf. unfold function_calls in Fits. around Fits.
  split_plain. unfold run_function, Text.run_function. cbv zeta. destruct (fn_body f) as [body|].
  2: { destruct (fn_noexcept f); try apply realizes_quiet;
       repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; realize. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply realizes_undefined].
  assert (Run : forall env ls args, links_in c [] env ls -> realizes w
    (complete N global layout evaluator T call (scope_of f) f args (fun args => bind_params N layout evaluator (scope_of f) (fn_params f) args env (fun env =>
       x <- exec_stmt (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind x)))
    (Text.complete N global layout T Mk (scope_of f) f args (fun args => Text.bind_entry N layout Mk (scope_of f) code 0 (fn_params f) args ls
       (Text.body_in N global layout T Mk (scope_of f) kind body)))).
  { intros env ls bs SE. apply realizes_complete; [assumption | assumption | lia |]. intros rs.
    eapply realizes_bind_entry; [exact alike | exact marked | lia | exact SE |]. intros e e' He.
    eapply realizes_body; [apply execution_realized | close.. | lia]. }
  assert (This : forall p, links_in c [] [("this"%string, BRef RAny p)] [("this"%string, LRef RAny p)]) by (intros p; apply linked_cons; [split; reflexivity | constructor]).
  assert (All : forall (m : exec rv) p, realizes w m p -> realizes w (if fn_noexcept f then quiet m else m) (if fn_noexcept f then L.quiet p else p))
    by (intros m p M; destruct (fn_noexcept f); [apply realizes_quiet, M | exact M]).
  apply All. destruct (_ || _); [apply Run; constructor|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)); [|apply realizes_undefined]. apply realizes_complete; [assumption | assumption | lia |]. intros rs. apply realizes_cell. intros this.
    eapply realizes_bind_params; [exact alike | apply This |]. intros e e' He. apply realizes_sequel; [apply realizes_init_members; close|]. intros _.
    apply realizes_sequel; [eapply realizes_inner; [apply execution_realized | close.. | lia]|]. intros x.
    apply realizes_sequel; [apply realizes_returned | realize].
  - destruct args as [|this args]; [apply realizes_undefined|]. apply realizes_located. intros p. apply Run, This.
Qed.

(* A function with a lambda that is given to itself, where that is unrolled n
   times. *)
Theorem realizes_run_given : forall n code f args w, plain_function most N f = true -> given_function N f = true ->
  c + given_calls N Mk n f <= w ->
  realizes w (NativeUnrTurns.run_given N global layout T evaluator (unrolled n) call f args) (Text.run_function N global layout T Mk code f args).
Proof.
  intros n code f args w C Sf Fits. unfold plain_function in C. unfold given_function, selfless_around in Sf. unfold given_calls in Fits. around Fits.
  split_plain. unfold NativeUnrTurns.run_given, Text.run_function. cbv zeta.
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff in H end.
  replace (fn_noexcept f) with false by (symmetry; assumption). replace (String.eqb (fn_class f) "") with true by (symmetry; assumption). cbn [orb].
  destruct (fn_body f) as [body|]; [|discriminate].
  destruct body as [|? ?|body| | | | | | | | | | | | | | | |]; try discriminate.
  destruct body as [|first body| | | | | | | | | | | | | | | | |]; try discriminate.
  destruct body as [|body last| | | | | | | | | | | | | | | | |]; try discriminate.
  destruct body as [| | | |t x i| | | | | | | | | | | | | |]; try discriminate.
  destruct i as [|e| |]; try discriminate. destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try discriminate.
  destruct ps as [|[u y] ps]; [discriminate|]. split_plain. cbn [plain_stmt plain_init plain_expr] in *. split_plain.
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|destruct (result_of N (scope_of f) r); apply realizes_undefined].
  destruct (result_of N (scope_of f) r) as [rk|] eqn:Rk; [|apply realizes_undefined].
  apply realizes_complete; [assumption | assumption | lia |]. intros rs.
  eapply realizes_bind_entry; [exact alike | exact marked | lia | exact links_none |]. intros env ls SE.
  unfold Text.body_in. apply realizes_sequel; [|intros z; apply realizes_returned].
  cbn [Text.exec_stmt]. apply realizes_then; [|apply realizes_ret].
  eapply execution_realized; [close | close | exact SE | lia | lia |]. intros i i' Hi.
  unfold Text.lambda_result. change (match r with Some t => kind_of N (scope_of f) t | None => Some (ByValue RAny) end) with (result_of N (scope_of f) r).
  rewrite Rk. match goal with H : String.eqb y "self" = true |- _ => rewrite H end.
  eapply execution_realized; [close | close | | | |].
  - apply linked_cons with (b := beyond (c + n * S (stmt_calls Mk (scope_of f) (names_after Mk (scope_of f) [] first) body)) (names_after Mk (scope_of f) [] first)).
    + intros bs. eapply realizes_more; [|apply realizes_turns; [apply execution_realized | assumption | assumption | exact Hi | lia]]. unfold beyond. lia.
    + eapply linked_more; [|exact Hi]. intros z. apply beyond_more. lia.
  - lia.
  - lia.
  - intros ? ? ?. apply realizes_ret.
Qed.
End Program.
