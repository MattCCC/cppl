(* A whole marked name may only be the designated receiver or a
   designated argument of a numbered call. Inspect these contexts
   before inspecting their children. Unrelated names in other scopes,
   including the by-value spans called facts and locals, are ordinary. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrBufferReview NativeUnrBufferPushText.
From CppL Require NativeUnrRun NativeUnrMarksSurvey NativeUnrSource NativeUnrLibrary NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Survey := NativeUnrMarksSurvey.
Module Text := NativeUnrSource.
Module L := NativeUnrLibrary.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module Args := NativeUnrArgumentPositions.

Definition named sc x :=
  match declared_class marks sc x with Some _ => true | None => false end.
Definition direct sc e :=
  match e with EId x [] => named sc x | _ => false end.

(* Positions count from zero, before any choice of operand order.
   The codes select the two entries with span conversions. *)
Inductive use := Ordinary | Reference (x : string) (element : sym) | Span (x : string).
Definition plan i : option (N * list use) :=
  if Pos.eqb i 320 then Some (0%N,[Ordinary;Reference "locals" C_Type;Ordinary;Ordinary;Ordinary])
  else if Pos.eqb i 321 then Some (0%N,[Ordinary;Reference "locals" C_Type;
    Reference "assumptions" 82%positive;Ordinary;Ordinary;Ordinary;Ordinary])
  else if Pos.eqb i 333 then Some (2%N,[Ordinary;Span "locals";Ordinary;Ordinary])
  else if Pos.eqb i 465 then Some (18%N,[Ordinary;Span "facts";Ordinary;Ordinary;Span "locals"])
  else None.

(* A recursive lambda's self argument is dropped. Keep its lexical
   name disjoint from identifiers used as actuals of these calls. *)
Definition identifier e := match e with EId x _ => [x] | _ => [] end.
Definition protected_names := Eval vm_compute in
  distinct String.eqb (flat_map (fun jf => flat_map (fun e =>
    match e with
    | ECall (EFunction _) es =>
        if existsb (direct (scope_of (snd jf))) es then flat_map identifier es else []
    | _ => [] end) (function_expressions (snd jf))) kernel_functions).
Definition reserved x := existsb (String.eqb x) protected_names.
Definition stable e := match e with EId x _ => reserved x | _ => true end.
Definition lexical (env : links) :=
  forall x f, assoc x env = Some (LFun f) -> reserved x = false.

Definition actual sc mode e :=
  match mode with
  | Ordinary => negb (direct sc e)
  | Reference x _ | Span x =>
      match e with EId y [] => String.eqb y x && named sc y | _ => false end
  end.
Fixpoint aligned {A B} (test : A -> B -> bool) xs ys :=
  match xs,ys with
  | [],[] => true
  | x::xs,y::ys => test x y && aligned test xs ys
  | _,_ => false end.
(* Check how the call initializes each planned parameter. A marked
   reference keeps its place. A marked conversion can run in the argument
   unit, before the call. The validator's proposition stays a reference. *)
Definition how i es n :=
  match modes_for (param_kinds kernel_tables) i es with
  | Some ms => match nth_error ms n with
               | Some m => m | None => NativeCxxUnits.ByReference end
  | None => NativeCxxUnits.ByReference
  end.
Definition conversion i code n :=
  if existsb (fun b => b) (spans_of marks i) then spanning marks code n else None.
Definition unit_matches i n slot (o : option positive) m :=
  match m with
  | NativeCxxUnits.ByReference => true
  | NativeCxxUnits.ByValue t =>
    match slot with
    | Ordinary => match o with
                  | None => negb (Pos.eqb i 320 && Nat.eqb n 2)
                  | Some _ => false end
    | Reference _ _ => false
    | Span _ => match t,o with RSpan,Some j => Pos.eqb j 92 | _,_ => false end
    end
  end.
Fixpoint planned i code es n slots :=
  match slots with
  | [] => true
  | slot::rest => unit_matches i n slot (conversion i code n) (how i es n) &&
                 planned i code es (S n) rest
  end.
Definition passing sc i es :=
  match plan i with
  | None => false
  | Some (code,slots) => aligned (actual sc) slots es &&
      (forallb stable es && planned i code es 0 slots) &&
      N.eqb (Survey.code_of marks sc i es) code
  end.
Definition transfers sc i es := Pos.eqb i 320 || Pos.eqb i 321 || existsb (direct sc) es.
Definition member_use (m : string) (es : list expr) :=
  match es with
  | [] => String.eqb m "size" || String.eqb m "clear" || String.eqb m "pop_back"
  | [EId _ _] => false
  | [_] => String.eqb m "push_back" || String.eqb m "reserve"
  | _ => false end.

Definition plain t :=
  match named_class (mk_classes marks) t with Some _ => false | None => true end.
Definition declared x t init :=
  if plain t then
    match init with IEq (ELambda _ _ _ _) => negb (reserved x) | _ => true end
  else match t,init with
       | TyName _ [_],INone => true
       | _,_ => false end.

Section InScope.
Variable sc : scope.

Fixpoint expression (e : expr) : bool :=
  match e with
  | EId x _ => negb (named sc x)
  | ECall (EMember a m) es =>
      (expression a || (direct sc a && member_use m es)) && forallb expression es
  | EIndex a k => (expression a || direct sc a) && expression k
  | ECall (EFunction i) es =>
      if transfers sc i es then
        passing sc i es && forallb (fun a => direct sc a || expression a) es
      else forallb expression es
  | ECall f es => expression f && forallb expression es
  | EMember a _ | EArrow a _ | EMethod a _ _ _ | EUn _ a | ECast _ a | EExpand a => expression a
  | EBraced _ es | EList es => forallb expression es
  | EBin _ a b | EAssign a b | EOpAssign _ a b => expression a && expression b
  | ECond c a b => expression c && expression a && expression b
  | ELambda _ ps _ body => forallb (fun p => plain (par_type p)) ps && statement body
  | _ => true end
with statement (s : stmt) : bool :=
  match s with
  | SSeq a b => statement a && statement b
  | SBlock a => statement a
  | SExpr e | SReturn (Some e) | SThrow (Some e) => expression e
  | SDecl t x i => declared x t i && initializer i
  | SBind t _ e => plain t && expression e
  | SUsing _ t => match declared_like t with Some x => negb (named sc x) | None => true end
  | SReturnList es => forallb expression es
  | SIf _ first c a b => statement first && condition_test c && statement a && statement b
  | SWhile c a => condition_test c && statement a
  | SFor first c e a => statement first && expression c && expression e && statement a
  | SForRange t _ e a => plain t && expression e && statement a
  | SSwitch e gs => expression e && forallb (fun g =>
      forallb (fun l => match l with LCase a => expression a | LDefault => true end) (fst g) &&
      statement (snd g)) gs
  | STry a hs => statement a && forallb (fun h => statement (snd h)) hs
  | _ => true end
with initializer (i : init) : bool :=
  match i with INone => true | IEq e => expression e | IBrace es | IParen es => forallb expression es end
with condition_test (c : condition) : bool :=
  match c with CExpr e => expression e | CDecl t _ e => plain t && expression e end.
End InScope.

Definition used f :=
  let sc := scope_of f in
  forallb (fun d => match d with Some e => expression sc e | None => true end) (fn_defaults f) &&
  forallb (fun it => initializer sc (snd it)) (fn_inits f) &&
  forallb (fun field => initializer sc (fld_init field)) (fields_of_class kernel_names (fn_class f)) &&
  match fn_body f with Some s => statement sc s | None => true end.

Definition matches_parameter sc code n mode (p : param) :=
  let t := par_type p in
  match mode with
  | Ordinary => plain t
  | Reference x tag =>
      String.eqb (par_name p) x && is_reference t && negb (plain t) &&
      match resolved kernel_names sc t with
      | Some (RVec (RClass u)) => Pos.eqb u tag | _ => false end
  | Span x =>
      String.eqb (par_name p) x && negb (is_reference t) && plain t &&
      match resolved kernel_names sc t, spanning marks code n with
      | Some RSpan, Some j => Pos.eqb j 92 | _,_ => false end
  end.
Fixpoint formals sc code n slots ps :=
  match slots,ps with
  | [],[] => true
  | u::slots,p::ps => matches_parameter sc code n u p && formals sc code (S n) slots ps
  | _,_ => false end.

Definition signature i f :=
  match plan i with
  | Some (code,slots) => String.eqb (fn_class f) "" && negb (fn_noexcept f) &&
      Nat.eqb (List.length (fn_defaults f)) (List.length slots) &&
      (match fn_body f, kind_of kernel_names (scope_of f) (fn_return f) with
       | Some _,Some _ => true | _,_ => false end) &&
      formals (scope_of f) code 0 slots (fn_params f)
  | None => forallb (fun p => plain (par_type p)) (fn_params f) end.
Definition tested (row : positive * func) :=
  let f := snd row in
  at_heap_level f || negb (member_of (fn_class f) (mk_classes marks)) &&
    signature (fst row) f && used f.

Lemma tested_source : forallb tested kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem function_uses : forall j f, kernel_function j = Some f ->
  In (j,f) kernel_functions /\ member_of (fn_class f) (mk_classes marks) = false /\
  signature j f = true /\ used f = true.
Proof.
  intros * Found. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  pose proof (lookup_in _ _ _ _ Look) as Here.
  pose proof (proj1 (forallb_forall _ _) tested_source _ Here) as Test.
  unfold tested in Test. cbn [fst snd] in Test. rewrite Client in Test.
  cbn [orb] in Test. apply andb_prop in Test as [Both Code].
  apply andb_prop in Both as [Outside Params]. apply negb_true_iff in Outside.
  exact (conj Here (conj Outside (conj Params Code))).
Qed.

Lemma body_uses : forall j f s, kernel_function j = Some f -> fn_body f = Some s ->
  statement (scope_of f) s = true.
Proof.
  intros * Found Body. pose proof (proj2 (proj2 (proj2 (function_uses _ _ Found)))) as Code.
  unfold used in Code. rewrite Body in Code. exact (proj2 (andb_prop _ _ Code)).
Qed.

(* Classification is by a binder of this function, never by the
   spelling of a name in another scope. *)
Lemma exact_name : forall j f x t, kernel_function j = Some f ->
  In (x,t) (function_binders f) ->
  declared_class marks (scope_of f) x = named_class (mk_classes marks) t.
Proof.
  intros * Found Bound. destruct (function_uses _ _ Found) as [Here [Client _]].
  pose proof (proj1 (forallb_forall _ _) Survey.kernel_uniform _ Here) as U.
  cbn [snd] in U. change Survey.kernel_marks with marks in U. rewrite Client in U.
  cbn [orb] in U. pose proof (proj1 (forallb_forall _ _) U _ Bound) as T.
  cbn [fst snd] in T. unfold same_class in T.
  destruct (declared_class _ _ _), (named_class _ _); try discriminate; try reflexivity.
  now apply String.eqb_eq in T as ->.
Qed.

Definition allocations (row : positive * func) :=
  if at_heap_level (snd row) then [] else
  map (fun b => (fst row, fst b, snd b))
    (filter (fun b => negb (plain (snd b) || is_reference (snd b))) (function_binders (snd row))).

Definition buffer name := TyName "FrameBuffer" [TyName name []].
Lemma allocation_names : flat_map allocations kernel_functions =
  [(321%positive,"facts",buffer "Proposition");
   (323%positive,"locals",buffer "Type");
   (323%positive,"assumptions",buffer "Assumption")].
Proof. vm_compute. reflexivity. Qed.

Theorem marked_declaration : forall j f x t i,
  kernel_function j = Some f -> In (x,t) (function_binders f) ->
  plain t = false -> declared x t i = true ->
  i = INone /\
  ((j = 321%positive /\ x = "facts" /\ t = buffer "Proposition") \/
   (j = 323%positive /\ x = "locals" /\ t = buffer "Type") \/
   (j = 323%positive /\ x = "assumptions" /\ t = buffer "Assumption")).
Proof.
  intros * Found Bound Mark Init. unfold declared in Init. rewrite Mark in Init.
  assert (Clean : i = INone /\ is_reference t = false).
  { destruct t; try discriminate Init. destruct l as [|a [|b l]], i; try discriminate Init. now split. }
  destruct Clean as [-> Ref]. split; [reflexivity|].
  assert (Here : In (j,x,t) (flat_map allocations kernel_functions)).
  { apply in_flat_map. exists (j,f). split; [exact (proj1 (function_uses _ _ Found))|].
    unfold allocations. cbn [fst snd]. unfold kernel_function in Found.
    destruct (table_lookup _ _) as [g|]; [|discriminate]. destruct (at_heap_level g) eqn:H; [discriminate|].
    injection Found as ->. rewrite H. apply in_map_iff. exists (x,t).
    split; [reflexivity|]. apply filter_In. split; [exact Bound|].
    cbn [snd]. now rewrite Mark, Ref. }
  rewrite allocation_names in Here. destruct Here as [E|[E|[E|[]]]]; injection E as <- <- <-; auto.
Qed.

Lemma formals_at : forall sc code n slots ps, formals sc code n slots ps = true ->
  forall j mode, nth_error slots j = Some mode ->
  exists p, nth_error ps j = Some p /\ matches_parameter sc code (n + j) mode p = true.
Proof.
  intros sc code n slots. revert n. induction slots as [|u slots IH]; intros n [|p ps] All [|j] mode At;
    try discriminate All; try discriminate At.
  - injection At as <-. exists p. rewrite Nat.add_0_r. exact (conj eq_refl (proj1 (andb_prop _ _ All))).
  - rewrite Nat.add_succ_r. exact (IH _ _ (proj2 (andb_prop _ _ All)) j mode At).
Qed.

Lemma supplied_args : forall sc f args (k : list rv -> L.prog rv),
  List.length args = List.length (fn_defaults f) ->
  Text.complete kernel_names kernel_global kernel_layout kernel_tables marks sc f args k = k args.
Proof.
  intros sc f. unfold Text.complete.
  induction (fn_defaults f) as [|d ds IH]; intros [|a args] k Len; try discriminate Len; [reflexivity|].
  injection Len as Len. destruct d; exact (IH args (fun rs => k (a::rs)) Len).
Qed.

Lemma entry_plan_kind : forall i code slots, plan i = Some (code,slots) ->
  exists f, kernel_function i = Some f /\ fn_class f = "" /\
    formals (scope_of f) code 0 slots (fn_params f) = true /\
    exists body kind, fn_body f = Some body /\
    kind_of kernel_names (scope_of f) (fn_return f) = Some kind /\
    statement (scope_of f) body = true /\
    forall args, List.length args = List.length slots ->
      NativeUnrRun.kernel_enter (variant (mk_limit marks) i code) args =
      Text.bind_entry kernel_names kernel_layout marks (scope_of f) code 0 (fn_params f) args []
        (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks (scope_of f) kind body) Return.
Proof.
  intros * Plan.
  assert (Live : match kernel_function i with Some _ => true | None => false end = true).
  { unfold plan in Plan.
    repeat match type of Plan with
    | context [if Pos.eqb i ?j then _ else _] =>
        destruct (Pos.eqb_spec i j) as [->|]; [vm_compute; reflexivity|]
    end. discriminate. }
  destruct (kernel_function i) as [f|] eqn:Found; [|discriminate].
  exists f. split; [reflexivity|].
  pose proof (proj1 (proj2 (proj2 (function_uses _ _ Found)))) as Sig.
  unfold signature in Sig. rewrite Plan in Sig. apply andb_prop in Sig as [Sig Params].
  apply andb_prop in Sig as [Sig Body]. apply andb_prop in Sig as [Sig Arity].
  apply andb_prop in Sig as [Class Throws]. apply String.eqb_eq in Class.
  apply negb_true_iff in Throws. apply Nat.eqb_eq in Arity.
  split; [exact Class|]. split; [exact Params|].
  destruct (fn_body f) as [s|] eqn:Here; [|discriminate].
  destruct (kind_of _ _ _) as [kind|] eqn:ReturnKind; [|discriminate].
  exists s,kind. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (body_uses _ _ _ Found Here)|].
  intros args Len.
  destruct (NativeUnrRun.kernel_function_entry _ _ code Found) as [M E].
  pose proof (NativeUnrRun.kernel_entry_untabled _ _ code Found) as T.
  unfold NativeUnrRun.kernel_enter,Text.function_body,Text.function_program.
  rewrite M,T,E. cbn [fst snd]. rewrite Found.
  unfold Text.run_function. rewrite Here,ReturnKind,Throws,Class.
  rewrite supplied_args; [reflexivity|now rewrite Arity].
Qed.

Lemma entry_plan : forall i code slots, plan i = Some (code,slots) ->
  exists f, kernel_function i = Some f /\ fn_class f = "" /\
    formals (scope_of f) code 0 slots (fn_params f) = true /\
    exists body kind, fn_body f = Some body /\ statement (scope_of f) body = true /\
    forall args, List.length args = List.length slots ->
      NativeUnrRun.kernel_enter (variant (mk_limit marks) i code) args =
      Text.bind_entry kernel_names kernel_layout marks (scope_of f) code 0 (fn_params f) args []
        (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks (scope_of f) kind body) Return.
Proof.
  intros * Plan.
  destruct (entry_plan_kind _ _ _ Plan) as (f & F & C & M & body & kind & B & _ & S & E).
  exists f. refine (conj F (conj C (conj M _))). exists body,kind. exact (conj B (conj S E)).
Qed.

Definition bind_at sc code n p q := @Text.declare_handed kernel_names kernel_layout marks rv
  sc (spanning marks code n) (par_type p) (par_name p) (RLoc q).

Lemma reference_entry : forall sc code n x tag p,
  matches_parameter sc code n (Reference x tag) p = true ->
  forall q env k ret, bind_at sc code n p q env k ret =
    Anchor q (fun _ => k ((x,LRef (RVec (RClass tag)) q)::env) ret).
Proof.
  intros * Check q env k ret. cbn [matches_parameter] in Check.
  apply andb_prop in Check as [First R]. apply andb_prop in First as [Both M].
  apply andb_prop in Both as [Name Ref]. apply String.eqb_eq in Name.
  unfold plain in M. destruct (named_class _ _) eqn:C; [|discriminate].
  destruct (resolved _ _ _) as [t|] eqn:F; [|discriminate]. destruct t; try discriminate R.
  match type of R with context [match ?r with _ => _ end] => destruct r end; try discriminate R.
  apply Pos.eqb_eq in R as ->.
  unfold bind_at,Text.declare_handed,Text.declare,Text.bind_present.
  rewrite F,Ref,C,Name. destruct (spanning _ _ _); reflexivity.
Qed.

Lemma span_entry : forall sc code n x p,
  matches_parameter sc code n (Span x) p = true ->
  forall q env k ret, bind_at sc code n p q env k ret =
    Invoke 92 [RLoc q] (fun r => match r with
      | RVal v => L.with_cell v (fun a => k ((x,LObj RSpan a)::env))
      | _ => L.fault Construct end ret).
Proof.
  intros * Check q env k ret. cbn [matches_parameter] in Check.
  apply andb_prop in Check as [First R]. apply andb_prop in First as [Both _].
  apply andb_prop in Both as [Name Ref]. apply String.eqb_eq in Name. apply negb_true_iff in Ref.
  destruct (resolved _ _ _) as [[]|] eqn:F; try discriminate R.
  destruct (spanning _ _ _) as [j|] eqn:Sp; [|discriminate].
  apply Pos.eqb_eq in R as ->. unfold bind_at. rewrite Sp,Name.
  apply Survey.handed_shape; assumption.
Qed.

Lemma lexical_empty : lexical [].
Proof. intros x f. discriminate. Qed.

Lemma lexical_cons : forall x l env, lexical env ->
  (match l with LFun _ => reserved x = false | _ => True end) -> lexical ((x,l)::env).
Proof.
  intros * Before Good y f. cbn [assoc].
  destruct (String.eqb_spec y x) as [->|]; [intros E; injection E as ->; exact Good|apply Before].
Qed.

Lemma self_free : reserved "self" = false.
Proof. vm_compute. reflexivity. Qed.

Lemma stable_operand : forall env e, lexical env -> stable e = true -> Text.drops_self env e = false.
Proof.
  intros env [] Env Good; try reflexivity. cbn [stable] in Good. cbn [Text.drops_self].
  destruct (assoc _ _) as [[| | | |]|] eqn:Here; try reflexivity.
  rewrite (Env _ _ Here) in Good. discriminate.
Qed.

Lemma direct_name : forall sc e, direct sc e = true ->
  exists x, e = EId x [] /\ sc = check_scope /\ In x ["locals";"facts";"assumptions"] /\
    declared_class marks sc x = Some "FrameBuffer".
Proof.
  intros sc [] Mark; try discriminate. cbn [direct] in Mark.
  destruct l; [|discriminate]. unfold named in Mark.
  destruct (declared_class _ _ _) as [c|] eqn:Found; [|discriminate].
  destruct (local_objects _ _ _ Found) as [-> Names].
  exists s. split; [reflexivity|]. split; [reflexivity|]. split; [exact Names|].
  destruct Names as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
Qed.

(* If a marked actual is not bound it fails during evaluation. This
   rules out a fall-back to a global or an implicit this field. *)
Lemma direct_value : forall sc env e, direct sc e = true ->
  (forall k, evaluated sc env e k = Stuck Control) \/
  exists x p, e = EId x [] /\ source_binding env x p /\
    Text.object_class marks sc env e = Some "FrameBuffer" /\
    forall k, evaluated sc env e k = k (RLoc p).
Proof.
  intros * D. destruct (direct_name _ _ D) as (x & -> & -> & Names & Class).
  assert (Plain : String.eqb x "std::is_same_v" = false).
  { destruct Names as [<-|[<-|[<-|[]]]]; reflexivity. }
  unfold evaluated. cbn [Text.eval Text.object_class]. rewrite Plain.
  unfold Text.variable_named. destruct (assoc x env) as [[| | | |]|] eqn:B.
  1-2: right; eexists x,_; split; [reflexivity|]; split;
    [eexists; first [left; exact B|right; exact B]|split; [exact Class|intro; reflexivity]].
  all: left; intro; try reflexivity.
  destruct Names as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
Qed.

(* Both choices of push_back are valid. No equality between the
   written and the evaluated value category is assumed. *)
Lemma member_choice : forall m es args, member_use m es = true ->
  List.length args = List.length es ->
  exists i, In i [89%positive;95%positive;96%positive;97%positive;98%positive;99%positive] /\
    chosen marks "FrameBuffer" (Method m) (Text.forms args) = Some i.
Proof.
  intros m [|e [|u es]] args Guard Len; [| |destruct e; discriminate].
  - destruct args; [|discriminate]. cbn [member_use] in Guard.
    rewrite !orb_true_iff, !String.eqb_eq in Guard.
    destruct Guard as [[->| ->]| ->]; [exists 89%positive|exists 99%positive|exists 98%positive].
    all: split; [cbn [In]; auto 7|vm_compute; reflexivity].
  - destruct args as [|r [|a args]]; try discriminate Len.
    assert (Choice : m = "push_back" \/ m = "reserve").
    { rewrite <- !String.eqb_eq, <- orb_true_iff. destruct e; first [exact Guard|discriminate Guard]. }
    destruct Choice as [->| ->].
    + destruct r; [exists 97%positive|exists 96%positive|exists 97%positive].
      all: split; [cbn [In]; auto 6|vm_compute; reflexivity].
    + exists 95%positive. split; [cbn [In]; auto|]. destruct r; vm_compute; reflexivity.
Qed.

Lemma index_choice : forall object r k,
  Text.marked_index kernel_layout kernel_tables marks "FrameBuffer" object r k =
    Invoke 93 [object;r] k.
Proof. intros. apply Survey.index_shape. destruct r; vm_compute; reflexivity. Qed.

Lemma member_kept : forall m es env, member_use m es = true ->
  forall e, In e es -> Text.drops_self env e = false.
Proof.
  intros m [|e [|u es]] env Pass a Here; [contradiction| |destruct e; discriminate].
  destruct Here as [<-|[]]. destruct e; first [reflexivity|discriminate].
Qed.

Lemma stable_roles : forall env es still one,
  (forall e, In e es -> Text.drops_self env e = false) ->
  Text.roles_in (Text.drops_self env) still one es =
    map (fun e => Text.operand_of e (still e) (one e)) es.
Proof.
  intros * Keep. apply Args.roles_exact. induction es as [|a es IH]; [reflexivity|].
  cbn [Text.roles_in]. rewrite (Keep a (or_introl eq_refl)).
  cbn [List.length]. f_equal. apply IH. intros e Here. apply Keep. now right.
Qed.

Lemma plain_expression : forall sc e, expression sc e = true ->
  Survey.object_of marks sc e = None.
Proof.
  intros sc [] Test; try reflexivity. change (negb (named sc s) = true) in Test.
  change (declared_class marks sc s = None). unfold named in Test.
  destruct (declared_class marks sc s); [discriminate Test|reflexivity].
Qed.

Lemma aligned_at : forall A B (test : A -> B -> bool) xs ys, aligned test xs ys = true ->
  List.length xs = List.length ys /\
  forall n y, nth_error ys n = Some y -> exists x, nth_error xs n = Some x /\ test x y = true.
Proof.
  intros A B test xs. induction xs as [|x xs IH]; intros [|y ys] All; try discriminate.
  - split; [reflexivity|intros [] u; discriminate].
  - apply andb_prop in All as [Head Tail]. destruct (IH ys Tail) as [Len Each].
    split; [exact (f_equal S Len)|]. intros [|n] u At; [|exact (Each _ _ At)].
    injection At as <-. exists x. exact (conj eq_refl Head).
Qed.

Lemma planned_at : forall i code es slots n,
  planned i code es n slots = true ->
  forall d slot, nth_error slots d = Some slot ->
    unit_matches i (n+d) slot (conversion i code (n+d)) (how i es (n+d)) = true.
Proof.
  intros i code es slots. induction slots as [|s rest IH]; intros n All [|d] slot At;
    try discriminate At; apply andb_prop in All as [First Others].
  - injection At as <-. now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. exact (IH _ Others _ _ At).
Qed.

Lemma passing_at_slot : forall sc env i es code n e r h,
  filter (fun e => negb (Text.drops_self env e)) es = es ->
  Survey.code_of marks sc i es = code ->
  nth_error es n = Some e -> Text.object_class marks sc env e = Survey.object_of marks sc e ->
  Args.passing kernel_layout marks (Text.conversion_code marks sc env i es)
    (modes_for (param_kinds kernel_tables) i es) n r h =
  Text.on_hand kernel_layout (conversion i code n) (how i es n) r h.
Proof.
  intros * Keep <- At Seen. unfold Args.passing, how.
  destruct (modes_for _ _ _) as [ms|]; [|reflexivity].
  destruct (nth_error ms n); [|reflexivity].
  unfold Text.conversion_code,conversion. destruct (existsb _ _); [|reflexivity].
  now rewrite (Survey.handed_position _ _ _ _ _ _ _ Keep At Seen).
Qed.

Definition seen_at sc env es (S : nat -> rv -> Prop) n v := exists e,
  nth_error es n = Some e /\ Text.object_class marks sc env e = Survey.object_of marks sc e /\ S n v.
Lemma forget_seen : forall sc env es S rs n,
  Args.positions (seen_at sc env es S) n rs -> Args.positions S n rs.
Proof.
  intros sc env es S rs. induction rs as [|r rs IH]; intros n A; [exact I|].
  destruct A as [(e & _ & _ & Good) Rest]. exact (conj Good (IH _ Rest)).
Qed.

Definition result (R : nat -> rv -> Prop) env n mode v :=
  match mode with
  | Ordinary => R n v
  | Reference x _ | Span x => exists p, source_binding env x p /\ v = RLoc p
  end.
Definition delivered sc env es slots R n v := exists e mode,
  nth_error es n = Some e /\ nth_error slots n = Some mode /\
  Text.object_class marks sc env e = Survey.object_of marks sc e /\
  result R env n mode v.

Section Operands.
Variables (P : command -> Prop) (R : nat -> rv -> Prop) (sc : scope) (env : links).
Hypothesis Fail : P (Stuck Control).

Lemma actual_value : forall n mode e,
  actual sc mode e = true -> direct sc e || expression sc e = true ->
  (expression sc e = true -> forall h, (forall v, R n v -> P (h v)) -> P (evaluated sc env e h)) ->
  forall h, (forall v, Text.object_class marks sc env e = Survey.object_of marks sc e ->
    result R env n mode v -> P (h v)) -> P (evaluated sc env e h).
Proof.
  intros * Act Use Child h Next. destruct mode as [|x tag|x].
  { cbn [actual] in Act. apply negb_true_iff in Act. rewrite Act in Use.
    cbn [orb] in Use. apply (Child Use h). intros v Good. apply Next; [|exact Good].
    pose proof (plain_expression _ _ Use) as NoneHere.
    destruct e; try reflexivity. cbn [Survey.object_of] in NoneHere.
    cbn [Text.object_class]. destruct (assoc _ _) as [[| | | |]|]; first [reflexivity|symmetry; exact NoneHere]. }
  all: assert (Eq : e = EId x [] /\ direct sc e = true) by
    (destruct e; try discriminate Act; destruct l; try discriminate Act;
     cbn [actual] in Act; apply andb_prop in Act as [N Mark]; apply String.eqb_eq in N as ->; now split).
  all: destruct Eq as [-> Mark]; destruct (direct_value _ env _ Mark) as [Bad|(y & p & Same & Bind & Class & Eval)];
    [rewrite Bad; exact Fail|injection Same as <-].
  all: rewrite Eval; apply Next;
    [rewrite Class; destruct (direct_name _ _ Mark) as (z & E & _ & _ & C); injection E as <-; symmetry; exact C
    |exists p; now split].
Qed.

(* Preserve each original operand position in all evaluation orders.
   The recorded bindings give the actual conversion code, including
   for the two span callees with a default final argument. *)
Theorem numbered_call : forall i es ret (out : list use -> nat -> rv -> Prop), lexical env ->
  expression sc (ECall (EFunction i) es) = true -> transfers sc i es = true ->
  (forall h, (forall n, P (h n)) -> P (Choose h)) ->
  (forall h, (forall n, P (h n)) -> P (Arrange h)) ->
  (forall n e, nth_error es n = Some e -> expression sc e = true ->
    forall h, (forall v, R n v -> P (h v)) -> P (evaluated sc env e h)) ->
  (forall code slots n slot r, plan i = Some (code,slots) ->
    aligned (actual sc) slots es = true -> nth_error slots n = Some slot ->
    unit_matches i n slot (conversion i code n) (how i es n) = true ->
    delivered sc env es slots R n r ->
    forall h, (forall v, out slots n v -> P (h v)) ->
      P (Text.on_hand kernel_layout (conversion i code n) (how i es n) r h)) ->
  (forall code slots rs, plan i = Some (code,slots) -> List.length rs = List.length slots ->
    Args.positions (out slots) 0 rs ->
    P (Invoke (variant (mk_limit marks) i code) rs ret)) ->
  P (evaluated sc env (ECall (EFunction i) es) ret).
Proof.
  intros * Env Check Transfer ChooseAt ArrangeAt Child Prepare Enter.
  cbn [expression] in Check. rewrite Transfer in Check. apply andb_prop in Check as [Pass Uses].
  unfold passing in Pass. destruct (plan i) as [[code slots]|] eqn:Plan; [|discriminate].
  apply andb_prop in Pass as [Pass Code]. apply N.eqb_eq in Code.
  apply andb_prop in Pass as [Matches Stable].
  apply andb_prop in Stable as [Stable Units].
  destruct (aligned_at _ _ _ _ _ Matches) as [Count Each].
  assert (Keep : forall e, In e es -> Text.drops_self env e = false).
  { intros * Here. exact (stable_operand _ _ Env (proj1 (forallb_forall _ _) Stable e Here)). }
  assert (Kept : filter (fun e => negb (Text.drops_self env e)) es = es).
  { clear - Keep. induction es as [|e es IH]; [reflexivity|].
    cbn [filter]. rewrite (Keep _ (or_introl eq_refl)). cbn [negb].
    f_equal. apply IH. intros e' Here. apply Keep. now right. }
  unfold evaluated. rewrite Survey.call_text. unfold Survey.direct_arguments.
  rewrite (stable_roles env es _ _ Keep), Kept.
  refine (Args.unit_positions (seen_at sc env es (out slots)) P _ _ _ _ _ _ _ _ Fail ChooseAt ArrangeAt _ _).
  - intros n u At. rewrite nth_error_map in At. destruct (nth_error es n) as [e|] eqn:Source; [|discriminate].
    injection At as <-. intros h Next. destruct (Each _ _ Source) as (mode & Slot & Act).
    pose proof (proj1 (forallb_forall _ _) Uses e (nth_error_In _ _ Source)) as Use.
    apply (actual_value _ _ _ Act Use (Child _ _ Source)). intros v Seen Value.
    rewrite (passing_at_slot _ _ _ _ _ _ _ _ _ Kept Code Source Seen).
    apply (Prepare _ _ _ _ _ eq_refl Matches Slot (planned_at _ _ _ _ _ Units _ _ Slot)).
    + exists e,mode. exact (conj Source (conj Slot (conj Seen Value))).
    + intros w Given. apply Next. exists e. now split; [|split].
  - intros rs Len All. rewrite length_map in Len.
    assert (Actual : Text.handed marks sc env i es = code).
    { rewrite <- Code. apply Survey.handed_listed. intros e Here. split; [now apply Keep|].
      destruct (In_nth_error _ _ Here) as [n At].
      assert (InRange : n < List.length rs).
      { rewrite Len. apply nth_error_Some. now rewrite At. }
      apply nth_error_Some in InRange. destruct (nth_error rs n) as [v|] eqn:AtV; [|contradiction].
      destruct (Args.at_position _ _ _ _ _ All AtV) as (d & From & Seen & _).
      cbn [Nat.add] in From. rewrite At in From. injection From as <-. exact Seen. }
    rewrite Actual. exact (Enter _ _ _ eq_refl (eq_trans Len (eq_sym Count)) (forget_seen _ _ _ _ _ _ All)).
Qed.

End Operands.

(* The call and entry invariants meet at the same slot. A reference
   slot can be bound using reference_entry, a span using span_entry. *)
Theorem delivered_parameter : forall i code slots f sc env es R rs,
  plan i = Some (code,slots) -> kernel_function i = Some f ->
  List.length rs = List.length slots ->
  Args.positions (delivered sc env es slots R) 0 rs ->
  forall n mode, nth_error slots n = Some mode ->
  exists p v, nth_error (fn_params f) n = Some p /\ nth_error rs n = Some v /\
    matches_parameter (scope_of f) code n mode p = true /\ result R env n mode v.
Proof.
  intros * Plan Found Len All n mode At.
  pose proof (proj1 (proj2 (proj2 (function_uses _ _ Found)))) as Sig.
  unfold signature in Sig. rewrite Plan in Sig.
  destruct (formals_at _ _ _ _ _ (proj2 (andb_prop _ _ Sig)) n mode At) as (p & N & Match).
  assert (Range : n < List.length rs).
  { rewrite Len. apply nth_error_Some. now rewrite At. }
  apply nth_error_Some in Range. destruct (nth_error rs n) as [v|] eqn:Here; [|contradiction].
  destruct (Args.at_position _ _ _ _ _ All Here) as (e & use_at & _ & Position & _ & Value).
  cbn [Nat.add] in Position. rewrite At in Position. injection Position as ->.
  exists p,v. exact (conj N (conj eq_refl (conj Match Value))).
Qed.

(* Conversely, the only marked parameters are the designated
   references. The span formals themselves are ordinary named spans. *)
Theorem marked_parameter : forall i f n p, kernel_function i = Some f ->
  nth_error (fn_params f) n = Some p -> plain (par_type p) = false ->
  exists code slots tag, plan i = Some (code,slots) /\
    nth_error slots n = Some (Reference (par_name p) tag) /\
    is_reference (par_type p) = true /\
    resolved kernel_names (scope_of f) (par_type p) = Some (RVec (RClass tag)).
Proof.
  intros * Found At Mark.
  pose proof (proj1 (proj2 (proj2 (function_uses _ _ Found)))) as Sig.
  unfold signature in Sig. destruct (plan i) as [[code slots]|].
  2: { pose proof (proj1 (forallb_forall _ _) Sig _ (nth_error_In _ _ At)) as Test.
       change (plain (par_type p) = true) in Test. rewrite Mark in Test. discriminate. }
  apply andb_prop in Sig as [_ Params].
  assert (Len : List.length slots = List.length (fn_params f)).
  { clear -Params. revert Params. generalize (fn_params f), 0.
    induction slots as [|u slots IH]; intros [|q ps] j Pass; try discriminate; [reflexivity|].
    exact (f_equal S (IH _ _ (proj2 (andb_prop _ _ Pass)))). }
  assert (Range : n < List.length slots).
  { rewrite Len. apply nth_error_Some. now rewrite At. }
  apply nth_error_Some in Range. destruct (nth_error slots n) as [mode|] eqn:Place; [|contradiction].
  destruct (formals_at _ _ _ _ _ Params _ _ Place) as (u & Same & Test).
  rewrite At in Same. injection Same as <-. cbn [Nat.add] in Test.
  destruct mode; cbn [matches_parameter] in Test.
  - rewrite Mark in Test. discriminate.
  - apply andb_prop in Test as [First R]. apply andb_prop in First as [Both _].
    apply andb_prop in Both as [Name Ref]. apply String.eqb_eq in Name.
    destruct (resolved _ _ _) as [t|]; [|discriminate]. destruct t; try discriminate R.
    match type of R with context [match ?r with _ => _ end] => destruct r end; try discriminate R.
    apply Pos.eqb_eq in R as ->. exists code,slots,element. rewrite Name.
    exact (conj eq_refl (conj Place (conj Ref eq_refl))).
  - apply andb_prop in Test as [First _]. apply andb_prop in First as [_ TypeOk].
    rewrite Mark in TypeOk. discriminate.
Qed.
