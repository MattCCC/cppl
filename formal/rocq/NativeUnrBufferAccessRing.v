(* Expression forms used by ring_add and its callees. A move consumes
   only an automatic created after the entry binding. The destination
   operand of checked addition is such an automatic as well. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeCxxOperands NativeCxxOrder
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessBuiltins NativeUnrBufferAccessNames
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSpecial NativeUnrBufferAccessFrame.
From CppL Require NativeKernelArithmeticReads NativeUnrLibrary NativeUnrSource NativeUnrRun
  NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Inductive demand := AsValue | AsTest | AsLocal | AsAddress.
Definition value_mode use := match use with AsValue => true | _ => false end.
Definition test_mode use := match use with AsValue | AsTest => true | _ => false end.
Definition helper_mode h := negb (Pos.eqb h 282 || Pos.eqb h 281 || Pos.eqb h 277).
Definition helper_allowed use h es :=
  numeric_modes (modes_for (param_kinds kernel_tables) h es) && (
  (value_mode use || test_mode use && helper_mode h) &&
  match spans_of marks h with [] => true | _ => false end).
Definition identifier sc use x :=
  negb (String.eqb x "std::is_same_v") &&
  match use with
  | AsValue => true
  | AsLocal => negb (String.eqb x "type") &&
      match enumerator kernel_names sc x, scoped_lookup kernel_global sc x with
      | None,None => true | _,_ => false end
  | _ => false end.
Definition builtin_test (check : demand -> expr -> bool) use name es :=
  match es with
  | [x] => value_mode use &&
      ((String.eqb name "std::move" && check AsLocal x) ||
       (String.eqb name "std::unexpected" && check AsValue x))
  | [x;y;p] => test_mode use && String.eqb name "__builtin_add_overflow" &&
      check AsValue x && check AsValue y && check AsAddress p
  | _ => false end.
Definition brace_ok sc t :=
  match resolved kernel_names sc t with Some u => local_type_ok u | None => false end.
Definition rule (check : demand -> expr -> bool) prior sc use e :=
  match e with
  | EId x [] => identifier sc use x
  | EMember x f => value_mode use && negb (member_of f (reference_fields kernel_tables)) && check AsValue x
  | EBool _ | EStr _ | EInt _ _ => test_mode use
  | ECall (EId name []) es => builtin_test check use name es
  | ECall (EFunction h) es =>
      existsb (Pos.eqb h) prior && helper_allowed use h es && forallb (check AsValue) es
  | EBraced t es => value_mode use && brace_ok sc t &&
      (Nat.eqb (List.length es) 1 || Nat.eqb (List.length es) 2) && forallb (check AsValue) es
  | ECast _ e => test_mode use && check AsValue e
  | EUn UAddr e => match use with AsAddress => check AsLocal e | _ => false end
  | EUn UNot e => test_mode use && check AsTest e
  | EUn (UCompl | UNeg) e => test_mode use && check AsValue e
  | EBin op l r =>
      let d := match op with BLogAnd | BLogOr => AsTest | _ => AsValue end in
      test_mode use && check d l && check d r
  | ECond c l r => value_mode use && check AsTest c && check AsTest l && check AsTest r
  | _ => false end.
(* Depth is a budget only for inspecting the finite syntax. *)
Fixpoint term n prior sc := match n with
  | O => fun _ _ => false | S m => rule (term m prior sc) prior sc end.

Section Code.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n b : nat.
Variable q : place.
Variable j : nat.
Local Abbreviation run := (keeps_slot i a n b q j).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation arg := (argument i a b).
Local Abbreviation test := (atomic_result i a).
Local Abbreviation fresh := (younger i a b).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Definition needs use r :=
  match use with
  | AsValue => arg r
  | AsTest => test r
  | AsLocal => match r with RLoc p => fresh p | _ => False end
  | AsAddress => match r with RVal (VPtr (Some p)) => fresh p | _ => False end
  end.
Definition reply h := if Pos.eqb h 282 then self_result i a else if helper_mode h then test else arg.
Definition helper h := forall rs, Forall arg rs -> run (Text.call h rs) (reply h).
Definition working (env : links) := forall x l, assoc x env = Some l ->
  match l with LObj _ p => fresh p | LRef _ p => x = "type" /\ reads p | _ => False end.
Lemma no_skip : forall env, working env -> forall e, Text.drops_self env e = false.
Proof.
  intros env Env e. destruct e; try reflexivity. cbn [Text.drops_self].
  destruct (assoc _ _) as [[| | | |]|] eqn:Bound; first [reflexivity|exact (False_rect _ (Env _ _ Bound))].
Qed.
Lemma no_this : forall env, working env -> Text.this_place env = None.
Proof.
  intros env Env. unfold Text.this_place.
  destruct (assoc _ _) as [[| | | |]|] eqn:Bound; try reflexivity.
  destruct (Env _ _ Bound) as [Eq _]. discriminate.
Qed.
Lemma test_argument : forall use m, test_mode use = true ->
  run m test -> run m (needs use).
Proof.
  intros [] m Test Run;
    first [discriminate Test|exact Run|eapply frame_post; [exact Run|apply atomic_argument]].
Qed.

Lemma name_checked : forall sc env x use, working env -> identifier sc use x = true ->
  run (evaluate sc env (EId x [])) (needs use).
Proof.
  intros * Env. unfold identifier. rewrite andb_true_iff,negb_true_iff.
  intros [Name Need]. cbn [Text.eval]. rewrite Name. unfold Text.variable_named.
  destruct (assoc x env) as [[t p|t p| | |]|] eqn:Bound; try apply frame_fault.
  - pose proof (Env _ _ Bound) as Place. destruct use; try discriminate Need.
    + apply frame_done. exact (writable_read i a _ (proj1 Place)).
    + apply frame_done. exact Place.
  - destruct (Env _ _ Bound) as [-> Place]. destruct use; try discriminate Need.
    apply frame_done. exact Place.
  - destruct (existsb _ _); [rewrite (no_this _ Env); apply frame_fault|].
    destruct use; try discriminate Need.
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply frame_done. exact (constant_result _ _ _ _ _ _ (proj2 static_values) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|apply frame_fault].
        apply frame_done. exact (constant_result _ _ _ _ _ _ (proj1 static_values) G).
    + apply andb_prop in Need as [_ Check]. destruct (enumerator _ _ _); [discriminate|].
      destruct (scoped_lookup _ _ _); [discriminate|apply frame_fault].
Qed.

Local Abbreviation roles sc env := (Text.roles_in (Text.drops_self env)
  (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
  (evaluate sc env)).
Definition checks sc env (check : demand -> expr -> bool) :=
  forall e use, check use e = true -> run (evaluate sc env e) (needs use).

Lemma builtin_source : forall sc env name es P, working env ->
  (name = "std::move" \/ name = "std::unexpected" \/ name = "__builtin_add_overflow") ->
  run (L.operands false (roles sc env es) (Text.library_function kernel_layout name [])) P ->
  run (evaluate sc env (ECall (EId name []) es)) P.
Proof.
  intros * Env Names Use. cbn [Text.eval].
  destruct (assoc name env) as [[| | | |]|] eqn:Bound; try apply frame_fault.
  - exact (False_rect _ (Env _ _ Bound)).
  - destruct Names as [->|[->| ->]]; exact Use.
Qed.
Lemma builtin_checked : forall sc env check use name es, working env ->
  checks sc env check -> builtin_test check use name es = true ->
  run (evaluate sc env (ECall (EId name []) es)) (needs use).
Proof.
  intros * Env Expr Test. destruct es as [|x [|y [|out [|r rs]]]]; try discriminate Test.
  - apply andb_prop in Test as [Mode One]. destruct use; try discriminate Mode.
    apply orb_prop in One as [Move|Unexp].
    + apply andb_prop in Move as [Eq Local]. apply String.eqb_eq in Eq. subst name.
      apply builtin_source; [exact Env|now left|].
      apply frame_roles with (P:=fun _ => needs AsLocal).
      * intros. now apply no_skip.
      * intros [|[|]] e At; try discriminate At. injection At as <-. exact (Expr _ _ Local).
      * intros [|[v|p|p] [|w ws]] Len All; try discriminate Len;
          destruct All as [Fresh _]; try contradiction. apply frame_done. exact Fresh.
    + apply andb_prop in Unexp as [Eq One]. apply String.eqb_eq in Eq. subst name.
      apply builtin_source; [exact Env|now right; left|].
      apply frame_uniform; [intros; now apply no_skip| |].
      * intros e [<-|[]]. exact (Expr _ _ One).
      * intros [|r [|w ws]] Len All; try discriminate Len.
        cbn [Text.library_function]. eapply frame_bind; [|intros v V; apply frame_done; exact V].
        eapply frame_bind; [apply frame_obtain; exact (Forall_inv All)|]. intros v V.
        apply frame_done. intros u [<-|Here]; [exact I|exact (V _ Here)].
  - cbn [builtin_test] in Test. repeat rewrite andb_true_iff in Test.
    destruct Test as [[[[Mode Eq] X] Y] Last].
    apply String.eqb_eq in Eq. subst name.
    apply test_argument; [exact Mode|]. apply builtin_source; [exact Env|now right; right|].
    apply frame_roles with (P:=fun m => if Nat.eqb m 2 then needs AsAddress else arg).
    + intros. now apply no_skip.
    + intros [|[|[|[|]]]] e At; try discriminate At; injection At as <-;
        first [exact (Expr _ _ X)|exact (Expr _ _ Y)|exact (Expr _ _ Last)].
    + intros [|r [|t [|u [|w ws]]]] Len All; try discriminate Len.
      destruct All as [R [T [U _]]]. destruct u as [v| |]; try contradiction.
      destruct v; try contradiction.
      match goal with opt : option place |- _ => destruct opt; try contradiction end.
      cbn [Text.library_function]. eapply frame_bind; [|intros v V; apply frame_done; exact V].
      eapply frame_bind; [apply frame_read; apply (argument_read i a b); exact R|]. intros l _.
      eapply frame_bind; [apply frame_read; apply (argument_read i a b); exact T|]. intros d _.
      apply frame_overflow. exact U.
Qed.

Lemma helper_checked : forall sc env check use h es, working env ->
  checks sc env check -> helper h -> helper_allowed use h es = true ->
  forallb (check AsValue) es = true ->
  run (evaluate sc env (ECall (EFunction h) es)) (needs use).
Proof.
  intros * Env Expr Call Allowed Each.
  apply andb_prop in Allowed as [Modes Allowed]. apply andb_prop in Allowed as [Mode Spans].
  assert (Hand : Text.handed marks sc env h es = 0%N).
  { unfold Text.handed. destruct (spans_of marks h); [|discriminate]. destruct (filter _ _); reflexivity. }
  cbn [Text.eval]. rewrite Hand.
  assert (Kept : filter (fun e => negb (Text.drops_self env e)) es = es).
  { clear Each Modes Hand. induction es as [|e es IH]; [reflexivity|].
    cbn [filter]. rewrite (no_skip _ Env e),IH. reflexivity. }
  rewrite Kept. apply frame_units; [exact Modes| |].
  - intros e Here. exact (Expr e AsValue (proj1 (forallb_forall _ _) Each _ Here)).
  - intros rs All. eapply frame_post; [exact (Call rs All)|].
    unfold reply. destruct (Pos.eqb h 282) eqn:Main.
    + apply Pos.eqb_eq in Main. subst h. destruct use; try discriminate Mode.
      intros [v|p|p] Good; first [exact (proj1 Good)|contradiction].
    + destruct (helper_mode h), use;
        first [discriminate Mode|exact (atomic_argument i a b)|intros; assumption].
Qed.

Local Ltac leaf := apply frame_done; split; [apply O.every_leaf; [reflexivity|exact I]|exact I].

Lemma unary_checked : forall sc env check use op e, checks sc env check ->
  rule check [] sc use (EUn op e) = true ->
  run (evaluate sc env (EUn op e)) (needs use).
Proof.
  intros * Expr Test. destruct op; try discriminate Test; cbn [Text.eval].
  all: try solve [destruct use; try discriminate Test;
    eapply frame_bind; [exact (Expr e AsLocal Test)|];
    intros [v|p|p] Local; try contradiction; apply frame_done; exact Local].
  all: apply andb_prop in Test as [Mode Good]; apply test_argument; [exact Mode|];
    eapply frame_bind; [exact (Expr e _ Good)|]; intros r R.
  all: try solve [eapply frame_bind; [apply frame_truth; exact R|]; intros; leaf].
  all: eapply frame_bind; [apply frame_read; apply (argument_read i a b); exact R|]; intros v _;
    eapply frame_bind with (P:=atomic_value i a);
    [destruct v; first [apply frame_integer|apply frame_fault]|intros w W; apply frame_done; exact W].
Qed.
Lemma binary_checked : forall sc env check use op l r, checks sc env check ->
  rule check [] sc use (EBin op l r) = true ->
  run (evaluate sc env (EBin op l r)) (needs use).
Proof.
  intros * Expr Test. apply andb_prop in Test as [Both R]. apply andb_prop in Both as [Mode Lft].
  apply test_argument; [exact Mode|].
  pose proof (Expr l _ Lft) as Left. pose proof (Expr r _ R) as Right.
  destruct op; cbn [Text.eval].
  all: try match goal with
    | |- run (if ?b then _ else _) _ =>
       destruct b; [apply frame_unordered|apply frame_ordered];
         [exact Left|exact Right|exact Left|exact Right]
    end.
  all: first [apply frame_ordered; [exact Left|exact Right]
             |exact (frame_logical i a n b q j _ _ false Left Right)
             |exact (frame_logical i a n b q j _ _ true Left Right)].
Qed.

Lemma brace_form : forall N G Layout T M sc env t es,
  Text.eval N G Layout T M sc env (EBraced t es) =
  match resolved N sc t with
  | Some u => L.operands true (Text.roles_in (Text.drops_self env)
      (Text.rests N G Layout T sc env) (Text.eval N G Layout T M sc env) es)
      (fun rs => L.sequel (Text.constructed Layout T u true rs) (fun v => L.done (RVal v)))
  | None => L.fault Construct end.
Proof. reflexivity. Qed.

Lemma brace_checked : forall sc env t es, working env ->
  (List.length es = 1 \/ List.length es = 2) ->
  (forall e, In e es -> run (evaluate sc env e) arg) ->
  brace_ok sc t = true -> run (evaluate sc env (EBraced t es)) arg.
Proof.
  intros * Env Arity Each. unfold brace_ok. rewrite brace_form.
  generalize (resolved kernel_names sc t). intros [u|] OK; [|discriminate].
  apply frame_uniform; [intros; now apply no_skip|exact Each|].
  intros rs Same Values. rewrite <- Same in Arity.
  exact (frame_bind i a n b q j value rv _ _ _ _
    (frame_construct i a n b q j u rs OK Arity Values)
    (fun v V => frame_done i a n b q j rv (RVal v) arg V)).
Qed.

Lemma rule_checked : forall prior sc env check, working env ->
  (forall h, In h prior -> helper h) -> checks sc env check -> checks sc env (rule check prior sc).
Proof.
  intros * Env Calls Expr.
  intros [z suf|v|s| | | |x ts|e f| | |fn es|t es| |op e|op l r| | |c l r|t e| | | |] use Test;
    try discriminate Test.
  - apply test_argument; [exact Test|]. cbn [Text.eval].
    destruct (literal_value _ _) as [w|] eqn:Literal; [|apply frame_fault].
    destruct (NativeKernelArithmeticReads.literal_integer _ _ _ Literal) as [k ->]. leaf.
  - apply test_argument; [exact Test|]. leaf.
  - apply test_argument; [exact Test|].
    cbn [Text.eval]. eapply frame_bind; [apply frame_acquire|]. intros. leaf.
  - destruct ts; [|discriminate]. now apply name_checked.
  - apply andb_prop in Test as [Head E]. apply andb_prop in Head as [Mode Field].
    destruct use; try discriminate Mode. apply negb_true_iff in Field.
    cbn [Text.eval]. eapply frame_bind; [exact (Expr _ _ E)|]. intros u U.
    destruct (intern _ _); [rewrite Field; now apply frame_field|apply frame_fault].
  - destruct fn; try discriminate Test.
    + destruct l; [|discriminate]. exact (builtin_checked _ _ _ _ _ _ Env Expr Test).
    + apply andb_prop in Test as [Head All]. apply andb_prop in Head as [Member Mode].
      apply existsb_exists in Member as (h & InPrior & Eq). apply Pos.eqb_eq in Eq. subst h.
      exact (helper_checked _ _ _ _ _ _ Env Expr (Calls _ InPrior) Mode All).
  - cbn [rule] in Test. repeat rewrite andb_true_iff in Test.
    destruct Test as [[[Mode Ty] Arity] All]. destruct use; try discriminate Mode.
    apply orb_true_iff in Arity. rewrite !Nat.eqb_eq in Arity.
    apply brace_checked; [exact Env|exact Arity| |exact Ty].
    intros z Here. exact (Expr _ _ (proj1 (forallb_forall _ _) All z Here)).
  - exact (unary_checked _ _ _ _ _ _ Expr Test).
  - exact (binary_checked _ _ _ _ _ _ _ Expr Test).
  - cbn [rule] in Test. repeat rewrite andb_true_iff in Test. destruct Test as [[[Mode C] Left] Right].
    destruct use; try discriminate Mode. cbn [Text.eval].
    eapply frame_bind; [exact (Expr _ _ C)|]. intros z' Z.
    eapply frame_bind; [now apply frame_truth|]. intros t _.
    destruct t; apply frame_arm;
      [exact (Expr _ _ Left)|apply arm_constant|exact (Expr _ _ Right)|apply arm_constant].
  - apply andb_prop in Test as [Mode E]. apply test_argument; [exact Mode|].
    cbn [Text.eval]. destruct (resolved _ _ _); [|apply frame_fault].
    eapply frame_bind; [exact (Expr _ _ E)|]. intros u U.
    eapply frame_bind; [apply frame_read; apply (argument_read i a b); exact U|]. intros v _.
    eapply frame_bind; [apply frame_cast|]. intros w W. apply frame_done. exact W.
Qed.
Theorem term_checked : forall depth prior sc env, working env ->
  (forall h, In h prior -> helper h) -> checks sc env (term depth prior sc).
Proof.
  induction depth; intros * Env Calls; [intros e use Test; discriminate|].
  apply rule_checked; [exact Env|exact Calls|now apply IHdepth].
Qed.
End Code.
