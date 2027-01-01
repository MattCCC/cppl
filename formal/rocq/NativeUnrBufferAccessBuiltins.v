(* Permission propagation for construction, conditional arms and the
   free functions of the library. Operand positions refer to the actual
   arguments after removal of a recursive lambda's self argument. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxValue NativeCxxMachine
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeCxxOperands NativeCxxOrder
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrMarks
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessLibrary NativeUnrBufferReview.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrArgumentPositions NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Builtins.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

Lemma initial_values : forall vs, Forall results vs -> results (VInit vs).
Proof.
  intros vs All x [<-|Inside]; [exact I|].
  apply in_flat_map in Inside as [v [InV Here]].
  exact (proj1 (Forall_forall _ _) All _ InV x Here).
Qed.

Lemma values_result : forall args, Forall gives args -> yields
  ((fix go (rs : list rv) : L.prog (list value) := match rs with
    | [] => L.done []
    | r :: rs => L.sequel (L.obtain r) (fun v =>
        L.sequel (go rs) (fun vs => L.done (v :: vs))) end) args) (Forall results).
Proof.
  intros args All. induction All as [|r rs Good Tail IH]; [apply done_result; constructor|].
  cbn beta iota. eapply bind_result; [apply obtain_result; exact Good|]. intros v V.
  eapply bind_result; [exact IH|]. intros vs Values. apply done_result. now constructor.
Qed.

Lemma single_value : forall t r, gives r ->
  yields (L.sequel (L.obtain r) (fun v => L.initialize kernel_layout t (VInit [v]))) results.
Proof.
  intros * Good. eapply bind_result; [apply obtain_result; exact Good|]. intros v V.
  apply initialize_result, initial_values. now constructor.
Qed.

Theorem constructed_result : forall t braces args, Forall gives args ->
  yields (Text.constructed kernel_layout kernel_tables t braces args) results.
Proof.
  intros t braces args All. unfold Text.constructed. destruct (aggregate _ _ _); [|apply fault_result].
  destruct args as [|r [|s rs]].
  - apply given_result. intros w Eq. exact (permitted_blank _ _ _ _ _ Eq).
  - destruct braces; [destruct t|]; first [apply into_result; exact (Forall_inv All)
      |apply single_value; exact (Forall_inv All)].
  - unfold Text.construct. eapply bind_result; [exact (values_result _ All)|].
    intros vs Values. now apply initialize_result, initial_values.
Qed.

Lemma arguments_result : forall one es, (forall e, In e es -> yields (one e) gives) ->
  yields (Text.argument_list one es) (Forall results).
Proof.
  intros one es. induction es as [|e es IH]; intros All; [apply done_result; constructor|].
  cbn [Text.argument_list]. eapply bind_result; [apply All; now left|]. intros r Good.
  eapply bind_result; [apply obtain_result; exact Good|]. intros v V.
  eapply bind_result; [apply IH; intros; apply All; now right|]. intros vs Values.
  apply done_result. now constructor.
Qed.

Lemma settled_arm : forall copy r, gives r ->
  yields (match copy, r with
    | CopyNone, _ | CopyUnknown, RVal _ => L.done r
    | CopyValue, _ => L.sequel (L.obtain r) (fun v => L.done (RVal v))
    | CopyUnknown, _ => L.fault Construct
    end) gives.
Proof.
  intros [] r Good.
  - apply done_result. exact Good.
  - eapply bind_result; [apply obtain_result; exact Good|]. intros v V. apply done_result. exact V.
  - destruct r; first [apply done_result; exact Good|apply fault_result].
Qed.

Lemma take_arm_result : forall rule how m, yields m gives ->
  (forall v, rule = ArmValue v -> results v) -> yields (Text.take_arm rule how m) gives.
Proof.
  intros [] how m Run Constant; cbn [Text.take_arm].
  - destruct how; [exact Run| |].
    + eapply bind_result; [exact Run|]. intros r R. exact (settled_arm CopyValue r R).
    + eapply bind_result; [exact Run|]. intros r R. exact (settled_arm CopyUnknown r R).
  - eapply bind_result; [exact Run|]. intros r R.
    eapply bind_result; [apply read_result; exact R|]. intros v _.
    destruct v; try apply fault_result. destruct (ikind_eqb _ _); [|apply fault_result].
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - apply done_result. exact (Constant _ eq_refl).
  - eapply bind_result; [exact Run|]. intros r R.
    eapply bind_result with (P := results).
    + destruct r; first [apply done_result; exact R|apply peek_result; exact R
      |apply peek_result, writable_read; exact R].
    + intros v _. destruct v; first [apply fault_result|exact (settled_arm how r R)].
  - apply fault_result.
Qed.

(* Only converted literals and an empty optional are supplied as
   constants by the conditional-expression rules. *)
Lemma arm_constant : forall e t u v, arm_rule_of e t u = ArmValue v -> results v.
Proof.
  intros e t u v. unfold arm_rule_of. destruct (is_nullopt e).
  - destruct t as [t|]; [destruct t|]; try discriminate.
    intros Eq. injection Eq as <-. apply O.every_leaf; [reflexivity|exact I].
  - repeat lazymatch goal with
    | |- ArmValue _ = _ -> _ => intros Eq; injection Eq as <-; apply O.every_leaf; [reflexivity|exact I]
    | |- (match ?s with _ => _ end) = _ -> _ => destruct s
    | _ => discriminate
    end.
Qed.

Lemma value_result : forall m, yields m results ->
  yields (L.sequel m (fun v => L.done (RVal v))) gives.
Proof.
  intros m Get. eapply bind_result; [exact Get|]. intros v V. apply done_result. exact V.
Qed.

Lemma unique_result : forall t r, gives r -> yields (L.make_unique kernel_layout t r) results.
Proof.
  intros t r Good. unfold L.make_unique. eapply bind_result with (P := fun _ => True).
  - destruct t; try solve [apply done_result; exact I].
    intros K k Catch Ret. apply protect_remember. intros M. apply Ret. exact I.
  - intros u _. eapply bind_result; [apply acquire_result|]. intros _ _.
    eapply bind_result; [apply into_result; exact Good|]. intros v V.
    apply done_result. intros z [<-|Here]; [exact I|exact (V _ Here)].
Qed.
Lemma shared_result : yields L.make_shared results.
Proof.
  intros K k Catch Ret. apply protect_acquire; [exact Catch|]. apply protect_issue. intro j.
  apply Ret, O.every_leaf; [reflexivity|exact I].
Qed.
Local Ltac done_leaf := apply done_result, O.every_leaf; [reflexivity|exact I].
Lemma string_result : forall v, yields (L.to_string v) results.
Proof.
  intros v. destruct v; try apply fault_result. destruct k; try apply fault_result.
  all: intros K ret Catch Next; apply protect_acquire;
    [exact Catch|apply Next, O.every_leaf; [reflexivity|exact I]].
Qed.
Lemma bit_width_result : forall v, yields (L.bit_width v) results.
Proof. intro v. destruct v; try apply fault_result. destruct k; first [apply fault_result|done_leaf]. Qed.
Lemma maximum_result : forall t, yields (L.limit_max t) results.
Proof. intro t. destruct t; try apply fault_result. destruct k; first [apply fault_result|done_leaf]. Qed.
Lemma ordering_result : forall f v, yields (L.ordering f v) results.
Proof. intros f v. destruct v; first [apply fault_result|done_leaf]. Qed.
Lemma extremum_result : forall b x y, yields (L.extremum b x y) results.
Proof.
  intros b x y. destruct x; try apply fault_result. destruct y; try apply fault_result.
  cbn [L.extremum]. destruct (ikind_eqb _ _); [done_leaf|apply fault_result].
Qed.

Lemma swap_result : forall x y, write_target i a x -> write_target i a y ->
  yields (L.swap x y) gives.
Proof.
  intros [|p|] [|q|] Left Right; try apply fault_result.
  specialize (Left p eq_refl). specialize (Right q eq_refl).
  intros K k Catch Ret. apply protect_load; [now apply writable_read|]. intros v V.
  apply protect_load; [now apply writable_read|]. intros w W.
  apply protect_write; [exact Left|exact W|]. apply protect_write; [exact Right|exact V|].
  apply Ret, O.every_leaf; [reflexivity|exact I].
Qed.

Definition output_place v := forall p, v = VPtr (Some p) -> writes p.
Lemma overflowing_result : forall op x y out, output_place out ->
  yields (L.overflowing op x y out) results.
Proof.
  intros * Out. destruct x; try apply fault_result. destruct y; try apply fault_result.
  destruct out; try apply fault_result. destruct p as [p|]; [|apply fault_result].
  specialize (Out p eq_refl). intros K cont Catch Ret.
  apply protect_peek; [now apply writable_read|]. intros old _. destruct old; try apply protect_fault.
  all: cbn [L.sequel L.store L.done]; apply protect_write;
    [exact Out|apply O.every_leaf; [reflexivity|exact I]
    |apply Ret, O.every_leaf; [reflexivity|exact I]].
Qed.

Definition moves name := String.eqb name "std::move" || String.eqb name "std::forward".
Definition overflow name := String.eqb name "__builtin_add_overflow" ||
  String.eqb name "__builtin_sub_overflow" || String.eqb name "__builtin_mul_overflow".

(* Only the output pointer of the overflow operations is written
   through. The value of that pointer is read after operand evaluation. *)
Definition argument_right name j r :=
  gives r /\
  (moves name = true \/ name = "std::swap" -> write_target i a r) /\
  (overflow name = true -> j = 2 -> yields (L.read r) output_place).

Lemma unary_builtin : forall name ts r, gives r ->
  (moves name = true -> write_target i a r) ->
  yields (Text.library_function kernel_layout name ts [r]) gives.
Proof.
  intros * Good Right. cbn [Text.library_function]. fold (moves name).
  destruct (moves name).
  { apply done_result. destruct r; first [exact Good|exact (Right eq_refl _ eq_refl)]. }
  destruct (String.eqb name "std::addressof");
    [destruct r; try apply fault_result; apply done_result, O.every_leaf; [reflexivity|exact Good]|].
  destruct (String.eqb name "std::back_inserter");
    [destruct r; try apply fault_result; apply done_result, O.every_leaf; [reflexivity|exact Good]|].
  destruct (String.eqb name "std::holds_alternative").
  { destruct ts as [|[t|] [|u us]]; try apply fault_result.
    eapply bind_result; [apply holds_result; exact Good|]. intros b _. done_leaf. }
  destruct (String.eqb name "std::get_if").
  { destruct ts as [|[t|] [|u us]]; try apply fault_result. now apply get_if_result. }
  destruct (String.eqb name "std::get").
  { destruct ts as [|[t|] [|u us]]; try apply fault_result. now apply alternative_result. }
  destruct (String.eqb name "std::unexpected").
  { apply value_result. eapply bind_result; [apply obtain_result; exact Good|].
    intros v V. apply done_result. intros z [<-|Here]; [exact I|exact (V _ Here)]. }
  destruct (String.eqb name "std::to_string").
  { apply value_result. eapply bind_result; [apply read_result; exact Good|].
    intros v _. apply string_result. }
  destruct (String.eqb name "std::make_unique").
  { destruct ts as [|[t|] [|u us]]; try apply fault_result. now apply value_result, unique_result. }
  repeat lazymatch goal with
  | |- yields (if ?b then _ else _) _ => destruct b
  | |- yields (L.fault _) _ => apply fault_result
  | _ => apply value_result; eapply bind_result; [apply read_result; exact Good|];
         intros v _; first [apply bit_width_result|apply ordering_result]
  end.
Qed.

Lemma binary_builtin : forall name ts x y, gives x -> gives y ->
  (name = "std::swap" -> write_target i a x /\ write_target i a y) ->
  yields (Text.library_function kernel_layout name ts [x;y]) gives.
Proof.
  intros * X Y Rights. cbn [Text.library_function]. destruct (_ || _).
  - eapply bind_result; [apply read_result; exact X|]. intros v V.
    eapply bind_result; [apply read_result; exact Y|]. intros w W.
    destruct ts as [|[t|] [|u us]]; try solve [apply value_result, extremum_result].
    eapply bind_result; [apply conversion_result; exact V|]. intros v' _.
    eapply bind_result; [apply conversion_result; exact W|]. intros w' _.
    apply value_result, extremum_result.
  - destruct (String.eqb_spec name "std::swap") as [Eq|]; [|apply fault_result].
    destruct (Rights Eq). now apply swap_result.
Qed.

Theorem library_function_result : forall name ts rs,
  Args.positions (argument_right name) 0 rs ->
  yields (Text.library_function kernel_layout name ts rs) gives.
Proof.
  intros name ts [|x [|y [|out [|d rest]]]] Rights.
  - cbn [Text.library_function]. destruct (String.eqb name "std::make_shared");
      [apply value_result, shared_result|].
    destruct (String.eqb name "std::numeric_limits::max"); [|apply fault_result].
    destruct ts as [|[t|] [|u us]]; try apply fault_result. apply value_result, maximum_result.
  - destruct Rights as [[X [Move _]] _]. apply unary_builtin; [exact X|].
    intros Eq. apply Move. now left.
  - destruct Rights as [[X [Left _]] [[Y [Right _]] _]]. apply binary_builtin; [exact X|exact Y|].
    intros Eq. split; [apply Left|apply Right]; now right.
  - destruct Rights as [[X _] [[Y _] [[_ [_ Out]] _]]]. cbn [Text.library_function].
    destruct (String.eqb_spec name "__builtin_add_overflow") as [->|];
      [|destruct (String.eqb_spec name "__builtin_sub_overflow") as [->|];
        [|destruct (String.eqb_spec name "__builtin_mul_overflow") as [->|]; [|apply fault_result]]].
    all: apply value_result; eapply bind_result; [apply read_result; exact X|]; intros v _;
      eapply bind_result; [apply read_result; exact Y|]; intros w _;
      eapply bind_result; [exact (Out eq_refl eq_refl)|]; intros z Z; now apply overflowing_result.
  - apply fault_result.
Qed.

Lemma filtered_roles : forall skip still one es,
  Text.roles_in skip still one es =
  map (fun e => Text.operand_of e (still e) (one e)) (filter (fun e => negb (skip e)) es).
Proof. exact Args.roles_filter. Qed.

Lemma roles_result : forall A braces skip still one es (k : list rv -> L.prog A) Q,
  (forall e, In e es -> yields (one e) gives) ->
  (forall rs, List.length rs <= List.length es -> Forall gives rs -> yields (k rs) Q) ->
  yields (L.operands braces (Text.roles_in skip still one es) k) Q.
Proof.
  intros * Each Finish. apply operands_result.
  - intros u Here. rewrite filtered_roles in Here. apply in_map_iff in Here as [e [<- H]].
    apply filter_In in H as [H _]. exact (Each e H).
  - intros rs Len All. apply Finish; [rewrite Len; apply Args.roles_bound|exact All].
Qed.

Theorem list_result : forall sc env es, (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (EList es)) gives.
Proof.
  intros * Each. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [apply arguments_result; exact Each|]. intros vs Values.
  apply done_result. now apply initial_values.
Qed.

(* A prvalue materializes a fresh parameter object. In particular it
   cannot give an rvalue-reference parameter an existing lvalue alias. *)
Definition prvalue r := match r with RVal v => results v | _ => False end.

Theorem braced_prvalue : forall sc env t es, (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (EBraced t es)) prvalue.
Proof.
  intros * Each. unfold evaluated. cbn [Text.eval]. destruct (resolved _ _ _); [|apply fault_result].
  apply roles_result; [exact Each|]. intros rs _ All.
  eapply bind_result; [now apply constructed_result|]. intros v V. apply done_result. exact V.
Qed.

Theorem braced_result : forall sc env t es, (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (EBraced t es)) gives.
Proof.
  intros * Each. eapply widen_result; [exact (braced_prvalue _ _ _ _ Each)|].
  intros [] V; [exact V|contradiction|contradiction].
Qed.

Theorem conditional_result : forall sc env e x y,
  yields (evaluated sc env e) gives -> yields (evaluated sc env x) gives ->
  yields (evaluated sc env y) gives -> yields (evaluated sc env (ECond e x y)) gives.
Proof.
  intros * Test Left Right. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Test|]. intros r R.
  eapply bind_result; [apply truth_result; exact R|]. intros b _.
  destruct b; apply take_arm_result; [exact Left|apply arm_constant|exact Right|apply arm_constant].
Qed.

Theorem init_value_result : forall sc env t init,
  (forall e, In e (match init with INone => [] | IEq x => [x] | IParen es | IBrace es => es end) ->
    yields (evaluated sc env e) gives) ->
  yields (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks
    sc env t init) results.
Proof.
  intros sc env t [] Each; cbn [Text.init_value].
  - destruct (aggregate _ _ _); [|apply fault_result].
    apply given_result. intros w Eq. exact (permitted_default _ _ _ _ _ Eq).
  - eapply bind_result; [apply Each; now left|]. intros r Good. now apply into_result.
  - apply roles_result; [exact Each|]. intros rs _ All. now apply constructed_result.
  - apply roles_result; [exact Each|]. intros rs _ All. now apply constructed_result.
Qed.

Lemma type_arguments_result : forall A sc env ts (k : list (option rty) -> L.prog A) Q,
  (forall x p, assoc x env = Some (LTypeOf p) -> reads p) ->
  (forall us, yields (k us) Q) ->
  yields (Text.type_arguments kernel_names sc env ts k) Q.
Proof.
  intros A sc env ts. induction ts as [|t ts IH]; intros k Q TypeOf Finish; [apply Finish|].
  cbn [Text.type_arguments].
  destruct (match t with TyName x [] => assoc x env | _ => None end) as [[| | | |p]|] eqn:Tag;
    try solve [apply IH; [exact TypeOf|intro; apply Finish]].
  destruct t; try discriminate Tag. destruct l; try discriminate Tag.
  eapply bind_result; [apply peek_result; exact (TypeOf _ _ Tag)|]. intros v _.
  apply IH; [exact TypeOf|intro; apply Finish].
Qed.

Definition call_arguments env es := filter (fun e => negb (Text.drops_self env e)) es.

Lemma builtin_operands : forall sc env name us es,
  (forall j e, nth_error (call_arguments env es) j = Some e ->
    yields (evaluated sc env e) (argument_right name j)) ->
  yields (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) (Text.library_function kernel_layout name us)) gives.
Proof.
  intros * Each K ret Catch Return.
  apply (Args.operand_positions (argument_right name) (protects i a n K)).
  - apply protect_fault.
  - apply protect_choose.
  - apply protect_arrange.
  - intros j u Here. apply indexed_in in Here as [_ At].
    rewrite Nat.sub_0_r, filtered_roles, nth_error_map in At. fold (call_arguments env es) in At.
    destruct (nth_error (call_arguments env es) j) as [e|] eqn:E; [|discriminate].
    injection At as <-. intros h Next. exact (Each j e E K h Catch Next).
  - intros rs _ Rights. exact (library_function_result name us rs Rights K ret Catch Return).
Qed.

Theorem builtin_call : forall sc env name ts es, assoc name env = None ->
  String.eqb name "std::visit" = false -> String.eqb name "std::ranges::merge" = false ->
  (is_library name && negb (String.eqb name "std::string")) = true ->
  (forall x p, assoc x env = Some (LTypeOf p) -> reads p) ->
  (forall j e, nth_error (call_arguments env es) j = Some e ->
    yields (evaluated sc env e) (argument_right name j)) ->
  yields (evaluated sc env (ECall (EId name ts) es)) gives.
Proof.
  intros * Global Other Merge Kind TypeOf Each. unfold evaluated. cbn [Text.eval].
  rewrite Global, Other, Merge, Kind. apply type_arguments_result; [exact TypeOf|].
  intro us. apply builtin_operands. exact Each.
Qed.

Theorem constructor_call : forall sc env name ts es, assoc name env = None ->
  String.eqb name "std::visit" = false -> String.eqb name "std::ranges::merge" = false ->
  (is_library name && negb (String.eqb name "std::string")) = false ->
  (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (ECall (EId name ts) es)) gives.
Proof.
  intros * Global Other Merge Kind Each. unfold evaluated. cbn [Text.eval].
  rewrite Global, Other, Merge, Kind. destruct (resolved _ _ _); [|apply fault_result].
  apply roles_result; [exact Each|]. intros rs _ All. now apply value_result, constructed_result.
Qed.

(* Taking the address of a writable location yields the exact permission
   required by the third operand, even when its evaluation is reordered. *)
Lemma address_output : forall sc env name j e, yields (evaluated sc env e) (write_target i a) ->
  yields (evaluated sc env (EUn UAddr e)) (argument_right name j).
Proof.
  intros * Source. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Source|]. intros [v|p|p] Good; try apply fault_result.
  specialize (Good p eq_refl). apply done_result. split.
  - apply O.every_leaf; [reflexivity|now apply writable_read].
  - split; [intros _ q; discriminate|]. intros _ _. apply done_result.
    intros q Eq. injection Eq as <-. exact Good.
Qed.

Definition output_form e :=
  match e with
  | ECall (EId name _) es => negb (overflow name) ||
      match es with [_;_;EUn UAddr (EId _ [])] => true | _ => false end
  | _ => true
  end.

Lemma captured_output : forall j f name ts es,
  kernel_function j = Some f -> In (ECall (EId name ts) es) (function_expressions f) ->
  overflow name = true -> exists x y s, es = [x;y;EUn UAddr (EId s [])].
Proof.
  assert (Checked : forallb (fun row => at_heap_level (snd row) ||
    forallb output_form (function_expressions (snd row))) kernel_functions = true)
    by (vm_compute; reflexivity).
  intros * Found Here Name. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  apply forallb_forall with (x := (j,f)) in Checked; [|exact (lookup_in _ _ _ _ Look)].
  cbn [snd] in Checked. rewrite Level in Checked. cbn [orb] in Checked.
  apply forallb_forall with (x := ECall (EId name ts) es) in Checked; [|exact Here].
  cbn [output_form] in Checked. rewrite Name in Checked. cbn [negb orb] in Checked.
  destruct es as [|x [|y [|out rest]]]; try discriminate Checked.
  destruct out; try discriminate Checked. destruct u; try discriminate Checked.
  destruct out; try discriminate Checked. destruct l; try discriminate Checked.
  destruct rest; try discriminate Checked.
  now eexists _, _, _.
Qed.

Theorem builtin_argument : forall j f sc env name ts es pos e,
  kernel_function j = Some f -> In (ECall (EId name ts) es) (function_expressions f) ->
  nth_error (call_arguments env es) pos = Some e ->
  yields (evaluated sc env e) gives ->
  (moves name = true \/ name = "std::swap" ->
     yields (evaluated sc env e) (fun r => gives r /\ write_target i a r)) ->
  (forall s, overflow name = true -> pos = 2 -> e = EUn UAddr (EId s []) ->
     yields (evaluated sc env (EId s [])) (write_target i a)) ->
  yields (evaluated sc env e) (argument_right name pos).
Proof.
  intros * Found Here At Ordinary Move Out.
  destruct (overflow name && Nat.eqb pos 2) eqn:Test.
  - apply andb_true_iff in Test as [Over Pos]. apply Nat.eqb_eq in Pos. subst pos.
    destruct (captured_output _ _ _ _ _ Found Here Over) as (x & y & s & ->).
    unfold call_arguments in At. cbn [filter] in At.
    destruct (Text.drops_self env x), (Text.drops_self env y); try discriminate At.
    injection At as <-. apply address_output. exact (Out s Over eq_refl eq_refl).
  - assert (No : overflow name = true -> pos = 2 -> False).
    { intros Over ->. rewrite Over in Test. discriminate. }
    destruct (moves name || String.eqb name "std::swap") eqn:Writes.
    + rewrite orb_true_iff, String.eqb_eq in Writes.
      eapply widen_result; [exact (Move Writes)|]. intros r [Good Right].
      split; [exact Good|]. split; [intro; exact Right|].
      intros H P. exact (False_rect _ (No H P)).
    + rewrite orb_false_iff, String.eqb_neq in Writes.
      eapply widen_result; [exact Ordinary|]. intros r Good. split; [exact Good|].
      destruct Writes as [NoMove NoSwap]. split.
      * intros [MoveEq|Swap]; [rewrite MoveEq in NoMove; discriminate|contradiction].
      * intros H P. exact (False_rect _ (No H P)).
Qed.
End Builtins.
