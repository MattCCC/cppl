(* The capture supplies the addresses passed to numbered functions.
   Track argument positions across all choices, then bind those same
   values to the actual formal parameters and span conversion codes. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module Survey := NativeUnrMarksSurvey.
Module Args := NativeUnrArgumentPositions.

Fixpoint ordinary_codes code n slots :=
  match slots with
  | [] => true
  | slot::rest =>
    match slot with
    | W.Ordinary => match spanning marks code n with
                    | None => ordinary_codes code (S n) rest | _ => false end
    | _ => ordinary_codes code (S n) rest
    end
  end.

Lemma plan_codes : forall j code slots, W.plan j = Some (code,slots) ->
  ordinary_codes code 0 slots = true.
Proof.
  intros * Plan. unfold W.plan in Plan.
  repeat match type of Plan with context [if ?c then _ else _] =>
    destruct c; [injection Plan as <- <-; vm_compute; reflexivity|] end.
  discriminate.
Qed.

Definition matching_names sc ps :=
  forall p, In p ps -> W.named sc (par_name p) = negb (W.plain (par_type p)).

Lemma formal_names : forall j f, kernel_function j = Some f ->
  matching_names (scope_of f) (fn_params f).
Proof.
  intros * Found p Here. unfold W.named,W.plain.
  rewrite (W.exact_name j f _ (par_type p) Found).
  - destruct (named_class _ _); reflexivity.
  - unfold function_binders. apply in_or_app. left. apply in_map_iff. now exists p.
Qed.

Section Handles.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).

Definition local_right sc x l :=
  match l with
  | LObj _ p => if W.named sc x then held p else writes p
  | LRef _ p => if W.named sc x then held p else reads p
  | LTypeOf p => reads p
  | _ => True
  end.
Definition locals sc env :=
  W.lexical env /\ forall x l, assoc x env = Some l -> local_right sc x l.

Lemma locals_empty : forall sc, locals sc [].
Proof. intros. split; [apply W.lexical_empty|intros; discriminate]. Qed.
Lemma locals_cons : forall sc x l env, locals sc env ->
  (match l with LFun _ => W.reserved x = false | _ => True end) ->
  local_right sc x l -> locals sc ((x,l)::env).
Proof.
  intros * [Names Rights] Name R. split; [now apply W.lexical_cons|].
  intros y u. cbn [assoc]. destruct (String.eqb_spec y x) as [->|].
  - intro Eq. injection Eq as <-. exact R.
  - apply Rights.
Qed.

Lemma local_handle : forall sc env x p, locals sc env -> W.named sc x = true ->
  source_binding env x p -> held p.
Proof.
  intros * [_ Rights] Name [t [Bound|Bound]];
    pose proof (Rights _ _ Bound) as Local; cbn [local_right] in Local; now rewrite Name in Local.
Qed.

Definition matches_value slot r :=
  match slot with
  | W.Ordinary => gives r
  | W.Reference _ _ | W.Span _ => exists p, r = RLoc p /\ held p
  end.

Lemma slot_right : forall sc env es slots pos v, locals sc env ->
  W.aligned (W.actual sc) slots es = true ->
  W.delivered sc env es slots (fun _ => gives) pos v ->
  forall slot, nth_error slots pos = Some slot -> matches_value slot v.
Proof.
  intros * Locals Aligned (e & use & At & Mode & _ & Value) slot Find.
  rewrite Find in Mode. injection Mode as <-.
  destruct (proj2 (W.aligned_at _ _ _ _ _ Aligned) _ _ At) as (u & Eq & Actual).
  rewrite Find in Eq. injection Eq as <-. destruct slot; [exact Value| |].
  all: destruct Value as (p & Bind & ->); exists p; split; [reflexivity|];
    eapply local_handle; [exact Locals| |exact Bind];
    destruct e; try discriminate Actual; destruct l; try discriminate Actual;
    cbn [W.actual] in Actual; apply andb_prop in Actual as [Name Mark];
    apply String.eqb_eq in Name as ->; exact Mark.
Qed.

Lemma pair_by_position : forall slots rs (R : W.use -> rv -> Prop),
  List.length rs = List.length slots ->
  (forall pos slot v, nth_error slots pos = Some slot -> nth_error rs pos = Some v -> R slot v) ->
  Forall2 R slots rs.
Proof.
  intros slots rs R. revert rs.
  induction slots as [|u slots IH]; intros [|v rs] Len Pairs; try discriminate Len.
  - constructor.
  - constructor; [exact (Pairs 0 _ _ eq_refl eq_refl)|].
    apply IH; [now injection Len|]. intro pos. exact (Pairs (S pos)).
Qed.

Lemma arguments_match : forall sc env es slots rs, locals sc env ->
  W.aligned (W.actual sc) slots es = true ->
  List.length rs = List.length slots ->
  Args.positions (W.delivered sc env es slots (fun _ => gives)) 0 rs ->
  Forall2 matches_value slots rs.
Proof.
  intros * Locals Aligned Len All.
  apply pair_by_position; [exact Len|].
  intros * Slot Arg. eapply slot_right; [exact Locals|exact Aligned| |exact Slot].
  exact (Args.at_position _ _ _ _ _ All Arg).
Qed.

Definition parameters sc env :=
  locals sc env /\ forall x l, assoc x env = Some l -> object_link l.

Lemma parameters_empty : forall sc, parameters sc [].
Proof. intro sc. split; [apply locals_empty|intros; discriminate]. Qed.
Lemma add_parameter : forall sc x l env, parameters sc env -> object_link l ->
  local_right sc x l -> parameters sc ((x,l)::env).
Proof.
  intros * [Names Only] Obj Right. split.
  - apply locals_cons; [exact Names|destruct l; first [exact I|contradiction]|exact Right].
  - intros y u. cbn [assoc]. destruct (String.eqb y x).
    + intro Eq. injection Eq as <-. exact Obj.
    + apply Only.
Qed.
Lemma parameters_linked : forall sc env, parameters sc env -> @linked stack_only unobserved env.
Proof.
  intros * [_ Only]. split; intros x f Bind; contradiction (Only _ _ Bind).
Qed.

Definition writable_name env x := exists p, binding_at env x p /\ writes p.
Definition installed needs ps env ls :=
  forall x, needs x = true -> In x (map par_name ps) \/ writable_name env x ->
  writable_name ls x.

(* Preserve the write privilege only for the reference arguments
   selected by the caller. A span parameter receives a separate object. *)
Definition needs_target needs p r :=
  needs (par_name p) = true -> is_reference (par_type p) = true -> A.write_target i a r.
Definition supplied_targets needs ps args :=
  forall d p r, nth_error ps d = Some p -> nth_error args d = Some r -> needs_target needs p r.

Lemma installed_slot : forall needs p l env,
  (match l with
   | LObj _ q | LRef _ q => needs (par_name p) = true -> writes q
   | _ => False end) ->
  installed needs [p] env ((par_name p,l)::env).
Proof.
  intros * Right x Use InX.
  destruct (String.eqb_spec x (par_name p)) as [->|Other].
  - destruct l; try contradiction.
    + eexists. split; [eexists; left; cbn [assoc]; now rewrite String.eqb_refl|exact (Right Use)].
    + eexists. split; [eexists; right; cbn [assoc]; now rewrite String.eqb_refl|exact (Right Use)].
  - destruct InX as [[Eq|[]]|(q & [t [Bound|Bound]] & W)].
    + symmetry in Eq. contradiction.
    + exists q. split; [exists t; left; cbn [assoc]; rewrite (proj2 (String.eqb_neq _ _) Other); exact Bound|exact W].
    + exists q. split; [exists t; right; cbn [assoc]; rewrite (proj2 (String.eqb_neq _ _) Other); exact Bound|exact W].
Qed.

Lemma install_plain : forall needs p r l env,
  needs_target needs p r -> binding_right i a (par_type p) r l ->
  installed needs [p] env ((par_name p,l)::env).
Proof.
  intros * Target Bound. apply installed_slot.
  destruct l; try contradiction.
  - destruct Bound as (_ & b & -> & Free). exact (fun _ => Free).
  - destruct Bound as [Ref [_ [Write _]]]. intro Use. exact (Write (Target Use Ref)).
Qed.

Lemma install_more : forall needs p ps env mid ls,
  installed needs [p] env mid -> installed needs ps mid ls ->
  installed needs (p::ps) env ls.
Proof.
  intros * Head Tail x Want InX. apply Tail; [exact Want|].
  destruct InX as [[Eq|More]|Old].
  - right. apply Head; [exact Want|now left; left].
  - now left.
  - right. apply Head; [exact Want|now right].
Qed.

(* Keep the actual link for each ordinary formal. The suffix records
   the bindings made afterwards, including any shadowing. *)
Definition ordinary_bindings slots ps args ls :=
  forall d p r, nth_error ps d = Some p -> nth_error args d = Some r ->
    nth_error slots d = Some W.Ordinary ->
    exists l env, binding_right i a (par_type p) r l /\
      binds_names (map par_name (skipn (S d) ps)) ((par_name p,l)::env) ls.

(* Direct operands are still recorded exactly by [matches_value].
   A span can also arrive as the result of its conversion. *)
Definition prepared_value slot r :=
  match slot with
  | W.Span _ => matches_value slot r \/ (exists v, r = RVal v /\ gives r)
  | _ => matches_value slot r
  end.

Lemma raw_prepared : forall slots args, Forall2 matches_value slots args ->
  Forall2 prepared_value slots args.
Proof.
  intros slots args All. induction All; [constructor|]. constructor; [|assumption].
  destruct x; [assumption|assumption|now left].
Qed.

Lemma bind_actuals : forall needs sc code slots ps args pos env (k : links -> L.prog rv) Q,
  W.formals sc code pos slots ps = true -> ordinary_codes code pos slots = true ->
  matching_names sc ps -> Forall2 prepared_value slots args -> parameters sc env ->
  supplied_targets needs ps args ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, parameters sc ls -> binds_names (map par_name ps) env ls ->
    installed needs ps env ls -> ordinary_bindings slots ps args ls -> checked (k ls) Q) ->
  checked (Text.bind_entry kernel_names kernel_layout marks sc code pos ps args env k) Q.
Proof.
  intros needs sc code slots ps args pos env k Q Form Codes Names Pairs.
  revert ps pos env Form Codes Names.
  induction Pairs as [|slot r slots rs Arg Pairs IH];
    intros [|formal ps] pos env Form Codes Names Env Targets Scoped Body; try discriminate Form.
  - apply Body; [exact Env|constructor| |].
    + intros x Need [[]|H]. exact H.
    + intros [|d] p v Bad; discriminate.
  - cbn [W.formals] in Form. apply andb_prop in Form as [Form Tail].
    pose proof (Names formal (or_introl eq_refl)) as Name.
    assert (Rest : matching_names sc ps) by (intros u H; apply Names; now right).
    pose proof (Targets 0 _ _ eq_refl eq_refl) as Target.
    assert (Remaining : supplied_targets needs ps rs) by (intro d; exact (Targets (S d))).
    assert (Continue : forall l, object_link l ->
      (slot = W.Ordinary -> binding_right i a (par_type formal) r l) ->
      let mid := (par_name formal,l)::env in installed needs [formal] env mid ->
      forall ls, parameters sc ls -> binds_names (map par_name ps) mid ls ->
      installed needs ps mid ls -> ordinary_bindings slots ps rs ls -> checked (k ls) Q).
    { intros l Obj R mid H ls E Names' T Given.
      apply Body; [exact E| |exact (install_more _ _ _ _ _ _ H T)|].
      - apply AddName with (l:=l); assumption.
      - intros [|d] p v At Value Mode.
        + injection At as <-. injection Value as <-. injection Mode as Ordinary.
          exists l,env. exact (conj (R Ordinary) Names').
        + exact (Given d p v At Value Mode). }
    assert (PlainBind : ordinary_codes code (S pos) slots = true ->
      W.plain (par_type formal) = true -> gives r ->
      checked (Text.declare kernel_names kernel_layout marks sc (par_type formal) (par_name formal)
        r env (fun ls => Text.bind_entry kernel_names kernel_layout marks sc code (S pos) ps rs ls k)) Q).
    { clear Codes. intros Codes Plain Given. rewrite Plain in Name.
      apply ordinary_parameter; [exact Plain|exact Given| |].
      * intros l Obj. apply bind_entry_scope; [discriminate 1|]. intros ls Link. apply Scoped. apply Link.
        apply linked_cons; [exact (parameters_linked _ _ Env)|].
        destruct l; first [exact I|contradiction].
      * intros l Bound. apply IH; [exact Tail|exact Codes|exact Rest| |exact Remaining|exact Scoped|].
        -- apply add_parameter; [exact Env|destruct l; first [exact I|contradiction]|].
           destruct l; try contradiction; cbn [local_right]; rewrite Name.
           ++ destruct Bound as (_ & b & _ & Free). exact Free.
           ++ exact (proj1 (proj2 Bound)).
        -- apply Continue; [destruct l; first [exact I|contradiction]|exact (fun _ => Bound)|].
           exact (install_plain _ _ _ _ _ Target Bound). }
    cbn [Text.bind_entry]. destruct slot as [|x tag|x].
    + cbn [ordinary_codes] in Codes. destruct (spanning marks code pos) eqn:No; [discriminate Codes|].
      exact (PlainBind Codes Form Arg).
    + destruct Arg as (p & -> & Handle). intros K ret Catch Next RestScope.
      pose proof (W.reference_entry _ _ _ _ _ _ Form p env) as Entry. unfold W.bind_at in Entry. rewrite Entry.
      apply protect_anchor. intro g.
      cbn [W.matches_parameter] in Form. apply andb_prop in Form as [Left _].
      apply andb_prop in Left as [Both Mark]. apply andb_prop in Both as [Eq Ref].
      apply String.eqb_eq in Eq. apply negb_true_iff in Mark. subst x.
      apply IH; [exact Tail|exact Codes|exact Rest| |exact Remaining|exact Scoped| |exact Catch|exact Next|exact RestScope].
      * apply add_parameter; [exact Env|exact I|].
        cbn [local_right]. rewrite Name,Mark. exact Handle.
      * apply Continue; [exact I|discriminate|]. apply installed_slot. intro Use. exact (Target Use Ref p eq_refl).
    + destruct Arg as [(p & -> & Handle)|(v & -> & Good)].
      2: { cbn [W.matches_parameter] in Form. apply andb_prop in Form as [Form _].
           apply andb_prop in Form as [_ Plain]. unfold Text.declare_handed.
           destruct (spanning marks code pos); exact (PlainBind Codes Plain Good). }
      intros K ret Catch Next RestScope.
      pose proof (W.span_entry _ _ _ _ _ Form p env) as Entry. unfold W.bind_at in Entry. rewrite Entry.
      apply (span_return z i a n p Handle); [exact Catch|].
      intros r (v & -> & Value & Plain).
      apply protect_ordinary; [exact Value|intros b (cl & j & h & -> & _); exact Plain|].
      intros b Right.
      cbn [W.matches_parameter] in Form. apply andb_prop in Form as [Left _].
      apply andb_prop in Left as [Both Mark]. apply andb_prop in Both as [Eq _].
      apply String.eqb_eq in Eq. subst x.
      apply IH; [exact Tail|exact Codes|exact Rest| |exact Remaining|exact Scoped| |now apply catch_automatic| |].
      * apply add_parameter; [exact Env|exact I|].
        cbn [local_right]. rewrite Name,Mark. exact Right.
      * apply Continue; [exact I|discriminate|]. apply installed_slot. exact (fun _ => Right).
      * intros u H. apply protect_leave. exact (Next u H).
      * intro u. exact (RestScope u).
Qed.

Lemma bind_selected : forall needs sc code slots ps args pos env (k : links -> L.prog rv) Q,
  W.formals sc code pos slots ps = true -> ordinary_codes code pos slots = true ->
  matching_names sc ps -> Forall2 matches_value slots args -> parameters sc env ->
  supplied_targets needs ps args ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, parameters sc ls -> binds_names (map par_name ps) env ls ->
    installed needs ps env ls -> checked (k ls) Q) ->
  checked (Text.bind_entry kernel_names kernel_layout marks sc code pos ps args env k) Q.
Proof.
  intros * Form Codes Names Pairs Env Targets Scope Body.
  apply (bind_actuals needs sc code slots ps args pos env k Q Form Codes Names (raw_prepared _ _ Pairs) Env Targets Scope).
  intros ls Ready Added Writes _. exact (Body ls Ready Added Writes).
Qed.

Lemma bind_planned : forall sc code slots ps args pos env (k : links -> L.prog rv) Q,
  W.formals sc code pos slots ps = true -> ordinary_codes code pos slots = true ->
  matching_names sc ps -> Forall2 matches_value slots args -> parameters sc env ->
  (forall ls, @linked stack_only unobserved ls -> regular (k ls)) ->
  (forall ls, parameters sc ls -> checked (k ls) Q) ->
  checked (Text.bind_entry kernel_names kernel_layout marks sc code pos ps args env k) Q.
Proof.
  intros * Form Codes Names Pairs Env Scope Body.
  apply (bind_selected (fun _ => false) sc code slots ps args pos env k Q);
    [exact Form|exact Codes|exact Names|exact Pairs|exact Env| |exact Scope|].
  - intros d p r _ _ Bad. discriminate.
  - intros ls Ready _ _. now apply Body.
Qed.
End Handles.

Section Calls.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance call_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).

(* Recursion uses a strictly shorter suffix. The source induction
   resumes only after evaluating the actuals, all conversions and all
   parameter bindings of the selected function. *)
Definition selected_body j needs (Q : rv -> Prop) :=
  forall m, m < n -> forall f stmt kind env,
    kernel_function j = Some f -> fn_class f = "" ->
    fn_body f = Some stmt -> kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true ->
    parameters z i a (scope_of f) env -> binds_names (map par_name (fn_params f)) [] env ->
    installed i a needs (fn_params f) [] env ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) Q.

Definition bound_selection j slots args needs (Q : rv -> Prop) :=
  forall m, m < n -> forall f stmt kind env,
    kernel_function j = Some f -> fn_class f = "" ->
    fn_body f = Some stmt -> kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true ->
    parameters z i a (scope_of f) env -> binds_names (map par_name (fn_params f)) [] env ->
    installed i a needs (fn_params f) [] env ->
    ordinary_bindings i a slots (fn_params f) args env ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) Q.

Lemma bound_call : forall needs Q j code slots args,
  W.plan j = Some (code,slots) -> List.length args = List.length slots ->
  Forall2 (prepared_value z i a) slots args ->
  (forall f, kernel_function j = Some f -> supplied_targets i a needs (fn_params f) args) ->
  (forall k K s G sigma,
    pending i a n G sigma (Running (Invoke (variant (mk_limit marks) j code) args k) K s) ->
    bound_selection j slots args needs Q) ->
  runs (Text.call (variant (mk_limit marks) j code) args) Q.
Proof.
  intros * Plan Len Values Targets Body K k Catch Next.
  destruct (W.entry_plan_kind _ _ _ Plan)
    as (f & Found & Class & Matched & stmt & kind & Source & Kind & Uses & Eq).
  intros s G sigma Try. specialize (Body k K s G sigma Try).
  enough (Safe : safe K (Invoke (variant (mk_limit marks) j code) args k)) by exact (Safe s G sigma Try).
  apply protect_call. intros m Less. rewrite NativeUnrCalls.same_entered, (Eq _ Len).
  apply (bind_actuals z i a m needs (scope_of f) code slots (fn_params f) args 0 [] _ Q);
    [exact Matched|exact (plan_codes _ _ _ Plan)|exact (formal_names _ _ Found)|exact Values|
     apply parameters_empty|exact (Targets _ Found)| | | | |].
  - intros ls Links. apply body_scope; [exact (@all_bodies stack_only unobserved j f stmt Found Source)|exact Links].
  - intros ls Env Bind Added Given.
    exact (Body m Less f stmt kind ls Found Class Source Kind Uses Env Bind Added Given).
  - apply catch_caller. exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch).
  - intros r Good. apply protect_return.
    exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less) (Next r Good)).
  - intro r. exact I.
Qed.

Lemma selected_call : forall needs Q j code slots args,
  W.plan j = Some (code,slots) -> List.length args = List.length slots ->
  Forall2 (matches_value z i a) slots args ->
  (forall f, kernel_function j = Some f -> supplied_targets i a needs (fn_params f) args) ->
  selected_body j needs Q ->
  runs (Text.call (variant (mk_limit marks) j code) args) Q.
Proof.
  intros * Plan Len Values Targets Body.
  apply (bound_call _ _ _ _ _ _ Plan Len (raw_prepared _ _ _ _ _ Values) Targets).
  intros k K s G sigma Try m Less f stmt kind ls Found Class Source Kind Uses Env Bind Added _.
  exact (Body m Less f stmt kind ls Found Class Source Kind Uses Env Bind Added).
Qed.

Lemma forget_target : forall sc env es slots (P : nat -> rv -> Prop) pos rs,
  Args.positions (W.delivered sc env es slots (fun d r => gives r /\ P d r)) pos rs ->
  Args.positions (W.delivered sc env es slots (fun _ => gives)) pos rs.
Proof.
  intros sc env es slots P pos rs. revert pos. induction rs as [|r rs IH]; intros pos All; [exact I|].
  destruct All as [(e & slot & At & Mode & Class & Value) Tail].
  split; [|exact (IH _ Tail)]. exists e,slot. refine (conj At (conj Mode (conj Class _))).
  destruct slot; [exact (proj1 Value)|exact Value|exact Value].
Qed.

(* Passing by value can replace an actual with a value, never with a
   different location. Slot two of validate_proposition is passed by
   reference at every client site. *)
Definition received_at j sc env es (P : nat -> rv -> Prop) slots d r :=
  (forall slot, nth_error slots d = Some slot -> prepared_value z i a slot r) /\
  (W.delivered sc env es slots (fun n v => gives v /\ P n v) d r \/
   ((j = 320%positive -> d <> 2) /\ exists v, r = RVal v)).

Lemma ready_value : forall t (code : option N) d r, gives r ->
  runs (Text.on_hand kernel_layout
    (match code with Some c => spanning marks c d | None => None end) (NativeCxxUnits.ByValue t) r)
    (fun q => exists v, q = RVal v /\ gives q).
Proof.
  intros t code d r Good.
  assert (Made : forall ty, runs (L.sequel (L.into kernel_layout ty r) (fun v => L.done (RVal v)))
     (fun q => exists v, q = RVal v /\ gives q)).
  { intros ty K k Catch Next. apply (into_result i a n ty r Good K _ Catch).
    intros v Allowed. exact (Next _ (ex_intro _ v (conj eq_refl Allowed))). }
  destruct t; try apply Made.
  cbn [Text.on_hand]. destruct (temporary_view r) eqn:Tmp.
  - destruct r as [v|p|p]; try discriminate Tmp. apply done_result. now exists v.
  - destruct code as [c|]; [|destruct r; apply Made].
    destruct (spanning marks c d) as [j|] eqn:Span; [|destruct r; apply Made].
    destruct r as [v|p|p]; [apply Made| |apply Made].
    destruct (spanning_found _ _ _ _ Span) as (mk & Mark & Role).
    intros K k Catch Next. apply protect_call. intros m Less.
    rewrite (entered_member _ _ _ Mark). unfold Text.member_program. rewrite Role.
    apply (into_result i a m RSpan (RLoc p) Good).
    + apply catch_caller. exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch).
    + intros v Allowed. apply protect_return.
      exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less)
        (Next _ (ex_intro _ v (conj eq_refl Allowed)))).
Qed.

Lemma prepare_slot : forall j sc env es (P : nat -> rv -> Prop) slots d slot o mode r,
  (exists code, W.plan j = Some (code,slots)) ->
  locals z i a sc env -> W.aligned (W.actual sc) slots es = true ->
  nth_error slots d = Some slot -> W.unit_matches j d slot o mode = true ->
  W.delivered sc env es slots (fun n v => gives v /\ P n v) d r ->
  runs (Text.on_hand kernel_layout o mode r) (received_at j sc env es P slots d).
Proof.
  intros * [code Plan] Env Aligned At Match Source.
  assert (Value : matches_value z i a slot r).
  { eapply slot_right; [exact Env|exact Aligned| |exact At].
    destruct Source as (e & use & E & U & Seen & R). exists e,use.
    refine (conj E (conj U (conj Seen _))). destruct use; [exact (proj1 R)|exact R|exact R]. }
  destruct mode as [|t].
  - apply done_result. split; [|now left].
    intros u Pos. rewrite At in Pos. injection Pos as <-. destruct slot; [exact Value|exact Value|now left].
  - destruct slot as [|x tag|x]; [|discriminate Match|].
    + destruct o; [discriminate Match|]. eapply widen_result; [exact (ready_value t None d r Value)|].
      intros w (v & -> & Good). split.
      * intros u Pos. rewrite At in Pos. injection Pos as <-. exact Good.
      * right. split; [|now exists v]. intros -> ->. discriminate Match.
    + destruct t; try discriminate Match. destruct o as [u|]; [|discriminate Match].
      change (Pos.eqb u 92 = true) in Match. apply Pos.eqb_eq in Match as ->.
      destruct Value as (p & -> & Held).
      eapply widen_result; [exact (span_return z i a n p Held)|].
      intros w (v & -> & Good & _). split.
      * intros u Pos. rewrite At in Pos. injection Pos as <-. right. now exists v.
      * right. split; [|now exists v]. intros -> ->.
        (* This position cannot be a span in the validator. *)
        injection Plan as <- <-. discriminate At.
Qed.

Theorem bound_expression : forall needs Q (P : nat -> rv -> Prop) sc env j es,
  locals z i a sc env -> W.expression sc (ECall (EFunction j) es) = true -> W.transfers sc j es = true ->
  (forall d e, nth_error es d = Some e -> W.expression sc e = true ->
     runs (evaluated sc env e) (fun r => gives r /\ P d r)) ->
  (forall f code slots d p r, kernel_function j = Some f -> W.plan j = Some (code,slots) ->
     nth_error (fn_params f) d = Some p ->
     W.delivered sc env es slots (fun d r => gives r /\ P d r) d r -> needs_target i a needs p r) ->
  (forall code slots args, W.plan j = Some (code,slots) -> List.length args = List.length slots ->
    Args.positions (received_at j sc env es P slots) 0 args ->
    forall k K s G sigma,
      pending i a n G sigma (Running (Invoke (variant (mk_limit marks) j code) args k) K s) ->
      bound_selection j slots args needs Q) ->
  runs (evaluated sc env (ECall (EFunction j) es)) Q.
Proof.
  intros * Locals Uses Transfers Child Targets Body K ret Catch Next.
  apply (W.numbered_call (safe K) (fun d r => gives r /\ P d r) sc env (protect_fault _ _ _ _ Control)
    j es ret (received_at j sc env es P) (proj1 Locals) Uses Transfers).
  - exact (protect_choose _ _ _ K).
  - exact (protect_arrange _ _ _ K).
  - intros pos e Source Checked k Ret. exact (Child _ _ Source Checked K k Catch Ret).
  - intros code slots d slot r Plan Aligned At Match Source h Finish.
    exact (prepare_slot _ _ _ _ _ _ _ _ _ _ _ (ex_intro _ code Plan) Locals Aligned At Match Source K h Catch Finish).
  - intros code slots rs Plan Len Args.
    refine (bound_call _ _ _ _ _ _ Plan Len _ _ (Body _ _ _ Plan Len Args) K ret Catch Next).
    + apply pair_by_position; [exact Len|]. intros d slot r At Arg.
      exact (proj1 (Args.at_position _ _ _ _ _ Args Arg) _ At).
    + intros f Found d p r At Arg.
      destruct (proj2 (Args.at_position _ _ _ _ _ Args Arg)) as [Value|(_ & v & ->)].
      * exact (Targets _ _ _ _ _ _ Found Plan At Value).
      * intros _ _ q Bad. discriminate.
Qed.

Theorem selected_expression : forall needs Q (P : nat -> rv -> Prop) sc env j es,
  locals z i a sc env -> W.expression sc (ECall (EFunction j) es) = true -> W.transfers sc j es = true ->
  (forall d e, nth_error es d = Some e -> W.expression sc e = true ->
     runs (evaluated sc env e) (fun r => gives r /\ P d r)) ->
  (forall f code slots d p r, kernel_function j = Some f -> W.plan j = Some (code,slots) ->
     nth_error (fn_params f) d = Some p ->
     W.delivered sc env es slots (fun d r => gives r /\ P d r) d r -> needs_target i a needs p r) ->
  selected_body j needs Q -> runs (evaluated sc env (ECall (EFunction j) es)) Q.
Proof.
  intros * Locals Uses Transfers Child Targets Body.
  apply (bound_expression _ _ _ _ _ _ _ Locals Uses Transfers Child Targets).
  intros code slots args Plan Len Actuals k K s G sigma Try.
  intros m Less f stmt kind ls Found Class Source Kind Check Env Bind Added _.
  exact (Body m Less f stmt kind ls Found Class Source Kind Check Env Bind Added).
Qed.

Definition body_ready j :=
  forall m, m < n -> forall f stmt kind env,
    kernel_function j = Some f -> fn_class f = "" ->
    fn_body f = Some stmt -> W.statement (scope_of f) stmt = true ->
    parameters z i a (scope_of f) env ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) gives.

Lemma transferred_call : forall j code slots args,
  W.plan j = Some (code,slots) -> List.length args = List.length slots ->
  Forall2 (matches_value z i a) slots args -> body_ready j ->
  runs (Text.call (variant (mk_limit marks) j code) args) gives.
Proof.
  intros * Plan Len Values Body.
  apply (selected_call (fun _ => false) gives _ _ _ _ Plan Len Values).
  - intros f F d p r At Arg Bad. discriminate.
  - intros m Less f stmt kind ls Found Class Source _ Uses Env _ _.
    exact (Body m Less f stmt kind ls Found Class Source Uses Env).
Qed.

Theorem transfer_expression : forall sc env j es, locals z i a sc env ->
  W.expression sc (ECall (EFunction j) es) = true -> W.transfers sc j es = true ->
  (forall e, In e es -> W.expression sc e = true -> runs (evaluated sc env e) gives) ->
  body_ready j -> runs (evaluated sc env (ECall (EFunction j) es)) gives.
Proof.
  intros * Locals Uses Transfers Child Body.
  apply (selected_expression (fun _ => false) gives (fun _ _ => True) _ _ _ _ Locals Uses Transfers).
  - intros d e At Check K ret Catch Next. apply (Child _ (nth_error_In _ _ At) Check K ret Catch).
    intros r Good. exact (Next r (conj Good I)).
  - intros f code slots d p r F Plan At Arg Bad. discriminate.
  - intros m Less f stmt kind ls Found Class Source _ Checked Env _ _.
    exact (Body m Less f stmt kind ls Found Class Source Checked Env).
Qed.

Theorem index_expression : forall sc env obj idx, locals z i a sc env ->
  W.direct sc obj = true -> runs (evaluated sc env idx) gives ->
  runs (evaluated sc env (EIndex obj idx)) gives.
Proof.
  intros * Locals Direct Index K ret Catch Next.
  destruct (W.direct_value _ env _ Direct) as [Bad|(x & p & -> & Bound & Class & Get)].
  - unfold evaluated in Bad |- *. cbn [Text.eval]. unfold L.sequel. rewrite Bad. apply protect_fault.
  - unfold evaluated in Get |- *. rewrite (Survey.index_text _ _ _ _ _ _ _ _ _ _ _ Class),Get.
    apply Index; [exact Catch|]. intros r Good.
    exact (direct_index z i a n p r (local_handle _ _ _ _ _ _ _ Locals Direct Bound)
      Good K ret Catch Next).
Qed.

Theorem method_expression : forall sc env obj m es, locals z i a sc env ->
  W.direct sc obj = true -> W.member_use m es = true -> m <> "push_back" ->
  (forall e, In e es -> runs (evaluated sc env e) gives) ->
  runs (evaluated sc env (ECall (EMember obj m) es)) gives.
Proof.
  intros * Locals Direct Use Plain ArgsOK K ret Catch Next.
  destruct (W.direct_value _ env _ Direct) as [Bad|(x & p & -> & Bound & Class & Get)].
  - unfold evaluated in Bad |- *. cbn [Text.eval]. unfold L.sequel. rewrite Bad. apply protect_fault.
  - unfold evaluated in Get |- *. rewrite (Survey.method_text _ _ _ _ _ _ _ _ _ _ _ _ Class),Get.
    unfold Survey.call_arguments. rewrite (W.stable_roles env es _ _ (W.member_kept _ _ env Use)).
    apply A.operands_result with (Q:=gives); [| |exact Catch|exact Next].
    + intros u InU. apply in_map_iff in InU as [e [<- Here]]. exact (ArgsOK _ Here).
    + intros rs Len All. rewrite length_map in Len.
      exact (direct_method z i a n p m es rs
        (local_handle _ _ _ _ _ _ _ Locals Direct Bound) Use Plain Len All).
Qed.
End Calls.
