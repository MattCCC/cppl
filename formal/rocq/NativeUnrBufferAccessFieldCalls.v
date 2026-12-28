(* Resolve actual argument positions before considering operand order.
   A stored reference comes from a constructor call whose operands are
   plain names. In particular fuel_ is an implicit field of the builder. *)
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
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferAccessNames NativeUnrBufferAccessOperands
  NativeUnrBufferControl NativeUnrBufferAccessFlow NativeUnrBufferAccessCleanup
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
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
#[local] Instance policy : reference_policy := SeparateMembers.

Definition source_name (x : string) :=
  member_of x ["fuel_";"type";"limits";"steps";"system";"context";"locals"].
Definition actual_name e :=
  match e with EId x [] => source_name x && negb (String.eqb x "std::is_same_v") | _ => false end.
Definition reference_call e :=
  match e with
  | ECall (EFunction j) es =>
    if stores_references j then
      match kernel_function j with
      | Some f => Nat.eqb (List.length es) (List.length (fn_params f)) && forallb actual_name es
      | None => false end
    else true
  | ECall (EMethod _ _ _ j) _ => negb (stores_references j)
  | _ => true end.
Lemma reference_sites : forallb (fun jf => at_heap_level (snd jf) ||
  forallb reference_call (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem stored_site : forall j f e, kernel_function j = Some f ->
  In e (function_expressions f) -> reference_call e = true.
Proof.
  intros * Found Here. pose proof (proj1 (W.function_uses _ _ Found)) as InF.
  pose proof (proj1 (forallb_forall _ _) reference_sites _ InF) as All. cbn [snd] in All.
  unfold kernel_function in Found. destruct (table_lookup _ _) as [h|]; [|discriminate].
  destruct (at_heap_level h) eqn:No; [discriminate|]. injection Found as ->.
  rewrite No in All. exact (proj1 (forallb_forall _ _) All _ Here).
Qed.

Section Calls.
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
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).

Lemma positioned_units : forall sc env es code modes (P out : nat -> rv -> Prop) (k : list rv -> L.prog rv) Q,
  (forall pos e, nth_error (call_arguments env es) pos = Some e ->
    runs (evaluated sc env e) (P pos)) ->
  (forall d e r, nth_error (call_arguments env es) d = Some e -> P d r ->
    runs (fun h => Args.passing kernel_layout marks code modes d r h) (out d)) ->
  (forall rs, List.length rs = List.length (call_arguments env es) -> Args.positions out 0 rs ->
    runs (k rs) Q) ->
  runs (Text.parameter_units kernel_layout marks code modes (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) k) Q.
Proof.
  intros * Each Give Enter K ret Catch Next. apply (Args.unit_positions out (safe K)).
  - apply protect_fault.
  - apply protect_choose.
  - apply protect_arrange.
  - intros pos u At. rewrite filtered_roles, nth_error_map in At. fold (call_arguments env es) in At.
    destruct (nth_error (call_arguments env es) pos) as [e|] eqn:E; [|discriminate].
    injection At as <-. intros h Pass. apply (Each pos e E K _ Catch).
    intros r Good. exact (Give pos e r E Good K h Catch Pass).
  - intros rs Len All. rewrite filtered_roles,length_map in Len.
    exact (Enter rs Len All K ret Catch Next).
Qed.

Lemma positioned_actuals : forall sc env es (P : nat -> rv -> Prop) (k : list rv -> L.prog rv) Q,
  (forall pos e, nth_error (call_arguments env es) pos = Some e ->
    runs (evaluated sc env e) (P pos)) ->
  (forall rs, List.length rs = List.length (call_arguments env es) -> Args.positions P 0 rs ->
    runs (k rs) Q) ->
  runs (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) k) Q.
Proof.
  intros * Each Enter. apply (positioned_units sc env es None None P P k Q Each); [|exact Enter].
  intros d e r At Good. now apply done_result.
Qed.

Lemma permitted_units : forall sc env es code modes (P : nat -> rv -> Prop)
    (k : list rv -> L.prog rv) Q,
  (forall d e, nth_error (call_arguments env es) d = Some e ->
    runs (evaluated sc env e) (P d)) ->
  (forall d r, P d r -> gives r) ->
  (forall d v, results v -> P d (RVal v)) ->
  (forall rs, List.length rs = List.length (call_arguments env es) -> Args.positions P 0 rs ->
    runs (k rs) Q) ->
  runs (Text.parameter_units kernel_layout marks code modes (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) k) Q.
Proof.
  intros * Each Permit Fresh Enter.
  apply (positioned_units _ _ _ _ _ P P _ _ Each); [|exact Enter].
  intros d e r At Good. unfold Args.passing.
  destruct modes as [ms|]; [|now apply done_result].
  destruct (nth_error ms d) as [[|t]|]; [now apply done_result| |now apply done_result].
  eapply widen_result; [exact (ready_value z i a n t code d r (Permit _ _ Good))|].
  intros v (w & -> & Safe). now apply Fresh.
Qed.

Lemma positioned_call : forall sc env j es (P : nat -> rv -> Prop),
  (forall pos e, nth_error (call_arguments env es) pos = Some e ->
    runs (evaluated sc env e) (P pos)) ->
  (forall d r, P d r -> gives r) ->
  (forall d v, results v -> P d (RVal v)) ->
  (forall rs, List.length rs = List.length (call_arguments env es) -> Args.positions P 0 rs ->
    runs (Text.call (variant (mk_limit marks) j (Text.handed marks sc env j es)) rs) gives) ->
  runs (evaluated sc env (ECall (EFunction j) es)) gives.
Proof.
  intros * Each Permit Fresh Enter. unfold evaluated. cbn [Text.eval].
  exact (permitted_units _ _ _ _ _ _ _ _ Each Permit Fresh Enter).
Qed.

Definition interior sc env x :=
  assoc x env = None /\
  existsb (fun fld => String.eqb (fld_name fld) x)
    (fields_of_class kernel_names (sc_class sc)) = true /\
  forall p, Text.this_place env = Some p -> writes p.
Definition from_name sc env e :=
  match e with EId x [] => writable_name i a env x \/ interior sc env x | _ => False end.

Lemma name_delivery : forall sc env e, actual_name e = true -> from_name sc env e ->
  Text.drops_self env e = false /\ runs (evaluated sc env e) (fun r => gives r /\ mutable r).
Proof.
  intros sc env e Name Source. destruct e; try discriminate Name.
  match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
  cbn [actual_name] in Name. apply andb_prop in Name as [_ Plain]. apply negb_true_iff in Plain.
  destruct Source as [(p & Bind & Right)|(Empty & Field & This)].
  - split.
    + destruct Bind as [t [Bound|Bound]]; cbn [Text.drops_self]; now rewrite Bound.
    + eapply named_write; [|exact Bind|exact Right]. cbn [named_slot]. now rewrite Plain.
  - split; [cbn [Text.drops_self]; now rewrite Empty|].
    unfold evaluated. cbn [Text.eval]. rewrite Plain. unfold Text.variable_named.
    rewrite Empty,Field. destruct (Text.this_place env) as [p|] eqn:At; [|apply fault_result].
    destruct (intern _ _); [|apply fault_result].
    eapply widen_result; [apply located_field; apply This; reflexivity|].
    intros r (q & -> & Right). split; [now apply writable_read|].
    intros t Eq. injection Eq as <-. exact Right.
Qed.

Lemma supplied_from_names : forall ps rs, List.length rs = List.length ps ->
  Args.positions (fun _ r => gives r /\ mutable r) 0 rs ->
  Forall2 (supplied_parameter i a referenced_name) ps rs.
Proof.
  intros ps rs Len Values. revert Values ps Len. generalize 0.
  induction rs as [|r rs IH]; intros pos Values [|p ps] Len; try discriminate; [constructor|].
  destruct Values as [[Value Write] Tail]. constructor.
  - exact (conj Value (fun _ _ => Write)).
  - exact (IH _ Tail _ (Nat.succ_inj _ _ Len)).
Qed.

Theorem stored_expression : forall j f sc env target es,
  kernel_function j = Some f -> In (ECall (EFunction target) es) (function_expressions f) ->
  stores_references target = true ->
  (forall e, In e es -> actual_name e = true -> from_name sc env e) ->
  runs (evaluated sc env (ECall (EFunction target) es)) gives.
Proof.
  intros * Found Here Store Names.
  pose proof (stored_site _ _ _ Found Here) as Check. cbn [reference_call] in Check.
  rewrite Store in Check. destruct (kernel_function target) as [callee|] eqn:F; [|discriminate].
  apply andb_prop in Check as [Count Inputs]. apply Nat.eqb_eq in Count.
  assert (Get : forall e, In e es -> Text.drops_self env e = false /\
    runs (evaluated sc env e) (fun r => gives r /\ mutable r)).
  { intros * H. pose proof (proj1 (forallb_forall _ _) Inputs _ H) as Test.
    exact (name_delivery _ _ _ Test (Names _ H Test)). }
  assert (Kept : call_arguments env es = es).
  { clear - Get. unfold call_arguments. induction es as [|e es IH]; [reflexivity|].
    cbn [filter]. rewrite (proj1 (Get e (or_introl eq_refl))).
    cbn [negb]. f_equal. apply IH. intros. apply Get. now right. }
  apply positioned_call with (P:=fun _ r => gives r /\ mutable r).
  - intros pos e At. rewrite Kept in At. exact (proj2 (Get _ (nth_error_In _ _ At))).
  - intros d r Value. exact (proj1 Value).
  - intros d v Value. split; [exact Value|intros p Bad; discriminate].
  - intros rs Len All. rewrite Kept, Count in Len.
    exact (stored_constructor z i a n target callee _ rs Store F (supplied_from_names _ _ Len All)).
Qed.
End Calls.
