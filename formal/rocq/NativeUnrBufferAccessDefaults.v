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
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessRoute
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit NativeUnrBufferAccessDispatch.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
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
Module D := NativeUnrBufferUpdateDeclaration.
#[local] Instance policy : reference_policy := SeparateMembers.

(* Default expressions run in the callee scope with empty local bindings.
   Only the actual unmarked entries need this syntactic check. *)
Definition safe_default p d :=
  match d with
  | None | Some (EList []) | Some (EInt _ _) => true
  | Some (EId x []) => String.eqb x "max_depth" && negb (is_reference (par_type p))
  | _ => false
  end.
Definition ready_row (jf : positive * func) :=
  let f := snd jf in
  at_heap_level f ||
    (W.aligned safe_default (fn_params f) (fn_defaults f) &&
      (Pos.eqb (fst jf) 320 || Pos.eqb (fst jf) 321 ||
        forallb (fun p => W.plain (par_type p)) (fn_params f))).
Lemma default_sites : forallb ready_row kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem ordinary_formals : forall j f, kernel_function j = Some f ->
  W.aligned safe_default (fn_params f) (fn_defaults f) = true /\
  (j <> 320%positive -> j <> 321%positive ->
    forallb (fun p => W.plain (par_type p)) (fn_params f) = true).
Proof.
  intros * Found. destruct (W.function_uses _ _ Found) as [Member _].
  pose proof (proj1 (forallb_forall _ _) default_sites _ Member) as Check.
  unfold ready_row in Check. cbn [fst snd] in Check. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  rewrite Client in Check. apply andb_prop in Check as [Defaults Types].
  split; [exact Defaults|]. intros X Y. apply Pos.eqb_neq in X, Y.
  now rewrite X, Y in Types.
Qed.

Lemma plain_code : forall sc env j es, forallb (W.expression sc) es = true ->
  Text.handed marks sc env j es = 0%N.
Proof.
  intros * Plain. unfold Text.handed.
  assert (Kept : forallb (W.expression sc)
    (filter (fun e => negb (Text.drops_self env e)) es) = true).
  { apply forallb_forall. intros e Here. apply filter_In in Here as [InE _].
    exact (proj1 (forallb_forall _ _) Plain _ InE). }
  generalize (spans_of marks j).
  revert Kept. generalize (filter (fun e => negb (Text.drops_self env e)) es).
  intros xs. induction xs as [|e xs IH]; intros Test [|b bs]; try reflexivity.
  apply andb_prop in Test as [Use Rest]. cbn [encode].
  rewrite (unmarked_object sc env e Use), (IH Rest bs), N.mul_0_r.
  destruct b; reflexivity.
Qed.

Lemma entry_zero : forall B sc ps rs pos, List.length ps = List.length rs ->
  @Text.bind_entry kernel_names kernel_layout marks B sc 0%N pos ps rs =
  @Text.bind_params kernel_names kernel_layout marks B sc ps rs.
Proof.
  intros B sc ps. induction ps as [|p ps IH]; intros [|r rs] pos Len;
    try discriminate; [reflexivity|].
  injection Len as Len. cbn [Text.bind_entry Text.bind_params].
  rewrite spanning_none, (IH rs (S pos) Len). reflexivity.
Qed.

Section Defaults.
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
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).
Local Abbreviation required := (supplied_parameter i a).

Lemma default_result : forall needs sc p e, safe_default p (Some e) = true ->
  runs (evaluated sc [] e) (required needs p).
Proof.
  intros * Def. destruct e; try discriminate Def.
  - unfold evaluated. cbn [Text.eval]. destruct (literal_value _ _) as [v|] eqn:Literal;
      [|apply fault_result].
    destruct (NativeKernelArithmeticReads.literal_integer _ _ _ Literal) as [k ->].
    apply done_result. split; [apply O.every_leaf; [reflexivity|exact I]|].
    intros _ _ q E. discriminate.
  - destruct l; [|discriminate]. apply andb_prop in Def as [Name Val].
    apply String.eqb_eq in Name. subst. apply negb_true_iff in Val.
    eapply widen_result.
    + apply identifier_result; [apply locals_empty|].
      destruct (W.named sc "max_depth") eqn:M; [|reflexivity].
      destruct (W.direct_name sc (EId "max_depth" []) M) as (x & E & _ & Names & _).
      injection E as <-. destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate.
    + intros r Ok. split; [exact Ok|]. intros _ Ref. congruence.
  - destruct l; [|discriminate]. unfold evaluated. cbn [Text.eval Text.argument_list].
    change (runs (L.done (RVal (VInit []))) (required needs p)).
    apply done_result. split; [apply initial_values; constructor|intros _ _ q E; discriminate].
Qed.

Theorem complete_permissions : forall B needs sc f args (k : list rv -> L.prog B) Q,
  W.aligned safe_default (fn_params f) (fn_defaults f) = true ->
  (forall d p r, nth_error (fn_params f) d = Some p -> nth_error args d = Some r ->
    required needs p r) ->
  (forall rs, Forall2 (required needs) (fn_params f) rs -> checked (k rs) Q) ->
  checked (Text.complete kernel_names kernel_global kernel_layout kernel_tables marks sc f args k) Q.
Proof.
  intros B needs sc f. unfold Text.complete. generalize (fn_params f).
  induction (fn_defaults f) as [|d ds IH]; intros [|p ps] [|r args] k Q Plan Arg Ret;
    try discriminate Plan.
  - apply Ret. constructor.
  - apply unbound_result, fault_result.
  - apply andb_prop in Plan as [D Rest]. destruct d as [e|]; [|apply unbound_result, fault_result].
    eapply open_bind; [exact (default_result needs sc p e D)|].
    intros v V. apply (IH ps [] (fun rs => k (v :: rs)) Q Rest).
    + intros [|j] q u _ Empty; discriminate.
    + intros rs Good. apply Ret. constructor; assumption.
  - apply andb_prop in Plan as [_ Rest]. destruct d;
      (apply (IH ps args (fun rs => k (r :: rs)) Q Rest);
        [intros j q u; apply (Arg (S j) q u)|
         intros rs Good; apply Ret; constructor; [apply (Arg 0); reflexivity|exact Good]]).
Qed.
End Defaults.
