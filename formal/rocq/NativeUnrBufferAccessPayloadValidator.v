(* validate_proposition binds its third actual by reference. Preserve
   that argument and the two shared writable names together through
   the chosen evaluation order and the actual parameter installation. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessPrograms NativeUnrBufferBindings NativeUnrBufferAccessBinding
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessPlans NativeUnrBufferAccessContext
  NativeUnrBufferAccessRoles NativeUnrBufferAccessSyntax NativeUnrBufferAccessSelfReturn
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin
  NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessPayloadSites NativeUnrBufferAccessPayloadParent
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
#[local] Instance policy : reference_policy := SeparateMembers.

Section Validation.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation input := (borrowed (validation_location i a path)).

Definition validation_operand sc env e :=
  shared_actual e = false /\ runs (evaluated sc env e) input.

Lemma public_operand : forall env, input_reference i env "proposition" ->
  locals z i a check_scope env ->
  validation_operand check_scope env (EId "proposition" []).
Proof.
  intros * (p & t & Part & At) [_ Names]. split; [reflexivity|].
  unfold evaluated. cbn [Text.eval]. unfold Text.variable_named. rewrite At.
  apply done_result. exact (conj (Names _ _ At) (or_introl Part)).
Qed.

Lemma recursive_operand : forall env p x f g, linear i z path -> locals z i a check_scope env ->
  validation_pointer i a path p env x ->
  W.named check_scope x = false -> arrow_site x f g ->
  validation_operand check_scope env (EUn UDeref (EArrow (EId x []) f)).
Proof.
  intros * Whole Known Pointer Ordinary Field. split; [reflexivity|].
  change (runs (L.sequel (evaluated check_scope env (EArrow (EId x []) f))
    (Text.dereference (stars kernel_tables))) input).
  eapply bind_result; [exact (validation_arrow z path i a n env p x f g Whole Known Pointer Ordinary Field)|].
  intros [v|q|q] Good; try contradiction. exact (validation_star z path i a n Whole q Good).
Qed.

Definition validator_at es d r := at_shared i a es d r /\ (d = 2 -> validation_passed i a path r).

Lemma validating_operand : forall sc env es d e, preserved_names i a env ->
  nth_error es d = Some e -> runs (evaluated sc env e) gives ->
  (d = 2 -> validation_operand sc env e) ->
  runs (evaluated sc env e) (fun r => gives r /\ validator_at es d r).
Proof.
  intros * Shared At Child Target. destruct (Nat.eq_dec d 2) as [->|Other].
  - destruct (Target eq_refl) as [Plain Slot]. eapply widen_result; [exact Slot|].
    intros [v|q|q] Value; try contradiction. split; [exact (proj1 Value)|]. split.
    + intros u Found. rewrite At in Found. injection Found as <-. rewrite Plain. discriminate.
    + intros _. exists q. exact (conj eq_refl (proj2 Value)).
  - eapply widen_result; [exact (actual_preserved (track:=Via path) z i a n _ _ _ _ _ Shared At Child)|].
    intros r [Good Bind]. exact (conj Good (conj Bind (fun Eq => False_rect _ (Other Eq)))).
Qed.

Lemma preserved_operand : forall sc env es slots d r,
  W.delivered sc env es slots (fun d r => gives r /\ validator_at es d r) d r ->
  W.delivered sc env es slots (fun d r => gives r /\ at_shared i a es d r) d r.
Proof.
  intros * (e & use & At & Mode & Class & Good). exists e,use.
  refine (conj At (conj Mode (conj Class _))). destruct use; try exact Good.
  exact (conj (proj1 Good) (proj1 (proj2 Good))).
Qed.

Lemma validator_argument : forall sc env es code slots args,
  W.plan 320 = Some (code,slots) -> List.length args = List.length slots ->
  (forall r, nth_error args 2 = Some r ->
    W.delivered sc env es slots (fun d u => gives u /\ validator_at es d u) 2 r) ->
  exists r, nth_error args 2 = Some r /\ validation_passed i a path r.
Proof.
  intros * Plan Len Supply. injection Plan as <- <-.
  destruct (nth_error args 2) as [r|] eqn:At.
  - exists r. split; [reflexivity|].
    destruct (Supply r eq_refl) as (e & use & _ & Mode & _ & Value).
    injection Mode as <-. exact (proj2 (proj2 Value) eq_refl).
  - apply nth_error_None in At. rewrite Len in At. cbn [List.length] in At. lia.
Qed.

Definition validation_body :=
  forall m, m < n -> forall f stmt kind env,
    kernel_function 320 = Some f -> fn_body f = Some stmt ->
    kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true -> walk (scope_of f) (fn_names 320 f) stmt = true ->
    parameters z i a (scope_of f) env -> matches z path i a (fn_names 320 f) env ->
    validation_reference i a path env "proposition" ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) (kind_result i a kind).

Theorem transfer_validator : forall j f env es, kernel_function j = Some f ->
  In (ECall (EFunction 320) es) (function_expressions f) ->
  locals z i a (scope_of f) env -> preserved_names i a env ->
  W.expression (scope_of f) (ECall (EFunction 320) es) = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true ->
    runs (evaluated (scope_of f) env e) gives) ->
  (forall e, nth_error es 2 = Some e -> validation_operand (scope_of f) env e) ->
  validation_body ->
  runs (evaluated (scope_of f) env (ECall (EFunction 320) es))
    (call_result i a (ECall (EFunction 320) es)).
Proof.
  intros * Found Here Known Names Check Child Goal Body.
  assert (Transfer : W.transfers (scope_of f) 320 es = true) by reflexivity.
  pose proof (shared_arguments _ _ _ _ Found Here Transfer) as Sites.
  apply (bound_expression (track:=Via path) z i a n shared_name _ (validator_at es) _ _ _ _
    Known Check Transfer).
  - intros d e At Use. apply (validating_operand _ _ _ _ _ Names At).
    + exact (Child _ (nth_error_In _ _ At) Use).
    + intros ->. exact (Goal _ At).
  - intros g code slots d p r G Plan At Arg.
    destruct (Sites _ _ _ G Plan) as [Slots [Actual _]].
    exact (target_from_position i a (scope_of f) env es slots (fn_params g) d p r
      Slots Actual At (preserved_operand _ _ _ _ _ _ Arg)).
  - intros code slots args Plan Len Supply k K s G sigma Try.
    intros m Less g stmt kind ls Called Free Source Kind Uses Params Bind Installed Actual.
    rewrite (proj1 (call_kind _ _ _ _ _ es Called Kind)).
    apply (Body m Less g stmt kind ls Called Source Kind Uses (function_demands _ _ _ Called Source) Params).
    + apply (planned_environment z path i a 320 g ls code slots Plan Free Params Bind).
      destruct (Sites _ _ _ Called Plan) as [_ [_ Present]].
      intros x Need. apply Installed; [exact Need|left; now apply Present].
    + apply (validation_parent i a path code slots args g ls Plan Called Actual).
      apply (validator_argument (scope_of f) env es code slots args Plan Len).
      intros r At. destruct (proj2 (Args.at_position _ _ _ _ _ Supply At))
        as [Value|(Different & _)].
      * exact Value.
      * exact (False_rect _ (Different eq_refl eq_refl)).
Qed.
End Validation.
