(* Ordinary source entries. The execution chooses a shorter suffix at
   Invoke. Defaults, this and parameter lifetimes are all handled before
   resuming the body proof at that suffix. *)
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
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit NativeUnrBufferAccessDispatch
  NativeUnrBufferAccessDefaults.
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

Local Abbreviation body_run :=
  (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation entry :=
  (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation complete_run :=
  (Text.complete kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation bind_run := (Text.bind_entry kernel_names kernel_layout marks).

Section Entries.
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
Definition function_result f :=
  match declared_kind f with Some kind => kind_result i a kind | None => gives end.

Lemma result_of_call : forall j f es, kernel_function j = Some f ->
  returns (ECall (EFunction j) es) = function_result f /\
  forall obj b c, returns (ECall (EMethod obj b c j) es) = function_result f.
Proof.
  intros * Found. unfold function_result, declared_kind.
  destruct (kind_of _ _ _) as [kind|] eqn:Kind; [exact (call_kind _ _ _ _ _ _ Found Kind)|].
  unfold call_result. cbn [self_call materialized]. rewrite Found. unfold declared_kind. rewrite Kind. split; intros; reflexivity.
Qed.

Lemma shorter_entry : forall j f args Q, kernel_function j = Some f ->
  (forall m, m < n -> bound_result i a m (entry 0%N f args) Q) ->
  runs (Text.call j args) Q.
Proof.
  intros * Found Entry K k Catch Next. apply protect_call. intros m Less.
  pose proof (NativeUnrRunWithin.entered_function j f 0%N args Found) as Run.
  cbn [variant] in Run. rewrite NativeUnrCalls.same_entered, Run.
  apply (Entry m Less).
  - apply catch_caller. exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch).
  - intros r Good. apply protect_return.
    exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less) (Next r Good)).
  - intro. exact I.
Qed.

Lemma defaulted_at : forall f args (Q : rv -> Prop), fn_body f = None -> Forall gives args ->
  (forall v, results v -> Q (RVal v)) -> checked (entry 0%N f args) Q.
Proof.
  intros f args Q Empty Values Accept. unfold Text.run_function. rewrite Empty. apply noexcept_result.
  apply unbound_result. destruct (defaulted_constructor f); [|apply fault_result].
  destruct (parameter_types _ _) as [|[t mode] [|p ps]]; try apply fault_result.
  destruct args as [|r [|b rest]]; [destruct mode; apply fault_result| |].
  2: { destruct r, mode; apply fault_result. }
  pose proof (Forall_inv Values) as Good.
  destruct r, mode; (eapply bind_result; [apply obtain_result; first [exact Good|apply writable_read; exact Good]|
    intros w W; apply done_result; exact (Accept w W)]).
  destruct mode; apply fault_result.
Qed.

Lemma defaulted_result : forall f args, fn_body f = None -> Forall gives args ->
  checked (entry 0%N f args) gives.
Proof. intros. eapply defaulted_at; [eassumption|eassumption|intros v V; exact V]. Qed.

Lemma missing_body : forall j f args, kernel_function j = Some f ->
  fn_body f = None -> Forall gives args -> checked (entry 0%N f args) (function_result f).
Proof.
  intros * Found Empty Values. unfold function_result, declared_kind.
  destruct (kind_of _ _ _) as [kind|] eqn:Kind; [|exact (defaulted_result _ _ Empty Values)].
  unfold kind_result. destruct (owner_kind kind) eqn:Owner.
  2: { eapply defaulted_at; [exact Empty|exact Values|]. intros v V. destruct (term_value kind); exact V. }
  rewrite (absent_owner_body _ _ _ _ _ Found Kind Owner Empty).
  apply noexcept_result, unbound_result, fault_result.
Qed.

Definition run_plain f kind s env args :=
  complete_run (scope_of f) f args (fun rs =>
    bind_run (scope_of f) 0%N 0 (fn_params f) rs env (body_run (scope_of f) kind s)).

Lemma plain_scope : forall j f kind s env args, kernel_function j = Some f ->
  fn_body f = Some s -> regular (run_plain f kind s env args).
Proof.
  intros * Found Source. pose proof (@pieces_from_body stack_only unobserved j f Found ltac:(discriminate 1)
    (fun s => @all_bodies stack_only unobserved j f s Found)) as Pieces.
  unfold pieces in Pieces. rewrite Source in Pieces. destruct Pieces as [Defaults [Block _]].
  apply complete_scope; [exact Defaults|]. intro. apply bind_entry_scope; [discriminate 1|].
  intros ls _. apply body_scope; [exact Block|apply ordinary_links].
Qed.

Definition requested needs f args :=
  forall d p r, nth_error (fn_params f) d = Some p -> nth_error args d = Some r ->
    required needs p r.

Definition body_at needs f env :=
  forall s kind ls, fn_body f = Some s -> declared_kind f = Some kind ->
    W.statement (scope_of f) s = true -> named (scope_of f) ls ->
    installed i a needs (fn_params f) env ls -> binds_names (map par_name (fn_params f)) env ls ->
    checked (body_run (scope_of f) kind s ls) (kind_result i a kind).

Theorem plain_parameters : forall j f kind s env args needs, kernel_function j = Some f ->
  j <> 320%positive -> j <> 321%positive -> fn_body f = Some s -> declared_kind f = Some kind ->
  named (scope_of f) env -> requested needs f args -> body_at needs f env ->
  checked (run_plain f kind s env args) (kind_result i a kind).
Proof.
  intros * Found X Y Source Kind Env Args Body.
  destruct (ordinary_formals _ _ Found) as [Defaults Plain].
  unfold run_plain. eapply complete_permissions; [exact Defaults|exact Args|].
  intros rs Values. rewrite entry_zero by exact (NativeCxxCallPoints.pairs_length _ _ _ _ _ Values).
  eapply parameter_result; [exact Values|exact (Plain X Y)|exact (formal_names _ _ Found)|exact Env| |].
  - intros ls Links. apply body_scope; [exact (@all_bodies stack_only unobserved j f s Found Source)|exact Links].
  - intros ls. apply Body; [exact Source|exact Kind|exact (W.body_uses _ _ _ Found Source)].
Qed.

Definition no_receiver f := String.eqb (fn_class f) "" || fn_static f.

Lemma free_binding : forall f args, no_receiver f = true ->
  (fn_body f = None -> checked (entry 0%N f args) (function_result f)) ->
  (forall s kind, fn_body f = Some s -> declared_kind f = Some kind ->
    checked (run_plain f kind s [] args) (kind_result i a kind)) ->
  checked (entry 0%N f args) (function_result f).
Proof.
  intros * Free Empty Body.
  destruct (fn_body f) as [s|] eqn:Source; [|exact (Empty eq_refl)].
  unfold Text.run_function, function_result, declared_kind. rewrite Source.
  destruct (kind_of _ _ _) as [kind|] eqn:Kind; [|apply unbound_result, fault_result].
  apply noexcept_result. unfold no_receiver in Free. rewrite Free.
  exact (Body s kind eq_refl Kind).
Qed.

Theorem free_entry : forall j f args needs, kernel_function j = Some f ->
  j <> 320%positive -> j <> 321%positive -> no_receiver f = true ->
  Forall gives args -> requested needs f args -> body_at needs f [] ->
  checked (entry 0%N f args) (function_result f).
Proof.
  intros * Found X Y Free Values Args Body.
  apply free_binding; [exact Free|intro E; exact (missing_body _ _ _ Found E Values)|].
  intros s kind Source Kind.
  exact (plain_parameters _ _ _ _ _ _ _ Found X Y Source Kind (parameters_empty _ _ _ _) Args Body).
Qed.

Lemma borrowed_parameters : forall sc p, reads p -> named sc (receiver_env p).
Proof.
  intros * Right. apply add_parameter; [apply parameters_empty|exact I|].
  cbn [local_right]. destruct (W.named sc "this") eqn:M; [|exact Right].
  destruct (W.direct_name sc (EId "this" []) M) as (x & Eq & _ & Names & _).
  injection Eq as <-. destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate.
Qed.

Theorem receiver_entry : forall j f obj args needs own, kernel_function j = Some f ->
  j <> 320%positive -> j <> 321%positive -> no_receiver f = false -> initializing f = false ->
  gives obj -> (own = true -> mutable obj) -> Forall gives args -> requested needs f args ->
  (forall p, reads p -> (own = true -> writes p) -> body_at needs f (receiver_env p)) ->
  checked (entry 0%N f (obj :: args)) (function_result f).
Proof.
  intros * Found X Y Member Plain Object Right Values Args Body.
  destruct (fn_body f) as [s|] eqn:Source.
  2: { apply (missing_body _ _ _ Found Source). now constructor. }
  unfold Text.run_function, function_result, declared_kind. rewrite Source.
  destruct (kind_of _ _ _) as [kind|] eqn:Kind; [|apply unbound_result, fault_result].
  apply noexcept_result. unfold no_receiver in Member. unfold initializing in Plain.
  rewrite Member, Plain.
  assert (Go : forall p, reads p -> (own = true -> writes p) ->
    checked (run_plain f kind s (receiver_env p) args) (kind_result i a kind)).
  { intros p R T. exact (plain_parameters _ _ _ _ _ _ _ Found X Y Source Kind
      (borrowed_parameters _ _ R) Args (Body p R T)). }
  destruct obj as [v|q|q]; cbn [L.located].
  - apply ordinary_cell; [exact Object| |].
    + intro p. exact (plain_scope _ _ kind s (receiver_env p) args Found Source).
    + intros b W. apply Go; [now apply writable_read|intros; exact W].
  - apply Go; [exact Object|intro T; exact (Right T q eq_refl)].
  - apply Go; [now apply writable_read|intros; exact Object].
Qed.
End Entries.
