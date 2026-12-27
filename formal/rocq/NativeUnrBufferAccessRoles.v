(* Interpret the static demand in the actual links. Lookup is by the
   innermost binder. In particular a declaration cannot obtain rights
   from a shadowed name in an outer block. *)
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
  NativeUnrBufferAccessDefaults NativeUnrBufferAccessEntry NativeUnrBufferAccessFieldCalls
  NativeUnrBufferAccessApplications NativeUnrBufferAccessTest NativeUnrBufferAccessSyntax NativeUnrBufferAccessTargets
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda.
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

Module Trace := NativeUnrBufferOperandOrigin.

Section Bindings.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Local Abbreviation writes := (write_place i a).
Local Abbreviation known := (locals z i a).
Local Abbreviation writable := (writable_name i a).

Definition allocated env x :=
  exists b, binding_at env x (at_cell b) /\ writes (at_cell b) /\ self_birth z path b.
Definition fulfills env x role :=
  match role with
  | None => assoc x env = None
  | Some ReadsOnly => forall g, assoc x env = Some (LFun g) -> x = "self"
  | Some WritesHere => writable env x
  | Some OwnCell => allocated env x
  | Some FunctionName => True
  end.
Definition matches (ns : names_at) env := forall x, fulfills env x (assoc x ns).

Lemma matches_nil : matches [] [].
Proof. intro x. reflexivity. Qed.

Lemma agrees_at : forall env ls x role, assoc x env = assoc x ls ->
  fulfills env x role -> fulfills ls x role.
Proof.
  intros * Eq. unfold fulfills, allocated, writable_name, binding_at.
  now rewrite Eq.
Qed.

Lemma matches_cons : forall ns env x l mode, matches ns env ->
  fulfills ((x,l)::env) x (Some mode) -> matches ((x,mode)::ns) ((x,l)::env).
Proof.
  intros * Old Head y. cbn [assoc]. destruct (String.eqb_spec y x) as [->|Other].
  - exact Head.
  - eapply agrees_at; [|exact (Old y)]. cbn [assoc]. now apply String.eqb_neq in Other; rewrite Other.
Qed.

Lemma assigned : forall ns env x, matches ns env -> has_authority ns x = true -> writable env x.
Proof.
  intros * State. specialize (State x). unfold has_authority.
  destruct (assoc x ns) as [[]|]; try discriminate.
  - exact (fun _ => State).
  - destruct State as (b & At & Right & _). intro. exists (at_cell b). now split.
Qed.
Lemma known_owner : forall ns env x, matches ns env -> self_name ns x = true -> allocated env x.
Proof.
  intros * State. specialize (State x). unfold self_name.
  destruct (assoc x ns) as [[]|]; try discriminate. exact (fun _ => State).
Qed.
Lemma named_reference : forall env x u p, writable env x ->
  assoc x env = Some (LRef u p) -> writes p.
Proof.
  intros * (q & [t [Obj|Ref]] & Place) At; [congruence|].
  rewrite At in Ref. injection Ref as _ <-. exact Place.
Qed.

Lemma this_write : forall ns env, matches ns env -> has_authority ns "this" = true ->
  forall p, Text.this_place env = Some p -> writes p.
Proof.
  intros * Match Use p. unfold Text.this_place.
  destruct (assoc "this" env) as [[|t q| | |]|] eqn:Bound; try discriminate.
  intro Eq. injection Eq as <-. exact (named_reference _ _ _ _ (assigned _ _ _ Match Use) Bound).
Qed.

Lemma reference_use : forall ns env sc x, matches ns env -> name_ok ns x = true ->
  needs_reference i a sc env x.
Proof.
  intros * Match Use. unfold name_ok in Use.
  destruct (assoc x ns) as [role|] eqn:At.
  - destruct (assigned _ _ _ Match Use) as (p & Bind & Write).
    split; [intros u q; now apply (named_reference _ _ _ _ (ex_intro _ p (conj Bind Write)))|].
    destruct Bind as [u [Eq|Eq]]; intros Empty; congruence.
  - pose proof (Match x) as Unbound. rewrite At in Unbound. change (assoc x env = None) in Unbound.
    split; [intros u p Eq; congruence|intros _ _; exact (this_write _ _ Match Use)].
Qed.

Lemma actual_retained : forall ns env e, matches ns env -> no_drop ns e = true ->
  Text.drops_self env e = false.
Proof.
  intros * State. destruct e; try reflexivity.
  cbn [no_drop Text.drops_self]. intro Allowed. apply andb_prop in Allowed as [Other Use].
  apply negb_true_iff, String.eqb_neq in Other.
  specialize (State s). destruct (assoc s ns) as [[]|]; try discriminate Use.
  - destruct (assoc s env) as [[| |g| |]|] eqn:At; try reflexivity.
    exact (False_rect _ (Other (State g At))).
  - destruct State as (p & [t [E|E]] & _); now rewrite E.
  - destruct State as (b & [t [E|E]] & _); now rewrite E.
  - change (assoc s env = None) in State. now rewrite State.
Qed.

Lemma actuals_retained : forall ns env es, matches ns env -> forallb (no_drop ns) es = true ->
  call_arguments env es = es.
Proof.
  intros ns env es State. unfold call_arguments. induction es as [|e es IH]; [reflexivity|].
  cbn [filter forallb]. intro All. apply andb_prop in All as [Head Tail].
  rewrite (actual_retained _ _ _ State Head), (IH Tail). reflexivity.
Qed.

Lemma shared_rights : forall ns env, matches ns env ->
  has_authority ns "context" && has_authority ns "limits" = true ->
  preserved_names i a env.
Proof.
  intros * State Both x Use. apply andb_prop in Both as [C L].
  destruct (shared_choice _ Use) as [->| ->]; eapply assigned; eassumption.
Qed.

(* Lookup through a whole list of declarations preserves the outer
   value exactly at names that the declarations did not bind. *)
Lemma untouched : forall xs env ls x, binds_names xs env ls ->
  ~ In x xs -> assoc x ls = assoc x env.
Proof.
  intros * Bind. induction Bind as [env|y ys env l ls Head Rest IH]; intro Away.
  - reflexivity.
  - rewrite IH by (intro H; apply Away; now right). cbn [assoc].
    destruct (String.eqb_spec x y) as [->|Other]; [exfalso; apply Away; now left|reflexivity].
Qed.

Definition argument_roles j f ps ns :=
  rev (map (fun p => (par_name p,role_at j f p)) ps) ++ ns.
Lemma argument_lookup : forall j f ps ns x,
  (exists p, In p ps /\ par_name p = x /\
    assoc x (argument_roles j f ps ns) = Some (role_at j f p)) \/
  (~ In x (map par_name ps) /\ assoc x (argument_roles j f ps ns) = assoc x ns).
Proof.
  intros j f ps. unfold argument_roles.
  induction ps as [|p ps IH]; intros ns x; [right; split; [intros []|reflexivity]|].
  cbn [rev map]. rewrite <- app_assoc.
  destruct (IH ((par_name p,role_at j f p)::ns) x) as [(v & InV & Name & Eq)|[Away Eq]].
  - left. exists v. exact (conj (or_intror InV) (conj Name Eq)).
  - cbn [assoc] in Eq. destruct (String.eqb_spec x (par_name p)) as [->|Other].
    + left. exists p. exact (conj (or_introl eq_refl) (conj eq_refl Eq)).
    + right. split; [intros [H|H]; [congruence|contradiction]|exact Eq].
Qed.

Definition owned_formals j f ls :=
  forall p, In p (fn_params f) -> role_at j f p = OwnCell -> allocated ls (par_name p).

Theorem argument_environment : forall j f ns env ls,
  matches ns env -> parameters z i a (scope_of f) ls ->
  binds_names (map par_name (fn_params f)) env ls ->
  installed i a (write_param j f) (fn_params f) env ls ->
  owned_formals j f ls -> matches (argument_roles j f (fn_params f) ns) ls.
Proof.
  intros * Outer [_ Only] Bind Installed Owned x.
  destruct (argument_lookup j f (fn_params f) ns x) as [(p & Here & <- & At)|[Away At]]; rewrite At.
  - destruct (role_at j f p) eqn:Mode.
    + intros g Eq. contradiction (Only _ _ Eq).
    + apply Installed.
      * unfold role_at in Mode. destruct (_ && _); [discriminate|].
        destruct (write_param _ _ _) eqn:Need; [reflexivity|discriminate].
      * left. now apply in_map.
    + exact (Owned p Here Mode).
    + exact I.
  - eapply agrees_at; [symmetry; exact (untouched _ _ _ _ Bind Away)|apply Outer].
Qed.

Lemma no_vector_formal : forall j f ls, j <> 305%positive -> j <> 313%positive ->
  j <> 367%positive -> owned_formals j f ls.
Proof.
  intros * A B C p _ Mode. unfold role_at in Mode.
  apply Pos.eqb_neq in A,B,C. cbn [existsb] in Mode. rewrite A,B,C in Mode.
  cbn [orb andb] in Mode. destruct (write_param _ _ _); discriminate.
Qed.

Lemma receiver_binding : forall j p, (changes_self j = true -> writes p) ->
  matches [("this", if changes_self j then WritesHere else ReadsOnly)] (receiver_env p).
Proof.
  intros j p Right. apply matches_cons; [apply matches_nil|].
  destruct (changes_self j).
  - exists p. split; [eexists; right; reflexivity|exact (Right eq_refl)].
  - intros g Bad. discriminate.
Qed.

Lemma lambda_parameters : forall ns env xs ls, matches ns env ->
  binds_names xs env ls -> matches (add_names xs ns) ls.
Proof.
  intros * Outer Bind. revert ns Outer.
  induction Bind as [env|x xs env l ls Obj Bind IH]; intros ns Outer; [exact Outer|].
  unfold add_names. cbn [map rev]. rewrite <- app_assoc. apply IH.
  apply matches_cons; [exact Outer|]. intros g Eq. cbn [assoc] in Eq.
  rewrite String.eqb_refl in Eq. injection Eq as E. subst l. contradiction.
Qed.

Lemma recursive_environment : forall ns env sc kind ps s,
  matches ns env -> matches (("self", ReadsOnly)::ns) (lambda_env true sc kind ps s env).
Proof.
  intros * Env. apply matches_cons; [exact Env|]. intros g Eq. reflexivity.
Qed.

Lemma planned_environment : forall j f ls code slots, W.plan j = Some (code,slots) ->
  fn_class f = "" -> parameters z i a (scope_of f) ls ->
  binds_names (map par_name (fn_params f)) [] ls ->
  preserved_names i a ls -> matches (fn_names j f) ls.
Proof.
  intros * Plan Free Env Bind Shared.
  rewrite (ordinary_roles j f) by (intro Eq; subst j; discriminate Plan).
  unfold no_receiver. rewrite Free.
  apply (argument_environment j f [] [] ls matches_nil Env Bind).
  - intros x Need _. apply Shared. unfold write_param in Need. rewrite Plan in Need.
    change (String.eqb x "context" || (String.eqb x "limits" || false) = true) in Need.
    now rewrite orb_false_r in Need.
  - apply no_vector_formal; intro Eq; subst j; discriminate Plan.
Qed.
End Bindings.
