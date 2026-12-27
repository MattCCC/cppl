(* Bind a locally constructed proposition at the actual validator entry.
   Installing the separate value parameter for depth leaves the goal's
   original generation visible to the first successful selector. *)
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
  NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstruction
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches NativeUnrBufferAccessGroups NativeUnrBufferAccessConstructionSites NativeUnrBufferAccessInduction
  NativeUnrBufferLexical NativeUnrBufferCountOrigin NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessPayloadSites
  NativeUnrBufferAccessPayloadBranch NativeUnrBufferAccessPayloadScope NativeUnrBufferAccessPayloadAssembly
  NativeUnrBufferAccessPayloadRows NativeUnrBufferAccessPayloadPush NativeUnrBufferAccessPayloadValidator
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection NativeUnrBufferAccessMarked NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessPayloadFresh NativeUnrBufferAccessPayloadObjects NativeUnrBufferAccessValidationTests NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferAccessFreshFlow.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints NativeUnrBufferSelector NativeUnrBufferAccessPayloadGuards NativeUnrBufferAccessTransfer.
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



Module Selection := NativeUnrBufferSelector.AtSelection.
Local Abbreviation result := Selection.source_kind.

Definition validator_names c l p m d : links :=
  [("depth", LObj (RInt (KU 32)) d); ("limits", LRef (RClass C_CoreLimits) m);
   ("proposition", LRef (RClass C_Proposition) p); ("locals", LRef (RVec (RClass C_Type)) l);
   ("context", LRef (RClass C_Context) c)].
Definition validated_in env := Text.body_in kernel_names kernel_global kernel_layout kernel_tables
  marks check_scope result (SBlock validation_text) env.
Definition validation_args c l p m k d := [RLoc c; RLoc l; RLoc p; RLoc m; RVal (VInt k d)].
Definition converted_depth d := VInt (KU 32) (convert (KU 32) d).

Definition validation_function := Eval vm_compute in
  match kernel_function 320 with Some f => f | None => Selection.under_tree end.
Lemma validation_found : kernel_function 320 = Some validation_function.
Proof. vm_compute. reflexivity. Qed.

Lemma validation_parameters : forall c l p m e,
  Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks
    0%N validation_function [c;l;p;m;e] =
    L.bind_reference kernel_layout (RClass C_Context) c (fun ctx =>
    Text.bind_present kernel_layout (RVec (RClass C_Type)) l (fun loc =>
    L.bind_reference kernel_layout (RClass C_Proposition) p (fun goal =>
    L.bind_reference kernel_layout (RClass C_CoreLimits) m (fun lim =>
    L.sequel (L.into kernel_layout (RInt (KU 32)) e) (fun v =>
    L.with_cell v (fun dep =>
      validated_in (validator_names ctx loc goal lim dep))))))).
Proof.
  intros. unfold Text.run_function, validated_in.
  generalize (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
  intros body. lazy -[L.bind_reference Text.bind_present L.into L.sequel L.with_cell kernel_layout]. reflexivity.
Qed.

Lemma validation_program : forall c l p m k d,
  enter 320 (validation_args c l p m k d) =
    L.bind_reference kernel_layout (RClass C_Context) (RLoc c) (fun ctx =>
    Text.bind_present kernel_layout (RVec (RClass C_Type)) (RLoc l) (fun loc =>
    L.bind_reference kernel_layout (RClass C_Proposition) (RLoc p) (fun goal =>
    L.bind_reference kernel_layout (RClass C_CoreLimits) (RLoc m) (fun lim =>
    L.with_cell (converted_depth d) (fun dep =>
      validated_in (validator_names ctx loc goal lim dep)))))) Return.
Proof.
  intros c l p m k d.
  rewrite NativeUnrCalls.same_entered.
  pose proof (NativeUnrRunWithin.entered_function 320 validation_function 0%N
    (validation_args c l p m k d) validation_found) as Loaded.
  cbn [NativeUnrMarks.variant] in Loaded. rewrite Loaded.
  unfold validation_args. rewrite validation_parameters. reflexivity.
Qed.

Lemma fresh_at_depth : forall i a path b M dep v,
  generated_at i a path b M -> lookup dep M = None ->
  generated_at i a path b (pushed_cell dep v M).
Proof.
  intros * [Write [fs [At Data]]] Absent. split; [exact Write|].
  exists fs. split; [|exact Data]. cbn [pushed_cell lookup].
  destruct (Nat.eqb_spec b dep) as [->|Other]; [congruence|exact At].
Qed.

Section Receive.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (kind_result i a result).
Local Abbreviation kept := (handle i z).
Local Abbreviation at_heap := (on_heap i a).

Lemma validator_roles : forall c l p m d, writes c -> writes m ->
  matches z path i a validation_names (validator_names c l p m d).
Proof.
  intros * C M. unfold validation_names, validator_names.
  apply matches_cons; [|intros g H; discriminate H].
  apply matches_cons; [|exists m; split; [exists (RClass C_CoreLimits); now right|exact M]].
  apply matches_cons; [|intros g H; discriminate H].
  apply matches_cons; [|intros g H; discriminate H].
  apply matches_cons; [apply matches_nil|].
  exists c. split; [exists (RClass C_Context); now right|exact C].
Qed.

Lemma validator_parameters : forall c l p m d,
  writes c -> kept l -> writes p -> writes m -> writes d ->
  parameters z i a check_scope (validator_names c l p m d).
Proof.
  intros * C L P M D. unfold validator_names.
  apply add_parameter; [|exact I|exact D].
  apply add_parameter; [|exact I|exact (writable_read i a _ M)].
  apply add_parameter; [|exact I|exact (writable_read i a _ P)].
  apply add_parameter; [|exact I|exact L].
  apply add_parameter; [apply parameters_empty|exact I|exact (writable_read i a _ C)].
Qed.

Lemma heap_anchor : forall n M K p k, at_heap n M K k ->
  at_heap n M K (Anchor p (fun _ => k)).
Proof.
  intros * Next. apply heap_step; [intros unused []|intros; exact I|].
  intros * Mem _ Step. cbn [perform] in Step.
  destruct (lookup _ _) as [c|]; [destruct (current p c)|];
    injection Step as _ <-; [exact (Next _ Mem)|apply no_stop|apply no_stop].
Qed.

Lemma heap_reference : forall n M K p c (k : place -> L.prog rv) ret, reads p ->
  at_heap n M K (k p ret) ->
  at_heap n M K (L.bind_reference kernel_layout (RClass c) (RLoc p) k ret).
Proof.
  intros * Right Next. eapply heap_peek; [exact Right|].
  intros v _. cbn [L.bind_reference L.sequel L.peek]. destruct (_ || _); [exact Next|apply heap_fault].
Qed.

Theorem receive_generated : forall n M K c l b m u d k,
  fresh_body z path i a n -> writes c -> kept l -> generated_at i a path b M -> writes m ->
  NativeUnrBufferDistance.catches i a n K ->
  (forall r, gives r -> protects i a n K (k r)) ->
  at_heap n M K (Invoke 320 (validation_args c l (at_cell b) m u d) k).
Proof.
  intros * Fresh C L Goal Lim Catch Next s Mem G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (r & E & pick & ev & y & Less & Step & Pending).
  injection Step as _ <-.
  enough (Safe : at_heap r M (Caller k::K) (enter 320 (validation_args c l (at_cell b) m u d)))
    by exact (Safe s Mem _ _ Pending).
  rewrite validation_program. apply heap_reference; [now apply writable_read|].
  cbv beta iota zeta delta [Text.bind_present NativeUnrLibrary.anchor NativeUnrLibrary.sequel].
  refine (heap_anchor r M (Caller k::K) l _ _). apply heap_reference; [exact (writable_read _ _ _ (proj1 Goal))|].
  apply heap_reference; [now apply writable_read|].
  apply heap_recorded; [apply O.every_leaf; [reflexivity|exact I]| |].
  - intros q (t & j & p & Bad & _). discriminate.
  - intros q Absent Write _.
    pose proof validation_found as Found.
    set (f := validation_function) in Found.
    destruct (validation_tree f Found) as [Body [Scope Roles]].
    pose proof (validation_result f Found) as Kind.
    pose proof (Fresh r Less f _ _ (validator_names c l (at_cell b) m (at_cell q))
      (pushed_cell q (converted_depth d) M) Found Body Kind (W.body_uses _ _ _ Found Body) (function_demands _ _ _ Found Body)) as Ok.
    rewrite Scope,Roles in Ok.
    unfold validated_in. cbn [L.with_cell].
    refine (Ok _ _ _ (Automatic q::Caller k::K) (fun v => Leave (Return v)) _ _ _).
    + exact (validator_parameters _ _ _ _ _ C L (proj1 Goal) Lim Write).
    + exact (validator_roles _ _ _ _ _ C Lim).
    + exists b,(RClass C_Proposition). split; [exact (fresh_at_depth _ _ _ _ _ _ _ Goal Absent)|reflexivity].
    + apply catch_automatic,catch_caller. exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch).
    + intros w Value. apply protect_leave, protect_return.
      exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less) (Next w Value)).
    + intros. exact I.
Qed.
End Receive.
