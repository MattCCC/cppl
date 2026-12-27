(* Indexing and library member calls can be read-only or mutating. The
   marked and ordinary alternatives follow the same source evaluation,
   with map comparison and assignment authority supplied at their sites. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstruction
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints.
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

Section Projections.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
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
Local Abbreviation target := (method_object i a true).
Local Abbreviation state_ok := (matches z path i a).
Local Abbreviation comparative := (comparisons i a n).

Local Abbreviation actual := (observed z path i a n).
Local Abbreviation no_map := (~ prior_row_map z i a).

Lemma plain_not_direct : forall sc obj, W.expression sc obj = true -> W.direct sc obj = false.
Proof.
  intros sc obj Plain. destruct (W.direct sc obj) eqn:Test; [|reflexivity].
  destruct (W.direct_name _ _ Test) as (x & -> & _).
  apply negb_true_iff in Plain. change (W.named sc x = true) in Test. congruence.
Qed.

Lemma receives_object : forall ns sc env obj change, actual ns sc env obj ->
  (change = true -> direct_target ns obj = true) ->
  runs (evaluated sc env obj) (receiver i a change).
Proof.
  intros * Get Want. destruct change.
  - eapply widen_result; [exact (proj2 Get (Want eq_refl))|].
    intros r [Good Right]. exact (receiver_right _ _ _ _ Good Right).
  - eapply widen_result; [exact (observed_result z path i a n _ _ _ _ Get)|].
    intros r Good. apply receiver_right; [exact Good|discriminate].
Qed.

Lemma member_dispatch : forall ns j f sc env obj x es,
  kernel_function j = Some f -> In (ECall (EMember obj x) es) (function_expressions f) ->
  comparative -> known sc env -> W.expression sc (ECall (EMember obj x) es) = true ->
  site_use sc ns (ECall (EMember obj x) es) = true ->
  (W.expression sc obj = true -> actual ns sc env obj) ->
  (forall e, In e es -> W.expression sc e = true -> actual ns sc env e) ->
  runs (evaluated sc env (ECall (EMember obj x) es)) gives.
Proof.
  intros * Found Here Calls Env Check Use Get Each.
  apply andb_prop in Check as [Receiver Plain].
  assert (ArgsOK : forall e, In e es -> runs (evaluated sc env e) gives).
  { intros e H. exact (observed_result z path i a n _ _ _ _
      (Each e H (proj1 (forallb_forall _ _) Plain _ H))). }
  apply andb_prop in Use as [Separate Use].
  apply orb_true_iff in Receiver as [Ordinary|Direct].
  - eapply unmarked_method; [exact Found|exact Here|exact Ordinary|exact Calls| |exact ArgsOK].
    eapply receives_object; [exact (Get Ordinary)|]. intro Change.
    now rewrite Change,(plain_not_direct _ _ Ordinary) in Use.
  - apply andb_prop in Direct as [Mark Invoke].
    eapply method_expression; [exact Env|exact Mark|exact Invoke| |exact ArgsOK].
    apply negb_true_iff in Separate. rewrite Mark in Separate.
    exact (proj1 (String.eqb_neq _ _) Separate).
Qed.

Lemma subscript_dispatch : forall ns sc env obj key, comparative -> no_map -> known sc env ->
  W.expression sc (EIndex obj key) = true ->
  (W.expression sc obj = true -> actual ns sc env obj) ->
  (W.expression sc key = true -> actual ns sc env key) ->
  runs (evaluated sc env (EIndex obj key)) gives.
Proof.
  intros * Calls No Env Check Base Key. apply andb_prop in Check as [Receiver Test].
  pose proof (observed_result z path i a n _ _ _ _ (Key Test)) as Arg.
  apply orb_true_iff in Receiver as [Plain|Mark].
  - eapply published_index; [exact Plain|exact Calls|exact No| |exact Arg].
    exact (observed_result z path i a n _ _ _ _ (Base Plain)).
  - eapply index_expression; eassumption.
Qed.

Lemma star_dispatch_at : forall j f sc env obj,
  kernel_function j = Some f -> In (EUn UDeref obj) (function_expressions f) ->
  comparative -> no_map -> known sc env -> W.expression sc obj = true ->
  runs (evaluated sc env (EUn UDeref obj)) gives.
Proof.
  intros * Found Here Calls No Env Plain.
  apply dereference_expression. eapply star_operand; [exact Found|exact Here|exact Env|exact Plain|].
  intros _ p Read. eapply published_receiver; [exact Calls|exact No|exact Read].
Qed.

Lemma update_position : forall ns sc env e, actual ns sc env e -> direct_target ns e = true ->
  runs (evaluated sc env e) mutable.
Proof.
  intros * Get Need. eapply widen_result; [exact (proj2 Get Need)|].
  intros r [_ Right]. exact (Right eq_refl).
Qed.

(* Position is the index after drops_self. In particular a visitor
   passed as a recursive self argument cannot shift a write to an
   unrelated position. *)
Theorem builtin_dispatch : forall ns j f sc env x ts es,
  kernel_function j = Some f -> In (ECall (EId x ts) es) (function_expressions f) ->
  state_ok ns env -> known sc env -> forallb (W.expression sc) es = true ->
  assoc x env = None -> String.eqb x "std::visit" = false ->
  String.eqb x "std::ranges::merge" = false -> site_use sc ns (ECall (EId x ts) es) = true ->
  (forall e, In e es -> actual ns sc env e) ->
  runs (evaluated sc env (ECall (EId x ts) es)) gives.
Proof.
  intros * Found Here State Env Plain Global Other Merge Use Each.
  destruct (is_library x && negb (String.eqb x "std::string")) eqn:Kind.
  2: { apply constructor_call; [exact Global|exact Other|exact Merge|exact Kind|].
       intros e H. exact (observed_result z path i a n _ _ _ _ (Each e H)). }
  apply builtin_call; [exact Global|exact Other|exact Merge|exact Kind| |].
  - intros name p At. exact (proj2 Env _ _ At).
  - intros d e At. pose proof (proj1 (proj1 (filter_In _ _ _) (nth_error_In _ _ At))) as InE.
    pose proof (Each _ InE) as Get. cbn [site_use] in Use.
    eapply builtin_argument; [exact Found|exact Here|exact At|
      exact (observed_result z path i a n _ _ _ _ Get)| |].
    + intros Writes. assert (Need : moves x || String.eqb x "std::swap" = true).
      { now rewrite orb_true_iff, String.eqb_eq. }
      rewrite Need in Use. eapply widen_result;
        [exact (proj2 Get (proj1 (forallb_forall _ _) Use e InE))|].
      intros r [Good Write]. exact (conj Good (Write eq_refl)).
    + intros name Over Pos Eq. subst e.
      destruct (captured_output _ _ _ _ _ Found Here Over) as (a1 & a2 & name' & Eq).
      subst es d. unfold call_arguments in At. cbn [filter] in At.
      destruct (Text.drops_self env a1), (Text.drops_self env a2); try discriminate At.
      injection At as ->. rewrite Over in Use.
      destruct (moves x || String.eqb x "std::swap") eqn:Swap.
      * apply andb_prop in Use as [_ Tail]. apply andb_prop in Tail as [_ Last].
        apply andb_prop in Last as [Impossible _]. discriminate Impossible.
      * (* The address operand is evaluated, not a dereference of an arbitrary pointer. *)
        assert (Checked : W.expression sc (EId name []) = true).
        { apply andb_prop in Plain as [_ Tail]. apply andb_prop in Tail as [_ Last].
          exact (proj1 (andb_prop _ _ Last)). }
        eapply widen_result; [exact (NativeUnrBufferAccessNamed.identifier_result z path i a n
          ns sc env name State Env Checked Use)|].
        intros r [_ Write]. exact (Write eq_refl).
Qed.
End Projections.
