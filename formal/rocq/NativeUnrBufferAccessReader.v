(* Reader::accumulate uses its iterator only after ring_add. Preserve
   that field through the call before resuming the ordinary tail. *)
(* Preserve the distinguished buffer along source control flow.
   Each recursive invocation uses the shorter suffix of the same
   execution. Loop iterations may reuse arbitrarily many call frames. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches NativeUnrBufferAccessGroups NativeUnrBufferAccessConstructionSites NativeUnrBufferAccessInduction NativeUnrBufferAccessSum.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints NativeUnrBufferEmplace.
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


Module Em := NativeUnrBufferEmplace.
Section Key.
Variable moving : bool.
Local Abbreviation reader := (accumulate_id moving).
Local Abbreviation emplace_args := (Em.emplace_args moving).
Definition reader_start f := fn_names reader f.
Definition reader_end f :=
  ("combined",WritesHere)::("inserted",ReadsOnly)::("entry",ReadsOnly)::reader_start f.
Definition reader_rest tail := SSeq (Em.entry_binding moving) (sum_sequence tail).
Definition term_check f ns e :=
  forallb ordinary_term (expressions e) && examine (scope_of f) ns e &&
    W.expression (scope_of f) e.

(* The first two guards return early for a zero coefficient or a
   constant. Neither introduces names into the statement that follows. *)
Definition reader_checks f u v tail :=
  region_check f (reader_start f) u = true /\ region_check f (reader_start f) v = true /\
  extend_names (scope_of f) u (reader_start f) = reader_start f /\
  extend_names (scope_of f) v (reader_start f) = reader_start f /\
  has_authority (reader_start f) "into" = true /\
  forallb (term_check f (reader_start f)) emplace_args = true /\
  term_check f (reader_end f) sum_error = true /\
  region_check f (reader_end f) tail = true.
Definition reader_paths f :=
  match fn_body f with
  | Some (SBlock (SSeq u (SSeq v (SSeq _ (SSeq _ (SSeq _ (SSeq _ tail))))))) =>
      reader_checks f u v tail
  | _ => False end.

Lemma reader_code : forall f, kernel_function reader = Some f ->
  exists u v tail, fn_body f = Some (SBlock (SSeq u (SSeq v (reader_rest tail)))) /\
    reader_checks f u v tail.
Proof.
  intros f Found.
  assert (Check : match kernel_function reader with Some g => reader_paths g | None => False end).
  { unfold reader_paths, reader_checks, reader_end, reader_start.
    destruct moving; vm_compute; repeat split; reflexivity. }
  destruct (reader_sequence moving f Found) as (u & v & tail & Source).
  exists u,v,tail. split; [exact Source|].
  rewrite Found in Check. unfold reader_paths in Check. now rewrite Source in Check.
Qed.

Lemma reader_parts : forall f kind tail, source_region f kind (reader_rest tail) ->
  (forall e, In e emplace_args -> incl (expressions e) (function_expressions f)) /\
  incl (expressions sum_error) (function_expressions f) /\ source_region f kind tail.
Proof.
  intros * Region. destruct (region_sequence _ _ _ _ Region) as [[_ [_ [Args _]]] More].
  destruct (region_sequence _ _ _ _ More) as [_ After].
  destruct (region_sequence _ _ _ _ After) as [[_ [_ [Error _]]] Last].
  split.
  - intros e H t Here. apply Args. change (In t (expressions (Em.emplace_expr moving))).
    change (In t (Em.emplace_expr moving :: expressions Em.into_terms ++ listed emplace_args)).
    right. apply in_or_app. right.
    destruct H as [<-|[<-|[]]]; cbn [Em.emplace_args listed].
    + apply in_or_app. now left.
    + apply in_or_app. right. apply in_or_app. now left.
  - split; [|exact (proj2 (region_sequence _ _ _ _ Last))].
    intros e H. apply Error. cbn [stmt_expressions]. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. now left.
Qed.

Section Accumulate.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable f : func.
Local Abbreviation sc := (scope_of f).
Local Abbreviation ready := (scoped_names z path i a sc).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run := (evaluated sc).
Hypothesis Found : kernel_function reader = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.

Lemma reader_term : forall ns env e, ready ns env ->
  incl (expressions e) (function_expressions f) -> term_check f ns e = true ->
  delivers i a n (run env e) (permitted_result i a).
Proof.
  intros * Env Site Good. apply andb_prop in Good as [C Valid].
  apply andb_prop in C as [Named Walk].
  exact (expression_at z path i a reader f Found Linear NoMap n Calls ns env e Env
    (region_part f _ Site Named) Walk Valid).
Qed.

Lemma reader_names : forall env b d, ready (reader_start f) env ->
  write_place i a (at_cell d) ->
  let ctx := combined_name sc (Em.pair_names env b) d in
  locals z i a sc ctx -> ready (reader_end f) ctx.
Proof.
  intros env b d [_ [State Functions]] Write ctx Known.
  split; [exact Known|]. split.
  - unfold reader_end, ctx, combined_name, Em.pair_names. apply matches_cons.
    + apply matches_cons.
      * apply matches_cons; [exact State|intros; discriminate].
      * intros; discriminate.
    + exists (at_cell d). split; [eexists; left; reflexivity|exact Write].
  - unfold ctx, combined_name, Em.pair_names.
    do 3 (apply callbacks_cons; [|intros; discriminate]). exact Functions.
Qed.

Theorem reader_body : named_body z path i a n reader f.
Proof.
  intros s kind env Source Kind _ _ Named State.
  destruct (reader_code f Found) as (u & v & tail & Source' & U & V & EU & EV &
    Into & Args & Error & Last).
  rewrite Source in Source'. injection Source' as ->.
  pose proof (function_region reader f Found _ _ Source Kind) as Region.
  change (source_region f kind (SSeq u (SSeq v (reader_rest tail)))) in Region.
  destruct (region_sequence _ _ _ _ Region) as [First More].
  destruct (region_sequence _ _ _ _ More) as [Second Rest].
  destruct (reader_parts _ _ _ Rest) as [ArgSites [ErrorSite End]].
  pose proof (region_regular _ _ _ _ First U) as A.
  pose proof (region_regular _ _ _ _ Second V) as B.
  pose proof (region_regular _ _ _ _ End Last) as C.
  pose proof (statement_permissions z path i a reader f Found Linear NoMap) as Run.
  apply body_kind. cbn [Text.exec_stmt].
  eapply then_flow; [|apply done_scope|apply control_done; exact I].
  apply (Run u kind _ A n Calls _ env _ (entry_names z path i a reader f env Named State)).
  - intro ls. apply (region_scope reader f Found _ kind More). intros. apply done_scope.
  - rewrite EU. intros ls Locals. apply (Run v kind _ B n Calls _ ls _ Locals).
    + intro ls'. apply (region_scope reader f Found _ kind Rest). intros. apply done_scope.
    + rewrite EV. intros ls' Ready.
      destruct (assigned z path i a _ _ _ (proj1 (proj2 Ready)) Into) as (p & Bind & Write).
      eapply (reader_assignment moving); [exact Found|exact (compared_bodies z path i a n (proj1 Calls))|
        exact (proj1 Ready)|exact Bind|exact Write| |].
      * intros e Here. exact (reader_term _ _ e Ready (ArgSites e Here)
          (proj1 (forallb_forall _ _) Args e Here)).
      * intros b d _ Cell ctx Known. pose proof (reader_names ls' b d Ready Cell Known) as Exit.
        split; [exact (reader_term _ _ _ Exit ErrorSite Error)|].
        exact (nested_stmt z path i a f tail (Run tail) kind _ C n Calls None ctx Exit).
Qed.
End Accumulate.
End Key.
