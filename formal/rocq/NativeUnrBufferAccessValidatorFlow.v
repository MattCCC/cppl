(* Validate both binders and every recursive proposition call on the captured body. *)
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
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange NativeUnrBufferAccessScopes NativeUnrBufferAccessEvaluation NativeUnrBufferAccessComparisons NativeUnrBufferAccessDeclarations NativeUnrBufferAccessCollect NativeUnrBufferAccessRegions NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessSections NativeUnrBufferAccessStatements NativeUnrBufferAccessLoops NativeUnrBufferAccessBranches NativeUnrBufferAccessGroups NativeUnrBufferAccessConstructionSites NativeUnrBufferAccessInduction
  NativeUnrBufferLexical NativeUnrBufferCountOrigin NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessPayloadSites
  NativeUnrBufferAccessPayloadBranch NativeUnrBufferAccessPayloadScope NativeUnrBufferAccessPayloadAssembly
  NativeUnrBufferAccessPayloadRows NativeUnrBufferAccessPayloadPush NativeUnrBufferAccessPayloadValidator
  NativeUnrBufferAccessPayloadValidatorSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection NativeUnrBufferAccessMarked.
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



(* Reduce only the source checks for the current substatement. In particular
   never unfold the machine, the nested invocations or the execution trace. *)
Ltac statement_check scope_eq :=
  unfold region_check, local_text; rewrite scope_eq; vm_compute; reflexivity.
Ltac call_check scope_eq :=
  unfold valid_call; rewrite scope_eq; vm_compute; reflexivity.
Ltac test_check scope_eq :=
  unfold test_at; rewrite scope_eq; vm_compute; reflexivity.

Ltac close_region found linear no_map calls scope_eq :=
  eapply completed_region;
  [exact found|exact linear|exact no_map|exact calls|statement_check scope_eq].
Ltac skip_region found linear no_map calls scope_eq :=
  eapply ordinary_step;
  [exact found|exact linear|exact no_map|exact calls|reflexivity|statement_check scope_eq].
Ltac validate_local found linear no_map calls scope_eq :=
  eapply validation_declaration;
  [exact found|exact linear|exact no_map|exact calls|discriminate|call_check scope_eq|reflexivity].
Ltac test_validator found linear no_map calls scope_eq :=
  eapply tested_step;
  [exact found|exact linear|exact no_map|exact calls|
   validate_local found linear no_map calls scope_eq|test_check scope_eq|
   close_region found linear no_map calls scope_eq|close_region found linear no_map calls scope_eq].
Ltac choose_node gmode found linear no_map calls scope_eq :=
  eapply selected_step with (goal:=gmode);
  [exact scope_eq|reflexivity|reflexivity|vm_compute; reflexivity|reflexivity|
   apply finish_flowing; apply nested_block|close_region found linear no_map calls scope_eq].
Ltac checked_push gmode linear scope_eq :=
  eapply push_step with (goal:=gmode);
  [exact linear|exact scope_eq|reflexivity|
   rewrite pushed_terms; repeat first [left; reflexivity | right]].

(* Both quantified forms push their binder before validation. Both sides
   of a binary proposition run with the same input projection. *)
Definition validation_text := Eval vm_compute in
  match kernel_function 320 with
  | Some f => match fn_body f with Some (SBlock s) => s | _ => SSkip end
  | _ => SSkip end.
Definition validation_names := Eval vm_compute in
  match kernel_function 320 with Some f => fn_names 320 f | _ => [] end.

Lemma validation_tree : forall f, kernel_function 320 = Some f ->
  fn_body f = Some (SBlock validation_text) /\ scope_of f = check_scope /\
  fn_names 320 f = validation_names.
Proof.
  assert (Text : match kernel_function 320 with Some f =>
    fn_body f = Some (SBlock validation_text) /\ scope_of f = check_scope /\
    fn_names 320 f = validation_names | None => False end).
  { vm_compute. repeat split; reflexivity. }
  intros f Found. now rewrite Found in Text.
Qed.

Section Validator.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable f : func.
Hypothesis Found : kernel_function 320 = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.

Lemma validation_flow : finishes z path i a f n ValidatorRoot validation_names validation_text.
Proof.
  destruct (validation_tree f Found) as [_ [Here _]].
  unfold validation_text.
  eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
  eapply sequence_end; [exact Found|choose_node true Found Linear NoMap Calls Here|].
  - eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
    eapply sequence_end; [exact Found|checked_push true Linear Here|].
    eapply sequence_end; [exact Found|validate_local Found Linear NoMap Calls Here|].
    close_region Found Linear NoMap Calls Here.
  - do 3 (eapply sequence_end; [exact Found|choose_node true Found Linear NoMap Calls Here;
        eapply sequence_end; [exact Found|test_validator Found Linear NoMap Calls Here|];
        eapply validation_end; [exact Found|exact Linear|exact NoMap|exact Calls|call_check Here|reflexivity]|]).
    eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
    eapply sequence_end; [exact Found|choose_node true Found Linear NoMap Calls Here|].
    + eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
      eapply sequence_end; [exact Found|checked_push true Linear Here|].
      eapply sequence_end; [exact Found|validate_local Found Linear NoMap Calls Here|].
      close_region Found Linear NoMap Calls Here.
    + close_region Found Linear NoMap Calls Here.
Qed.

Theorem validate_body : invoked_body z path i a n 320 f.
Proof.
  intros s kind env Source Kind _ _ Named State [_ Goal].
  destruct (validation_tree f Found) as [Text [Here Names]].
  rewrite Text in Source. injection Source as <-.
  pose proof (entry_names z path i a 320 f env Named State) as Env.
  rewrite Names in Env. apply body_kind. cbn [Text.exec_stmt].
  eapply then_flow; [|apply done_scope|apply control_done; exact I].
  exact (validation_flow kind (function_region 320 f Found _ _ Text Kind) None env Env (Goal eq_refl)).
Qed.
End Validator.
