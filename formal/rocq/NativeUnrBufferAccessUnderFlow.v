(* Combine the site proofs over the captured check_under body. Only
   two branches introduce an independently manufactured proposition. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeKernelProgram NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferEndpoint NativeUnrBufferDistance
  NativeUnrBufferPermissions NativeUnrBufferPrograms NativeUnrBufferAccessSyntax
  NativeUnrBufferAccessSubscript NativeUnrBufferAccessStatements NativeUnrBufferAccessInduction
  NativeUnrBufferAccessRegions NativeUnrBufferAccessFlow NativeUnrBufferAccessSelfReturn
  NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection
  NativeUnrBufferAccessGoalLocal.
From CppL Require NativeUnrSource NativeUnrBufferOperandOrigin.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Module Trace := NativeUnrBufferOperandOrigin.
Module Text := NativeUnrSource.
#[local] Instance policy : reference_policy := SeparateMembers.
From CppL Require Import NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessUnderPrefix
  NativeUnrBufferAccessUnderTail NativeUnrBufferAccessInvocations NativeUnrBufferAccessMarked.
From CppL Require NativeUnrBufferSelector.

Module Selection := NativeUnrBufferSelector.AtSelection.
Local Ltac check_local mode found linear no_map calls here :=
  eapply generated_prefix with (deep := mode);
  [exact found|exact linear|exact no_map|exact calls|exact here|reflexivity|reflexivity|
   test_check here|close_region found linear no_map calls here|
   close_region found linear no_map calls here|].

Section Under.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance under_focus : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable f : func.
Hypothesis Found : kernel_function 321 = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.

Lemma under_flow : finishes z path i a f n (ParameterName "proof") under_names Selection.under_block.
Proof.
  destruct (under_tree_form f Found) as [_ [Here _]].
  apply (under_prefix z path i a f Found Linear NoMap n Calls).
  unfold after_prefix.
  eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here|].
  - check_local false Found Linear NoMap Calls Here.
    eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
    eapply sequence_end; [exact Found|checked_push false Linear Here|].
    eapply sequence_end; [exact Found|validate_local Found Linear NoMap Calls Here|].
    close_region Found Linear NoMap Calls Here.
  - do 2 (eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|]).
    eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here|].
    + check_local true Found Linear NoMap Calls Here. close_region Found Linear NoMap Calls Here.
    + exact (under_tail_flow z path i a f Found Linear NoMap n Calls).
Qed.

Theorem under_body : invoked_body z path i a n 321 f.
Proof.
  intros s kind env Source Kind _ _ Named State [Parent _].
  destruct (under_tree_form f Found) as [Text [Here Names]].
  rewrite Text in Source. injection Source as <-.
  pose proof (entry_names z path i a 321 f env Named State) as Env.
  rewrite Names in Env. apply body_kind. cbn [Text.exec_stmt].
  eapply then_flow; [|apply done_scope|apply control_done; exact I].
  exact (under_flow kind (function_region 321 f Found _ _ Text Kind) None env Env (Parent eq_refl)).
Qed.
End Under.
