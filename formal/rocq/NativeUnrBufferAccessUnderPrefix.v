(* Carry the proof parameter to the first transport, including the
   conditional motive and each fact of the arithmetic certificate. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeUnrTarget NativeUnrPlatforms NativeUnrBufferJoin NativeUnrBufferReview
  NativeUnrBufferEndpoint NativeUnrBufferDistance NativeUnrBufferAccessSyntax
  NativeUnrBufferAccessSubscript NativeUnrBufferAccessStatements
  NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection
  NativeUnrBufferAccessMarked NativeUnrBufferAccessValidatorFlow.
From CppL Require NativeUnrBufferSelector NativeUnrBufferOperandOrigin.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Module Selection := NativeUnrBufferSelector.AtSelection.
Module Trace := NativeUnrBufferOperandOrigin.

Definition under_names := Eval vm_compute in fn_names 321 Selection.under_tree.
Definition after_prefix := Eval vm_compute in Selection.pick_after 10 Selection.under_block.

Lemma under_tree_form : forall f, kernel_function 321 = Some f ->
  fn_body f = Some (SBlock Selection.under_block) /\ scope_of f = check_scope /\
  fn_names 321 f = under_names.
Proof.
  assert (Text : kernel_function 321 = Some Selection.under_tree) by (vm_compute; reflexivity).
  intros f Found. rewrite Found in Text. injection Text as ->. repeat split; reflexivity.
Qed.

Local Ltac keep_input found linear no_map calls scope_eq :=
  eapply input_local;
  [exact found|exact linear|exact no_map|exact calls|discriminate|reflexivity|reflexivity|
   statement_check scope_eq].

Section Prefix.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a : nat.
Variable f : func.
Hypothesis Found : kernel_function 321 = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis NoMap : ~ prior_row_map z i a.
Variable n : nat.
Hypothesis Calls : nested_calls z path i a n.

Theorem under_prefix :
  finishes z path i a f n (ParameterName "proof") under_names after_prefix ->
  finishes z path i a f n (ParameterName "proof") under_names Selection.under_block.
Proof.
  intro More. destruct (under_tree_form f Found) as [_ [Here _]].
  unfold Selection.under_block.
  do 3 (eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|]).
  eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here|].
  - eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
    do 2 (eapply sequence_end; [exact Found|keep_input Found Linear NoMap Calls Here|]).
    eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
    eapply sequence_end; [exact Found|checked_push false Linear Here|].
    eapply sequence_end; [exact Found|validate_local Found Linear NoMap Calls Here|].
    close_region Found Linear NoMap Calls Here.
  - eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here|].
    + do 2 (eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|]).
      eapply sequence_end; [exact Found|keep_input Found Linear NoMap Calls Here|].
      eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|].
      eapply sequence_end; [exact Found| |close_region Found Linear NoMap Calls Here].
      eapply arithmetic_rows; [exact Found|exact Linear|exact Here|].
      apply finish_flowing, nested_block.
      eapply sequence_end; [exact Found|test_validator Found Linear NoMap Calls Here|].
      do 2 (eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|]).
      apply finish_flowing. eapply push_fact. exact Here.
    + do 4 (eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here;
        eapply sequence_end; [exact Found|test_validator Found Linear NoMap Calls Here|];
        close_region Found Linear NoMap Calls Here|]).
      eapply sequence_end; [exact Found|skip_region Found Linear NoMap Calls Here|exact More].
Qed.
End Prefix.
