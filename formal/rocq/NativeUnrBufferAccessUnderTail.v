(* Finish check_under from existential elimination through both guarded
   introductions, the ordinary branches and the final diagnostic. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeUnrTarget NativeUnrPlatforms NativeUnrBufferJoin NativeUnrBufferReview
  NativeUnrBufferEndpoint NativeUnrBufferDistance NativeUnrBufferAccessSyntax
  NativeUnrBufferAccessSubscript NativeUnrBufferAccessStatements
  NativeUnrBufferAccessValidation NativeUnrBufferAccessContinuation NativeUnrBufferAccessSelection
  NativeUnrBufferAccessIntroductions NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessUnderPrefix.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition under_tail := Eval vm_compute in Selection.pick_after 14 Selection.under_block.

Section Tail.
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

Local Ltac checked_introduction mode here :=
  eapply introduction_step;
  [exact Found|exact Linear|exact NoMap|exact Calls|
   unfold test_in_scope; rewrite here; vm_compute; reflexivity|];
  do 2 (eapply ordinary_prefix;
    [exact Found|exact Linear|exact NoMap|exact Calls|statement_check here|]);
  eapply guard_tail with (deep := mode);
  [exact Found|exact Linear|exact NoMap|exact Calls|exact here|test_check here|statement_check here].

Theorem under_tail_flow : finishes z path i a f n (ParameterName "proof") under_names under_tail.
Proof.
  destruct (under_tree_form f Found) as [_ [Here _]].
  unfold under_tail.
  eapply sequence_end; [exact Found|choose_node false Found Linear NoMap Calls Here|].
  - eapply sequence_end; [exact Found|test_validator Found Linear NoMap Calls Here|].
    close_region Found Linear NoMap Calls Here.
  - eapply sequence_end; [exact Found|checked_introduction false Here|].
    eapply sequence_end; [exact Found|checked_introduction true Here|].
    close_region Found Linear NoMap Calls Here.
Qed.
End Tail.
