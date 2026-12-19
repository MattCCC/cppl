(* Route every validation in the nine evidence branches that call it.
   The tag selects only the argument order. It never replaces a guard,
   predicts the outcome or supplies a bound on a child proposition. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelChecker NativeKernelEvidence NativeKernelUnder
  NativeCxxOperandSelection NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveReflexivity NativeKernelRecursiveGeneralization NativeKernelRecursiveUniversal
  NativeKernelRecursiveHypothesis NativeKernelRecursiveDischarge NativeKernelRecursiveImplication
  NativeKernelRecursiveTransport NativeKernelRecursiveCond NativeKernelRecursiveLin
  NativeKernelRecursiveIntroductions NativeKernelRecursiveEliminations NativeKernelRecursiveDisjunction
  NativeKernelRecursiveOrE NativeKernelRecursiveFalsity NativeKernelRecursiveInduction
  NativeKernelRecursiveWitness NativeKernelRecursiveExistential
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelNestedResults NativeKernelNestedFrame
  NativeKernelBranchOrder NativeKernelRoutedEvidence NativeKernelBranchEvidence
  NativeKernelEvidenceQueries NativeKernelQueryFrame.
Import ListNotations.
Local Open Scope nat_scope.


Definition query_group (v : value) : bool :=
  match v with
  | VObj _ [(_, VAlt _ (VObj tag _))] =>
      Pos.eqb tag C_ForallElimination || Pos.eqb tag C_ImplicationElimination ||
      Pos.eqb tag C_EqualityElimination || Pos.eqb tag C_ConditionalElimination ||
      Pos.eqb tag C_LinearArithmetic || Pos.eqb tag C_ConjunctionElimination ||
      Pos.eqb tag C_DisjunctionElimination || Pos.eqb tag C_ExistentialIntroduction ||
      Pos.eqb tag C_ExistentialElimination
  | _ => false
  end.

Definition query_choice (pick : selection) (M : heap) (arg : rv) : option selection :=
  let v := match arg with RLoc p => fetch M p | RVal v => Some v | RMove _ => None end in
  match v with Some v => if query_group v then Some pick else None | None => None end.

Definition query_for (pick : selection) e := if query_group (enc_evid e) then Some pick else None.

Lemma live_query : forall pick M arg e, gives M arg (enc_evid e) ->
  query_choice pick M arg = query_for pick e.
Proof.
  intros pick M [v|p|p] e H; cbn [gives] in H; [subst v | | contradiction].
  - reflexivity.
  - unfold query_choice. rewrite H. reflexivity.
Qed.

Definition nested_frame E pick tables traversal child order queries :=
  query_frame E pick child (nested_float_call E tables) (nested_int_call E tables)
    (Some traversal) order queries.

Definition nested_entry (choices queries : selection)
    (frame : option selection -> option selection -> list rv -> exec rv)
    (args : list rv) : exec rv :=
  match args with
  | [_; _; _; _; e; _; _] =>
      fun d s => frame (branch_choice choices (memory s) e)
        (query_choice queries (memory s) e) args d s
  | _ => undefined
  end.

Fixpoint nested_checks (E : platform) (pick tables traversal choices queries : selection) (height : nat)
    : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining =>
      nested_entry choices queries (nested_frame E pick tables traversal
        (nested_checks E pick tables traversal choices queries remaining))
  end.

Lemma enter_nested : forall choices queries frame e,
  frame_case (frame (choice_for choices e) (query_for queries e)) e ->
  frame_case (nested_entry choices queries frame) e.
Proof.
  intros choices queries frame e Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D.
  destruct (Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D)
    as (o & (d & Run) & Post).
  exists o. split; [|exact Post]. exists d. intros j Le.
  cbn [nested_entry memory]. rewrite (live_choice _ _ _ _ Gc), (live_query _ _ _ _ Gc). exact (Run j Le).
Qed.

Section Evidence.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.


Lemma nested_case : forall E pick tables traversal choices queries child h,
  child_cases child h -> forall e, native_evid_size e <= h ->
  frame_case (nested_frame E pick tables traversal child
    (choice_for choices e) (query_for queries e)) e.
Proof.
  intros E pick tables traversal choices queries child h IH e Size.
  unfold query_for, nested_frame. destruct (query_group (enc_evid e)) eqn:Selected.
  - destruct e; try discriminate Selected.
    + eapply query_case_all_elim; eassumption.
    + eapply query_case_imp_elim; eassumption.
    + eapply query_case_equality_elim; eassumption.
    + eapply query_case_cond; eassumption.
    + eapply query_case_lin; eassumption.
    + eapply query_case_and_elim; eassumption.
    + eapply query_case_or_elim; eassumption.
    + eapply query_case_exists_intro; eassumption.
    + eapply query_case_exists_elim; eassumption.
  - rewrite original_query_frame.
    exact (chosen_case type_of_ok normalize_ok describe_kind_ok describe_in_context_ok
      arithmetic_system_ok refutes_ok E pick tables traversal choices child h IH e Size).
Qed.

Theorem every_nested_frame : forall E pick tables traversal choices queries height,
  child_cases (nested_checks E pick tables traversal choices queries height) height.
Proof.
  intros E pick tables traversal choices queries height. induction height as [|h IH]; intros e Size; [lia|].
  apply enter_nested. exact (nested_case E pick tables traversal choices queries _ h IH e ltac:(lia)).
Qed.
End Evidence.
