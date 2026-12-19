(* Read the evidence tag only to choose which argument groups are
   reordered. Both paths still execute check_under from its first
   parameter. In particular this choice cannot skip a rejection. *)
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
  NativeKernelBranchOrder NativeKernelRoutedEvidence.
Import ListNotations.
Local Open Scope nat_scope.


Definition extra_groups v :=
  match v with
  | VObj _ [(_, VAlt _ (VObj tag _))] =>
      Pos.eqb tag C_ConditionalElimination || Pos.eqb tag C_UnsignedInduction ||
      Pos.eqb tag C_ForallElimination || Pos.eqb tag C_ExistentialIntroduction
  | _ => false
  end.

Definition branch_choice (pick : selection) (M : heap) (arg : rv) : option selection :=
  let v := match arg with RLoc p => fetch M p | RVal v => Some v | RMove _ => None end in
  match v with Some v => if extra_groups v then Some pick else None | None => None end.

Definition choice_for (pick : selection) e := if extra_groups (enc_evid e) then Some pick else None.

Lemma live_choice : forall pick M arg e, gives M arg (enc_evid e) ->
  branch_choice pick M arg = choice_for pick e.
Proof.
  intros pick M [v|p|p] e H; cbn [gives] in H; [subst v | | contradiction].
  - reflexivity.
  - unfold branch_choice. rewrite H. reflexivity.
Qed.

Definition chosen_frame E pick tables traversal child order :=
  branch_frame E pick child (nested_float_call E tables) (nested_int_call E tables)
    (Some traversal) order.

Definition choose_on_entry (choices : selection) (frame : option selection -> list rv -> exec rv)
    (args : list rv) : exec rv :=
  match args with
  | [_; _; _; _; e; _; _] =>
      fun d s => frame (branch_choice choices (memory s) e) args d s
  | _ => undefined
  end.

Fixpoint branch_frames (E : platform) (pick tables traversal choices : selection) (height : nat)
    : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining =>
      choose_on_entry choices (chosen_frame E pick tables traversal
        (branch_frames E pick tables traversal choices remaining))
  end.

Lemma enter_chosen : forall choices frame e,
  frame_case (frame (choice_for choices e)) e ->
  frame_case (choose_on_entry choices frame) e.
Proof.
  intros choices frame e Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D.
  destruct (Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D)
    as (o & (d & Run) & Post).
  exists o. split; [|exact Post]. exists d. intros j Le.
  cbn [choose_on_entry memory]. rewrite (live_choice _ _ _ _ Gc). exact (Run j Le).
Qed.

Section Evidence.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.


Lemma chosen_case : forall E pick tables traversal choices child h,
  child_cases child h -> forall e, native_evid_size e <= h ->
  frame_case (chosen_frame E pick tables traversal child (choice_for choices e)) e.
Proof.
  intros E pick tables traversal choices child h IH e Size.
  unfold choice_for, chosen_frame. destruct (extra_groups (enc_evid e)) eqn:Extra.
  - destruct e; try discriminate Extra.
    + eapply branch_case_all_elim; eassumption.
    + eapply branch_case_cond; eassumption.
    + eapply branch_case_induction; eassumption.
    + eapply branch_case_exists_intro; eassumption.
  - rewrite original_branch. eapply routed_next; eassumption.
Qed.

Theorem every_branch_frame : forall E pick tables traversal choices height,
  child_cases (branch_frames E pick tables traversal choices height) height.
Proof.
  intros E pick tables traversal choices height. induction height as [|h IH]; intros e Size; [lia|].
  apply enter_chosen. exact (chosen_case E pick tables traversal choices _ h IH e ltac:(lia)).
Qed.
End Evidence.

Example branch_refuses_wrong_arity : forall choices frame a b c d e f,
  choose_on_entry choices frame [a; b; c; d; e; f] = undefined.
Proof. reflexivity. Qed.

Example empty_branch_budget : forall E pick tables traversal choices args s Q X,
  ~ wp (branch_frames E pick tables traversal choices 0 args) Q X s.
Proof. intros. exact (no_frame E pick args s Q X). Qed.
