(* The tag is read at each proof node. Only reflexivity changes
   the two normalization calls. All other nodes use their current
   system frame, passing the same child evaluator to both branches. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine
  NativeCxxLogic NativeKernelObjects NativeKernelEncoding NativeKernelEvidence
  NativeCxxOperandSelection NativeKernelChildCases NativeKernelNestedResults
  NativeKernelBranchEvidence NativeKernelNestedQueries NativeKernelSystemFrame
  NativeKernelRecursiveLin NativeKernelCheckRefinement NativeKernelRefutes
  NativeKernelSystemQueries NativeKernelNormalizerWrapper NativeKernelEqualityFrame.
Import ListNotations.
Local Open Scope nat_scope.

Definition equality_tag v :=
  match v with
  | VObj _ [(_, VAlt _ (VObj tag _))] => Pos.eqb tag C_Reflexivity
  | _ => false
  end.

Definition equality_argument M arg :=
  match arg with
  | RVal v => equality_tag v
  | RLoc p => match fetch M p with Some v => equality_tag v | None => false end
  | RMove _ => false
  end.

Lemma live_equality : forall M arg e, gives M arg (enc_evid e) ->
  equality_argument M arg = equality_tag (enc_evid e).
Proof. intros M [v|p|p] e H; cbn [gives equality_argument] in *; [now subst|now rewrite H|contradiction]. Qed.

Theorem equality_tag_exact : forall e, equality_tag (enc_evid e) = true <-> e = NERefl.
Proof. intros e. split; [destruct e; try discriminate; reflexivity|intros ->; reflexivity]. Qed.

Definition normal_frame E pick tables traversal child (normalize : platform -> list rv -> exec rv) (tag : bool) order active linear :=
  if tag then
    equality_frame E pick child (nested_float_call E tables) (nested_int_call E tables)
      (Some traversal) (normalize E)
  else with_system E pick tables traversal child order active linear.

Section Recursion.
Variables (E : platform) (pick tables traversal choices queries : selection)
  (order : option linear_order) (normalize : platform -> list rv -> exec rv).
Hypothesis Valid : normalization_api normalize.

Lemma normal_case : forall child h,
  child_cases child h -> forall e, native_evid_size e <= h ->
  frame_case (normal_frame E pick tables traversal child normalize (equality_tag (enc_evid e))
    (choice_for choices e) (query_for queries e) (system_for order e)) e.
Proof using Valid.
  intros child h Children e Size. unfold normal_frame.
  destruct (equality_tag (enc_evid e)) eqn:Tag.
  - apply equality_tag_exact in Tag. subst e.
    exact (equality_frame_refl type_of_ok describe_kind_holds describe_in_context_holds
      normalize Valid pick E child _ _ _).
  - exact (system_case E pick tables traversal choices queries order child h Children e Size).
Qed.

Definition normal_entry child (args : list rv) : exec rv :=
  match args with
  | [_; _; _; _; e; _; _] =>
      fun d s => normal_frame E pick tables traversal child normalize
        (equality_argument (memory s) e) (branch_choice choices (memory s) e)
        (query_choice queries (memory s) e) (system_choice order (memory s) e) args d s
  | _ => undefined
  end.

Lemma enter_normal : forall child h, child_cases child h ->
  forall e, native_evid_size e <= h -> frame_case (normal_entry child) e.
Proof using Valid.
  intros child h Children e Size ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D.
  destruct (normal_case _ _ Children _ Size ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D)
    as (o & (d & Run) & Post).
  exists o. split; [|exact Post]. exists d. intros j Le.
  cbn [normal_entry memory]. rewrite (live_equality _ _ _ Gc), (live_choice _ _ _ _ Gc),
    (live_query _ _ _ _ Gc), (live_system _ _ _ _ Gc). exact (Run j Le).
Qed.

Fixpoint normal_checks height : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining => normal_entry (normal_checks remaining)
  end.

Theorem all_normal_frames : forall height,
  child_cases (normal_checks height) height.
Proof using Valid.
  induction height as [|h IH]; intros e Size; [lia|].
  exact (enter_normal _ h IH e ltac:(lia)).
Qed.
End Recursion.
